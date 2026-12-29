module

public import LeanGeometry.Geometry.Kahler.HorizontalZeroFiber

/-! # Holomorphic trivialization by translations

Jointly holomorphic inverse translations identify every fiber with the
zero fiber. No assertion about lengths, orthogonality or the action law
for distinct parameters is needed.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Function
open scoped ContDiff Manifold

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "N(" Z ")" => {x // Z x = 0}
variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X]

omit [IsManifold I(n) ω X] in
private theorem contMDiff_action (A : V(d) → X → X) (hc : Continuous (uncurry A))
    (ha : ∀ y (e q : Chart n X) z, z ∈ e.val.target → A y (e.val.symm z) ∈ q.val.source →
      ContDiffAt ℂ ω (fun p : V(d) × V(n) ↦ q.val (A p.1 (e.val.symm p.2))) (y,z)) :
    ContMDiff (I(d).prod I(n)) I(n) ω (uncurry A) := by
  rintro ⟨y,x⟩
  let e := achart V(n) x
  let q := achart V(n) (A y x)
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hq : A y (e.val.symm (e.val x)) ∈ q.val.source := by
    rw [e.val.left_inv hx]
    exact mem_chart_source _ _
  rw [contMDiffAt_iff]
  exact ⟨hc.continuousAt, (ha y e q _ (e.val.map_source hx) hq).contDiffWithinAt⟩

/-- A jointly holomorphic family and its inverse translating the
coordinates in opposite directions gives a holomorphic trivialization.
The inverse returns a point to the actual zero fiber. -/
theorem exists_trivialization_of_translations
    (Z : X → V(d)) (hZ : ContMDiff I(n) I(d) ω Z)
    [ChartedSpace V(r) N(Z)] [IsManifold I(r) ω N(Z)]
    {P : V(n) ≃L[ℂ] (V(d) × V(r))}
    (Q : Chart r N(Z) → OpenPartialHomeomorph X V(n))
    (hQ : ∀ e, IsFiberSlice Z 0 P (Q e) e.val)
    (A B : V(d) → X → X) (hcA : Continuous (uncurry A)) (hcB : Continuous (uncurry B))
    (hAB : ∀ y x, A y (B y x) = x) (hBA : ∀ y x, B y (A y x) = x)
    (hZA : ∀ y x, Z (A y x) = Z x + y) (hZB : ∀ y x, Z (B y x) = Z x - y)
    (ha : ∀ y (e q : Chart n X) z, z ∈ e.val.target → A y (e.val.symm z) ∈ q.val.source →
      ContDiffAt ℂ ω (fun p : V(d) × V(n) ↦ q.val (A p.1 (e.val.symm p.2))) (y,z))
    (hb : ∀ y (e q : Chart n X) z, z ∈ e.val.target → B y (e.val.symm z) ∈ q.val.source →
      ContDiffAt ℂ ω (fun p : V(d) × V(n) ↦ q.val (B p.1 (e.val.symm p.2))) (y,z)) :
    ∃ T : V(d) × N(Z) ≃ₜ X, (∀ y x, T (y,x) = A y x.val) ∧
      (∀ y x, Z (T (y,x)) = y) ∧ (∀ x, (T.symm x).2.val = B (Z x) x) ∧
      ContMDiff (I(d).prod I(r)) I(n) ω T ∧ ContMDiff I(n) (I(d).prod I(r)) ω T.symm := by
  let R : X → N(Z) := fun x ↦ ⟨B (Z x) x, (hZB _ _).trans (sub_self _)⟩
  have hR : ContMDiff I(n) I(r) ω R :=
    contMDiff_zero_fiber_lift Q hQ ((contMDiff_action B hcB hb).comp (hZ.prodMk contMDiff_id))
  have hF : ContMDiff (I(d).prod I(r)) I(n) ω
      (fun p : V(d) × N(Z) ↦ A p.1 p.2.val) :=
    (contMDiff_action A hcA ha).comp
      (contMDiff_fst.prodMk ((contMDiff_zero_fiber_inclusion Q hQ).comp contMDiff_snd))
  have hz (y : V(d)) (x : N(Z)) : Z (A y x.val) = y := by rw [hZA,x.property,zero_add]
  let T : V(d) × N(Z) ≃ₜ X := {
    toFun := fun p ↦ A p.1 p.2.val
    invFun := fun x ↦ (Z x,R x)
    left_inv := by
      rintro ⟨y,x⟩
      refine Prod.ext (hz y x) (Subtype.ext ?_)
      change B (Z (A y x.val)) (A y x.val) = x.val
      rw [hz,hBA]
    right_inv := fun x ↦ hAB _ _
    continuous_toFun := hF.continuous
    continuous_invFun := (hZ.prodMk hR).continuous }
  exact ⟨T,fun _ _ ↦ rfl,hz,fun _ ↦ rfl,hF,hZ.prodMk hR⟩

end LeanGeometry.Kahler
