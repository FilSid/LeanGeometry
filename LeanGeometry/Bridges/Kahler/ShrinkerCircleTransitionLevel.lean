module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleTransitionLevelGraph
public import LeanGeometry.Bridges.Kahler.ShrinkerCircleTransition

/-! # Equivariant holomorphic changes of chart on the circle reduction

At two representatives of the same orbit, the embedded linear stabilizers
agree inside the original circle. Equivariance of the flow boxes and
uniqueness of their coordinates imply that the holomorphic lift of the
orbital transition intertwines these stabilizers on a common neighborhood.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open Filter Set MulAction KAWA
open scoped Manifold ContDiff Topology

private theorem equiv_of_map_eq {G : Type*} [Group G] {H K : Subgroup G}
    (S : Subgroup H) (T : Subgroup K) (h : S.map H.subtype = T.map K.subtype) :
    ∃ φ : S ≃* T, ∀ a : S, (φ a).val.val = a.val.val := by
  let e := S.equivMapOfInjective H.subtype H.subtype_injective
  let d := T.equivMapOfInjective K.subtype K.subtype_injective
  let f := e.trans (MulEquiv.subgroupCongr h)
  refine ⟨f.trans d.symm, fun a ↦ ?_⟩
  exact congrArg Subtype.val (d.apply_symm_apply (f a))

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart n X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x)

local notation "E" => (Fin (n - 1) → ℂ)

variable (D : hw.CircleQuotientChart u hgen t x')

local notation "K" => 𝓘(ℂ, E)
local notation "R" => (ContRepresentation.toRepresentation ℂ (stabilizer Circle x.val) E C.ρ)
local notation "S" => (ContRepresentation.toRepresentation ℂ (stabilizer Circle x'.val) E D.ρ)

/-- Two lifts of the same quotient point have isomorphic linear stabilizers
via the identity on the underlying circle elements. -/
theorem exists_stabilizer_equiv {z v : E} (hz : z ∈ C.U) (hv : v ∈ D.U)
    (he : C.proj z = D.proj v) :
    ∃ φ : (R).stabilizer z ≃* (S).stabilizer v, ∀ h, (φ h).val.val = h.val.val := by
  apply equiv_of_map_eq
  rw [← C.orbitStabilizer_proj hz, ← D.orbitStabilizer_proj hv, he]

private theorem intertwines {z v : E} {g : Circle} {A : E → E} {B : E → ℂ}
    (haz : A z = v) (ha : ContinuousAt A z) (hb : ContinuousAt B z)
    (htr : ∀ᶠ p in 𝓝 (C.y (t,z) • Complex.I,z), p ∈ C.box.source ∧
      (p.1 + B p.2, A p.2) ∈ D.box.source ∧
      g • C.F p = D.F (p.1 + B p.2, A p.2) ∧
      D.box.symm (g • C.F p) = (p.1 + B p.2, A p.2))
    (h : (R).stabilizer z) (k : (S).stabilizer v) (hk : k.val.val = h.val.val) :
    ∀ᶠ a in 𝓝 z, A (C.ρ h.val a) = D.ρ k.val (A a) ∧ B (C.ρ h.val a) = B a := by
  let b := C.y (t,z) • Complex.I
  have hh : C.ρ h.val z = z := h.property
  have hk' : D.ρ k.val (A z) = A z := by rw [haz]; exact k.property
  have ht : ∀ᶠ a in 𝓝 z, (b, a) ∈ C.box.source ∧
      (b + B a, A a) ∈ D.box.source ∧
      g • C.F (b, a) = D.F (b + B a, A a) ∧
      D.box.symm (g • C.F (b, a)) = (b + B a, A a) :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually htr
  have hT : Tendsto (C.ρ h.val) (𝓝 z) (𝓝 z) := by
    simpa only [hh] using (C.ρ h.val).continuous.tendsto z
  have hp : ContinuousAt (fun a ↦ (b + B a, D.ρ k.val (A a))) z :=
    (continuousAt_const.add hb).prodMk ((D.ρ k.val).continuous.continuousAt.comp ha)
  have hm : (b + B z, D.ρ k.val (A z)) ∈ D.box.source := by
    rw [hk']
    exact ht.self_of_nhds.2.1
  filter_upwards [ht, hT.eventually ht, hp.eventually (D.box.open_source.eventually_mem hm)]
    with a h₁ h₂ h₃
  have he : (b + B (C.ρ h.val a), A (C.ρ h.val a)) = (b + B a, D.ρ k.val (A a)) := by
    rw [← h₂.2.2.2, C.F_equivariant _ h₁.1 h.val, smul_comm g, h₁.2.2.1, ← hk,
      ← D.F_equivariant _ h₁.2.1 k.val, D.F_eq h₃, D.box.left_inv h₃]
  exact ⟨congrArg Prod.snd he, add_left_cancel (congrArg Prod.fst he)⟩

/-- Any two lifts of a point of the reduction admit a holomorphic local
change of transverse coordinates. Its complex time translation records both
the height difference and the real phase. It intertwines the two linear
point stabilizers on one neighborhood, preserving their embedding in the circle. -/
theorem exists_equivariant_transition
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω (fun y : X ↦ g • y))
    {z v : E} (hz : z ∈ C.U) (hv : v ∈ D.U) (he : C.proj z = D.proj v) :
    ∃ (g : Circle) (A : E → E) (B : E → ℂ) (φ : (R).stabilizer z ≃* (S).stabilizer v),
      g • C.σ z = D.σ v ∧ A z = v ∧
      B z = D.y (t, v) • Complex.I - C.y (t, z) • Complex.I ∧
      IsLocalDiffeomorphAt K K ω A z ∧ ContDiffAt ℂ ω B z ∧
      (∀ h, (φ h).val.val = h.val.val) ∧
      (∀ᶠ p in 𝓝 (C.y (t, z) • Complex.I, z), p ∈ C.box.source ∧
        (p.1 + B p.2, A p.2) ∈ D.box.source ∧
        g • C.F p = D.F (p.1 + B p.2, A p.2) ∧
        D.box.symm (g • C.F p) = (p.1 + B p.2, A p.2)) ∧
      ∀ᶠ a in 𝓝 z, a ∈ C.U ∧ A a ∈ D.U ∧
        D.y (t, A a) = C.y (t, a) + (B a).im ∧
        g • C.σ a = Circle.exp (B a).re • D.σ (A a) ∧
        C.proj a = D.proj (A a) ∧
        stabilizer Circle (C.σ a) = stabilizer Circle (D.σ (A a)) ∧
        ∀ h : (R).stabilizer z,
          A (C.ρ h.val a) = D.ρ (φ h).val (A a) ∧ B (C.ρ h.val a) = B a := by
  obtain ⟨φ, hφ⟩ := C.exists_stabilizer_equiv D hz hv he
  obtain ⟨g, hg⟩ : D.σ v ∈ orbit Circle (C.σ z) := orbitRel_apply.mp (Quotient.exact he.symm)
  obtain ⟨A, B, haz, hbz, ha, hb, htr⟩ := C.exists_holomorphic_transition D hh hz hv hg
  refine ⟨g, A, B, φ, hg, haz, hbz, ha, hb, hφ, htr, ?_⟩
  have hl := C.level_of_transition D hz hv hg (A := A) (B := B) (htr.mono fun _ h ↦ h.2.2.2)
  let := C.finite
  have hi : ∀ᶠ a in 𝓝 z, ∀ h : (R).stabilizer z,
      A (C.ρ h.val a) = D.ρ (φ h).val (A a) ∧ B (C.ρ h.val a) = B a :=
    eventually_all.mpr fun h ↦ C.intertwines D haz ha.contMDiffAt.continuousAt
      hb.continuousAt htr h (φ h) (hφ h)
  filter_upwards [hl, hi] with a ha' hi'
  obtain ⟨hm, hm', hy, hs, hp, hst⟩ := ha'
  exact ⟨hm, hm', hy, hs, hp, hst, hi'⟩

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
