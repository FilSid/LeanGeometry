module

public import LeanGeometry.Geometry.Kahler.HorizontalBackwardDeck
public import LeanGeometry.Geometry.Kahler.ShrinkerCoverMaps

/-! # Deck action on the zero fiber of a lifted potential

In the atlas lifted from the base, each deck transformation is an
isometry preserving the potential. Consequently free prime-order deck
actions on the total space induce free holomorphic isometric actions
of the same order on the central fiber.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter Set
open scoped Manifold ContDiff

local notation "V(" n ")" => (Fin n → ℂ)
local notation "N(" Z ")" => {x // Z x = 0}
local notation "I(" n ")" => 𝓘(ℂ, V(n))
variable {n m d : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace V(n) X] [IsManifold I(n) ω X] [T2Space Y]
    {p : Y → X} (hp : IsLocalHomeomorph p)
local notation "CY" => IsLocalHomeomorph.chartedSpaceComap (H := V(n)) hp
local notation "MY" => IsLocalHomeomorph.isManifold_chartedSpaceComap (I := I(n)) (n := ω) hp

/-- A free prime-order deck transformation restricts to a free holomorphic
isometry on the central fiber of the lifted potential, preserving its
restriction to the fiber. -/
theorem exists_zero_fiber_deck_of_lift
    {w : ↥(closedForms n X)} (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯)
    (Φ : Flow ℝ Y)
    (hγ : letI := CY
          letI := MY
          ∀ y, (positive_liftClosed hp hw).IsGradientCurveOn (liftPotential hp f)
            (fun t ↦ Φ t y) univ)
    {a c : ℝ} {G : Y → ℝ} (hlim : TendstoLocallyUniformly
      (fun t y ↦ Real.exp (-2 * a * t) * (liftPotential hp f (Φ t y) + c)) G atTop)
    (ha : a ≠ 0) {Z : Y → V(d)} (hn : ∀ y, 2 * G y = a * ∑ i, ‖Z y i‖ ^ 2)
    [Nonempty N(Z)] [ChartedSpace V(m) N(Z)] [IsManifold I(m) ω N(Z)]
    {P : V(n) ≃L[ℂ] (V(d) × V(m))} {b : ↥(closedForms m N(Z))}
    (A : Chart m N(Z) → OpenPartialHomeomorph Y V(n))
    (hA : letI := CY
          ∀ g, IsFiberSlice Z 0 P (A g) g.val)
    (hpair : letI := CY
             ∀ (g : Chart m N(Z)) (q : Chart n Y) (v : V(m)),
               v ∈ g.val.target → (g.val.symm v).val ∈ q.val.source →
               ∀ u t, b.val g v ![u,t] = (liftClosed hp w).val q (q.val (g.val.symm v).val)
                 ![fderiv ℂ (fun y ↦ q.val (g.val.symm y).val) v u,
                   fderiv ℂ (fun y ↦ q.val (g.val.symm y).val) v t])
    (D : Y ≃ₜ Y) (hD : ∀ y, p (D y) = p y) (hprime : Nat.Prime (orderOf D))
    (hfree : ∀ i : ℕ, ¬ orderOf D ∣ i → ∀ y, (D ^ i) y ≠ y) :
    ∃ E : N(Z) ≃ₜ N(Z),
      (∀ i : ℕ, ∀ y, ((E ^ i) y).val = (D ^ i) y.val) ∧
      orderOf E = orderOf D ∧ Nat.Prime (orderOf E) ∧
      (∀ i : ℕ, ¬ orderOf E ∣ i → ∀ y, (E ^ i) y ≠ y) ∧
      (∀ (i : ℕ) y, liftPotential hp f ((E ^ i) y).val = liftPotential hp f y.val) ∧
      (∀ i : ℕ, ContMDiff I(m) I(m) ω (E ^ i) ∧ ContMDiff I(m) I(m) ω (E ^ i).symm) ∧
      ∀ (i : ℕ) (e q : Chart m N(Z)) z, z ∈ e.val.target →
        (E ^ i) (e.val.symm z) ∈ q.val.source →
        let F := q.val ∘ (E ^ i) ∘ e.val.symm
        ContDiffAt ℂ ω F z ∧ ∀ u v, b.val e z ![u,v] =
          b.val q (F z) ![fderiv ℂ F z u, fderiv ℂ F z v] := by
  let := CY
  let := MY
  have hpow (i : ℕ) (y : Y) : p ((D ^ i) y) = p y := by
    induction i with
    | zero => rw [pow_zero, Homeomorph.one_apply]
    | succ i ih => rw [pow_succ', Homeomorph.mul_apply, hD, ih]
  exact (positive_liftClosed hp hw).exists_zero_fiber_deck (liftPotential hp f) Φ hγ hlim
    ha hn A hA hpair D hprime hfree
    (fun i ↦ liftPotential_deck_apply hp f (D ^ i) (hpow i))
    (fun i ↦ contMDiff_deck hp (D ^ i) (hpow i))
    (fun i e q _ ↦ liftClosed_deck_chart hp w (D ^ i) (hpow i) e q)

end LeanGeometry.Kahler
