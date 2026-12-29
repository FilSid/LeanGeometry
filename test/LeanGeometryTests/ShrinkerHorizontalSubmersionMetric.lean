module

import LeanGeometry.Geometry.Kahler.HorizontalSubmersionMetric
import LeanGeometry.Bridges.Kahler.HorizontalBackwardProper
import Mathlib.Util.AssertNoSorry

/-! # Horizontal isometries in charts and the shrinker coordinate map -/

open LeanGeometry.Kahler KAWA Matrix Set Filter
open scoped Manifold ContDiff RealInnerProductSpace

example
    {R ι κ : Type*} [CommRing R] [PartialOrder R] [StarRing R]
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A P : Matrix ι ι R} {B : Matrix κ κ R}
    (D : (ι → R) →ₗ[R] (κ → R)) (hA : A.PosDef) (hB : B.PosDef)
    (h : A * P = (LinearMap.toMatrix' D)ᴴ * B * LinearMap.toMatrix' D)
    (hP : P ^ 2 = P) :
    (∀ v, P *ᵥ v = 0 ↔ D v = 0) ∧
    (∀ v, v ∈ range P.mulVec ↔ ∀ u, D u = 0 → star u ⬝ᵥ A *ᵥ v = 0) ∧
    (∀ u v, v ∈ range P.mulVec → star u ⬝ᵥ A *ᵥ v = star (D u) ⬝ᵥ B *ᵥ D v) ∧
    BijOn D (range P.mulVec) (range D) :=
  horizontal_isometry_of_mul_eq_conjTranspose_mul_mul D hA hB h hP

variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {w : ↥(closedForms n X)}

local notation "V" => (Fin n → ℂ)
local notation "C" => (Fin d → ℂ)
local notation "T" => euclideanModelEquiv n
local notation "S" => euclideanModelEquiv d

example
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace C Y] {β : ↥(closedForms d Y)}
    (hw : IsPositiveForm w) (hβ : IsPositiveForm β)
    (α : ↥(closedForms n X)) (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (g : Chart d Y) {y : C} (hy : y ∈ g.val.target)
    (D : V →L[ℂ] C) (hs : Function.Surjective D)
    (hα : ∀ u v, α.val e z ![u, v] = β.val g y ![D u, D v])
    (hP : let P := (metricMatrix w e z)⁻¹ * metricMatrix α e z
          P ^ 2 = P) :
    let P := (metricMatrix w e z)⁻¹ * metricMatrix α e z
    (∀ v, P *ᵥ v = 0 ↔ D v = 0) ∧
    (∀ v, v ∈ range P.mulVec ↔
      ∀ u, D u = 0 → realMetricPairing (w.val e z) (T u) (T v) = 0) ∧
    (∀ u v, v ∈ range P.mulVec →
      star u ⬝ᵥ metricMatrix w e z *ᵥ v = star (D u) ⬝ᵥ metricMatrix β g y *ᵥ D v) ∧
    (∀ u v, v ∈ range P.mulVec → realMetricPairing (w.val e z) (T u) (T v) =
      realMetricPairing (β.val g y) (S (D u)) (S (D v))) ∧
    BijOn D (range P.mulVec) univ :=
  IsPositiveForm.horizontal_isometry_of_pullback hw hβ α e hz g hy D hs hα hP

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w)
    (Z : X → C)
    (hhol : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (p : FunR) (hp : ∀ x, 2 * p x = ∑ i, ‖Z x i‖ ^ 2)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hs : Function.Surjective (fderiv ℂ (Z ∘ e.val.symm) z))
    (hP : let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
          P ^ 2 = P) :
    let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
    let D := fderiv ℂ (Z ∘ e.val.symm) z
    (∀ v, P *ᵥ v = 0 ↔ D v = 0) ∧
    (∀ v, v ∈ range P.mulVec ↔
      ∀ u, D u = 0 → realMetricPairing (w.val e z) (T u) (T v) = 0) ∧
    (∀ u v, v ∈ range P.mulVec →
      star u ⬝ᵥ metricMatrix w e z *ᵥ v = (1 / 2 : ℝ) • (star (D u) ⬝ᵥ D v)) ∧
    (∀ u v, v ∈ range P.mulVec → realMetricPairing (w.val e z) (T u) (T v) =
      ⟪S (D u), S (D v)⟫) ∧
    BijOn D (range P.mulVec) univ :=
  IsPositiveForm.horizontal_isometry_of_half_sum_norm_sq hw Z hhol p hp e hz hs hP

-- Use the map from the shrinker construction before any global product or translation.
example [T3Space X] [SimplyConnectedSpace X]
    {f : FunR} {a : ℝ} (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (G p : FunR) {b : ℝ}
    (hlim : TendstoLocallyUniformly
      (fun t x ↦ Real.exp (-2 * a * t) * (f (Φ t x) + b)) G atTop)
    (hp : ∀ x, p x = G x / a)
    (hG : ∀ x, hs.positive.gradientSq G x = 2 * a * G x)
    (hP : ∀ (e : Chart n X) z, z ∈ e.val.target →
      let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
      P ^ 2 = P ∧ P.trace = (d : ℂ) ∧
      hs.positive.chartGradient G e z = P *ᵥ hs.positive.chartGradient f e z) :
    ∃ Z : X → C, ContMDiff 𝓘(ℂ, V) 𝓘(ℂ, C) ω Z ∧
      (∀ x, Function.Surjective (mfderiv 𝓘(ℂ, V) 𝓘(ℂ, C) Z x)) ∧
      (∀ x, 2 * p x = ∑ i, ‖Z x i‖ ^ 2) ∧
      ∀ (e : Chart n X) z, z ∈ e.val.target →
        let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
        let D := fderiv ℂ (Z ∘ e.val.symm) z
        (∀ v, P *ᵥ v = 0 ↔ D v = 0) ∧
        (∀ v, v ∈ range P.mulVec ↔
          ∀ u, D u = 0 → realMetricPairing (w.val e z) (T u) (T v) = 0) ∧
        (∀ u v, v ∈ range P.mulVec → realMetricPairing (w.val e z) (T u) (T v) =
          ⟪S (D u), S (D v)⟫) ∧
        BijOn D (range P.mulVec) univ := by
  obtain ⟨_, _, s, _, Z, _, hhol, _, _, _, _, _, _, hdZ, hn, hm, hsub, _, _⟩ :=
    hs.exists_proper_coordinates_of_limit hR Φ hγ G p hlim hp hG hP
  have hp' (x : X) : 2 * p x = ∑ i, ‖Z x i‖ ^ 2 := by
    rw [hp, ← mul_div_assoc, hn, mul_comm a, mul_div_cancel_right₀ _ hs.scale_pos.ne']
  refine ⟨Z, hm, hsub, hp', fun e z hz ↦ ?_⟩
  have hsurj : Function.Surjective (fderiv ℂ (Z ∘ e.val.symm) z) := by
    intro v
    refine ⟨∑ i, v i • hs.positive.chartGradient (s i) e z, ?_⟩
    simp only [map_sum, map_smul, hdZ _ e _ hz]
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  obtain ⟨hk, ho, _, hi, hb⟩ := hs.positive.horizontal_isometry_of_half_sum_norm_sq
    Z hhol p hp' e hz hsurj (hP e z hz).1
  exact ⟨hk, ho, hi, hb⟩

assert_no_sorry LeanGeometry.Kahler.horizontal_isometry_of_mul_eq_conjTranspose_mul_mul
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.horizontal_isometry_of_pullback
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.horizontal_isometry_of_half_sum_norm_sq
