module

public import LeanGeometry.Geometry.Kahler.RicciDensity
public import LeanGeometry.Geometry.Kahler.RealMetric
import LeanGeometry.Geometry.Kahler.HorizontalCoordinateRate

/-! # Horizontal isometries from pullbacks of Hermitian metrics

At a regular point in Xu–Zhang §3, the limiting form is a pullback and
its endomorphism is a projection. These two facts identify the vertical
kernel and the horizontal metric, without requiring a flat base. The
Euclidean specialization uses the potential one half the squared norm.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Complex Matrix Set
open scoped Manifold ContDiff ComplexOrder RealInnerProductSpace

/-- For a positive definite pullback identity with idempotent endomorphism,
the horizontal space is the orthogonal complement of the kernel and the
restriction of the map to it is an isometry onto the image. The mixed
pairing identity needs only its second argument to be horizontal. -/
theorem horizontal_isometry_of_mul_eq_conjTranspose_mul_mul
    {R ι κ : Type*} [CommRing R] [PartialOrder R] [StarRing R]
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A P : Matrix ι ι R} {B : Matrix κ κ R}
    (D : (ι → R) →ₗ[R] (κ → R)) (hA : A.PosDef) (hB : B.PosDef)
    (h : A * P = (LinearMap.toMatrix' D)ᴴ * B * LinearMap.toMatrix' D)
    (hP : P ^ 2 = P) :
    (∀ v, P *ᵥ v = 0 ↔ D v = 0) ∧
    (∀ v, v ∈ range P.mulVec ↔ ∀ u, D u = 0 → star u ⬝ᵥ A *ᵥ v = 0) ∧
    (∀ u v, v ∈ range P.mulVec → star u ⬝ᵥ A *ᵥ v = star (D u) ⬝ᵥ B *ᵥ D v) ∧
    BijOn D (range P.mulVec) (range D) := by
  have hp (u v) : star u ⬝ᵥ A *ᵥ (P *ᵥ v) = star (D u) ⬝ᵥ B *ᵥ D v := by
    rw [mulVec_mulVec, h, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      ← star_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
  have hk (v) : P *ᵥ v = 0 ↔ D v = 0 := by
    constructor
    · intro hv
      by_contra hne
      apply (hB.dotProduct_mulVec_pos hne).ne'
      rw [← hp, hv, mulVec_zero, dotProduct_zero]
    · intro hv
      apply hA.mulVec_injective
      rw [mulVec_mulVec, h, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, hv, mulVec_zero,
        mulVec_zero]
  have hf (v) (hv : v ∈ range P.mulVec) : P *ᵥ v = v := by
    obtain ⟨u, rfl⟩ := hv
    rw [mulVec_mulVec, ← pow_two, hP]
  have hvp (v) : D (v - P *ᵥ v) = 0 := by
    rw [← hk, mulVec_sub, hf _ (mem_range_self v), sub_self]
  have hi (u v) (hv : v ∈ range P.mulVec) :
      star u ⬝ᵥ A *ᵥ v = star (D u) ⬝ᵥ B *ᵥ D v := by rw [← hp, hf _ hv]
  have ho (v) (hv : v ∈ range P.mulVec) (u) (hu : D u = 0) : star u ⬝ᵥ A *ᵥ v = 0 := by
    rw [hi u v hv, hu, star_zero, zero_dotProduct]
  refine ⟨hk, fun v ↦ ⟨ho v, ?_⟩, hi, .mk (fun v _ ↦ mem_range_self v) ?_ ?_⟩
  · intro horth
    have he : v - P *ᵥ v = 0 := by
      by_contra hne
      apply (hA.dotProduct_mulVec_pos hne).ne'
      rw [mulVec_sub, dotProduct_sub, horth _ (hvp v), ho _ (mem_range_self v) _ (hvp v),
        sub_self]
    exact ⟨v, (sub_eq_zero.mp he).symm⟩
  · intro u hu v hv huv
    have hzero := (hk (u - v)).mpr (by rw [map_sub, huv, sub_self])
    rw [mulVec_sub, hf _ hu, hf _ hv] at hzero
    exact sub_eq_zero.mp hzero
  · rintro _ ⟨v, rfl⟩
    exact ⟨P *ᵥ v, mem_range_self v, (sub_eq_zero.mp ((map_sub D _ _).symm.trans (hvp v))).symm⟩

variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {w : ↥(closedForms n X)}

local notation "V" => (Fin n → ℂ)
local notation "C" => (Fin d → ℂ)
local notation "T" => euclideanModelEquiv n
local notation "S" => euclideanModelEquiv d

private theorem realMetricPairing_eq_re (w : ↥(closedForms n X)) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (u v : V) :
    realMetricPairing (w.val e z) (T u) (T v) = 2 * (star u ⬝ᵥ metricMatrix w e z *ᵥ v).re := by
  rw [realMetricPairing_apply, ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply, metricMatrix_eval w e hz, mulVec_smul,
    dotProduct_smul, smul_eq_mul, I_mul_im]

private theorem IsPositiveForm.horizontal_isometry_of_gram (hw : IsPositiveForm w)
    (α : ↥(closedForms n X)) (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (D : V →L[ℂ] C) (hs : Function.Surjective D) {B : Matrix (Fin d) (Fin d) ℂ}
    (hB : B.PosDef)
    (hα : let J := LinearMap.toMatrix' D.toLinearMap
          metricMatrix α e z = Jᴴ * B * J)
    (hP : let P := (metricMatrix w e z)⁻¹ * metricMatrix α e z
          P ^ 2 = P) :
    let P := (metricMatrix w e z)⁻¹ * metricMatrix α e z
    (∀ v, P *ᵥ v = 0 ↔ D v = 0) ∧
    (∀ v, v ∈ range P.mulVec ↔
      ∀ u, D u = 0 → realMetricPairing (w.val e z) (T u) (T v) = 0) ∧
    (∀ u v, v ∈ range P.mulVec →
      star u ⬝ᵥ metricMatrix w e z *ᵥ v = star (D u) ⬝ᵥ B *ᵥ D v) ∧
    BijOn D (range P.mulVec) univ := by
  intro P
  have hm := (metricMatrix w e z).mul_nonsing_inv_cancel_left (metricMatrix α e z)
    ((Matrix.isUnit_iff_isUnit_det _).mp (hw.posDef e hz).isUnit)
  obtain ⟨hk, ho, hi, hb⟩ := horizontal_isometry_of_mul_eq_conjTranspose_mul_mul D.toLinearMap
    (hw.posDef e hz) hB (hm.trans hα) hP
  refine ⟨hk, fun v ↦ ?_, hi, ?_⟩
  · rw [ho]
    constructor
    · intro h u hu
      rw [realMetricPairing_eq_re w e hz, h u hu, zero_re, mul_zero]
    · intro h u hu
      have hr (x) (hx : D x = 0) : (star x ⬝ᵥ metricMatrix w e z *ᵥ v).re = 0 := by
        have he := h x hx
        rw [realMetricPairing_eq_re w e hz] at he
        exact (mul_eq_zero.mp he).resolve_left two_ne_zero
      have hi' := hr (I • u) (by rw [map_smul, show D u = 0 from hu, smul_zero])
      rw [star_smul, smul_dotProduct, smul_eq_mul, Complex.star_def, conj_I, neg_mul, neg_re,
        I_mul_re, neg_neg] at hi'
      exact Complex.ext (hr u hu) hi'
  · rw [← range_eq_univ.mpr hs]
    exact hb

/-- Pointwise Riemannian submersion criterion for arbitrary Kähler source
and target metrics. Here `D` is the complex differential in the two charts.
The pullback relation is imposed on the two-forms themselves. -/
theorem IsPositiveForm.horizontal_isometry_of_pullback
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
    BijOn D (range P.mulVec) univ := by
  let J := LinearMap.toMatrix' D.toLinearMap
  have hJ (v : V) : J *ᵥ v = D v := LinearMap.toMatrix'_mulVec D.toLinearMap v
  have hm : metricMatrix α e z = Jᴴ * metricMatrix β g y * J := by
    apply metricMatrix_eq_of_eval
    intro u v
    rw [hα, metricMatrix_eval β g hy, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec (star u) Jᴴ, ← star_mulVec, hJ, hJ]
  obtain ⟨hk, ho, hi, hb⟩ := hw.horizontal_isometry_of_gram α e hz D hs (hβ.posDef g hy) hm hP
  refine ⟨hk, ho, hi, fun u v hv ↦ ?_, hb⟩
  rw [realMetricPairing_eq_re w e hz, realMetricPairing_eq_re β g hy, hi u v hv]

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- For a holomorphic submersion with radial potential `p = ‖Z‖²/2`,
idempotence of the endomorphism of `ddC p` makes the differential
a horizontal isometry onto Euclidean space. In the Hermitian pairing
the target coefficient is one half, and the real metric is unscaled. -/
theorem IsPositiveForm.horizontal_isometry_of_half_sum_norm_sq (hw : IsPositiveForm w)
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
    BijOn D (range P.mulVec) univ := by
  intro P D
  let J := LinearMap.toMatrix' D.toLinearMap
  let B := (1 / 2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℂ)
  have hB : B.PosDef := PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 2)
  have hm : metricMatrix (ddC n X p) e z = Jᴴ * B * J := by
    dsimp only [B]
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    exact metricMatrix_ddC_half_sum_norm_sq Z hhol p hp e hz
  obtain ⟨hk, ho, hi, hb⟩ := hw.horizontal_isometry_of_gram (ddC n X p) e hz D hs hB hm hP
  have he (u v) (hv : v ∈ range P.mulVec) :
      star u ⬝ᵥ metricMatrix w e z *ᵥ v = (1 / 2 : ℝ) • (star (D u) ⬝ᵥ D v) := by
    rw [hi u v hv]
    dsimp only [B]
    rw [smul_mulVec, one_mulVec, dotProduct_smul]
  refine ⟨hk, ho, he, fun u v hv ↦ ?_, hb⟩
  have hr (x y : EuclideanSpace ℂ (Fin d)) : ⟪x, y⟫ = (inner ℂ x y).re := by
    rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [realMetricPairing_eq_re w e hz, he u v hv, Complex.smul_re, smul_eq_mul, hr,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm (star (D u))]
  change 2 * (1 / 2 * (D v ⬝ᵥ star (D u)).re) = (D v ⬝ᵥ star (D u)).re
  ring

end LeanGeometry.Kahler
