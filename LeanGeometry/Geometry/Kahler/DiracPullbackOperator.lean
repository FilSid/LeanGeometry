module

public import LeanGeometry.Geometry.Kahler.DiracPullback
public import LeanGeometry.Geometry.Kahler.DiracOperator
public import LeanGeometry.Geometry.Kahler.DiracPairing
public import LeanGeometry.Geometry.Kahler.DiracMultiplier
import LeanGeometry.Geometry.Kahler.DiracLogChange
import LeanGeometry.Geometry.Kahler.DiracCodifferentialChange

/-! # Equivariance of the weighted Dirac operator

Scalar multiplication and the degree-zero unit are natural for every
biholomorphism. Preserving the metric gives equivariance of the Hermitian
pairing. Preserving the potential as well makes the Dirac operator
equivariant on all degrees and on the two parity subspaces.
-/

public section
namespace LeanGeometry.Kahler.PolySection

open KAWA Matrix Exterior Filter
open scoped ContDiff Manifold Topology

local notation "V(" n ")" => (Fin n → ℂ)
local notation "I(" n ")" => 𝓘(ℂ, V(n))
local notation "FunC(" n "," X ")" => C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℂ), ℂ⟯

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X] {w : ↥(closedForms n X)} {hw : IsPositiveForm w}
    {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {E : X ≃ₜ X}

/-- The scalar unit is fixed under pullback. -/
theorem pullback_vacuum (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯)
    (hE : ContMDiff I(n) I(n) ω E) (hEi : ContMDiff I(n) I(n) ω E.symm) :
    pullback hw f E hE hEi (vacuum hw f) = vacuum hw f := by
  refine ext fun e z hz ↦ ?_
  let q := achart V(n) (E (e.val.symm z))
  have hq : E (e.val.symm z) ∈ q.val.source := mem_chart_source _ _
  rw [pullback_coeff hE hEi _ e q hz hq, vacuum_coeff hw f q (q.val.map_source hq),
    vacuum_coeff hw f e hz, mulVec_single_one]
  funext I
  rw [Matrix.col_apply, lift_apply_empty, Pi.single_apply]

/-- The induced scalar action is precomposition by the original map. -/
theorem pullback_multiplier (hE : ContMDiff I(n) I(n) ω E) (hEi : ContMDiff I(n) I(n) ω E.symm)
    {h k : FunC(n, X)} (hk : ∀ x, k x = h (E x)) (u : PolySection hw f) :
    pullback hw f E hE hEi (multiplier hw f h u) =
      multiplier hw f k (pullback hw f E hE hEi u) := by
  refine ext fun e z hz ↦ ?_
  let q := achart V(n) (E (e.val.symm z))
  have hq : E (e.val.symm z) ∈ q.val.source := mem_chart_source _ _
  rw [pullback_coeff hE hEi _ e q hz hq, multiplier_coeff, multiplier_coeff, q.val.left_inv hq,
    hk, mulVec_smul, pullback_coeff hE hEi u e q hz hq]

/-- The Hermitian pairing transforms pointwise under a holomorphic isometry. -/
theorem pair_pullback (hE : ContMDiff I(n) I(n) ω E) (hEi : ContMDiff I(n) I(n) ω E.symm)
    (hi : ∀ (e q : Chart n X) z, z ∈ e.val.target → E (e.val.symm z) ∈ q.val.source →
      let H := q.val ∘ E ∘ e.val.symm
      ContDiffAt ℂ ω H z ∧ ∀ a b, w.val e z ![a, b] =
        w.val q (H z) ![fderiv ℂ H z a, fderiv ℂ H z b])
    (u v : PolySection hw f) (x : X) :
    (pullback hw f E hE hEi u).pair (pullback hw f E hE hEi v) x = u.pair v (E x) := by
  let e := achart V(n) x
  let q := achart V(n) (E x)
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  have hq : E (e.val.symm (e.val x)) ∈ q.val.source := by
    rw [e.val.left_inv hx]
    exact mem_chart_source _ _
  have hu := lift_mulVec_pullback_coeff hE hEi u e q hz hq
  have hv := lift_mulVec_pullback_coeff hE hEi v e q hz hq
  simp only [Function.comp_apply] at hu hv
  have hG := metricMatrix_eq_of_form_pullback e q (q.val.map_source hq)
    (fderiv ℂ (q.val ∘ E ∘ e.val.symm) (e.val x)) (hi e q _ hz hq).2
  have hp := u.pair_chart v q (q.val.map_source hq)
  rw [q.val.left_inv hq] at hp
  have he := pair_chart (pullback hw f E hE hEi u) (pullback hw f E hE hEi v) e hz
  rw [← e.val.left_inv hx, he, hp, hG, ← hu, ← hv, lift_mul, lift_mul, lift_conjTranspose,
    star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

/-- A holomorphic isometry preserving the potential intertwines the weighted Dirac operator. -/
theorem pullback_dirac (hE : ContMDiff I(n) I(n) ω E) (hEi : ContMDiff I(n) I(n) ω E.symm)
    (hf : ∀ x, f (E x) = f x)
    (hi : ∀ (e q : Chart n X) z, z ∈ e.val.target → E (e.val.symm z) ∈ q.val.source →
      let H := q.val ∘ E ∘ e.val.symm
      ContDiffAt ℂ ω H z ∧ ∀ a b, w.val e z ![a, b] =
        w.val q (H z) ![fderiv ℂ H z a, fderiv ℂ H z b])
    (u : PolySection hw f) :
    pullback hw f E hE hEi (dirac hw f u) = dirac hw f (pullback hw f E hE hEi u) := by
  refine ext fun e z hz ↦ ?_
  let q := achart V(n) (E (e.val.symm z))
  let H := q.val ∘ E ∘ e.val.symm
  let J := fun y ↦ LinearMap.toMatrix' (fderiv ℂ H y).toLinearMap
  let v := pullback hw f E hE hEi u
  have hq : E (e.val.symm z) ∈ q.val.source := mem_chart_source _ _
  have ht : H z ∈ q.val.target := q.val.map_source hq
  obtain ⟨hH, hJ, hG, hL⟩ := hw.chartLogWeight_isometry (F := E) (f := f) (g := f) e q hz hq
    E.continuous.continuousAt hf (hi e q)
  have he : ∀ᶠ y in 𝓝 z, u.coeff q (H y) = lift (J y) *ᵥ v.coeff e y := by
    filter_upwards [e.val.open_target.eventually_mem hz,
      (E.continuous.continuousAt.comp (e.val.continuousAt_symm hz)).eventually
        (q.val.open_source.eventually_mem hq)] with y hy hyq
    exact (lift_mulVec_pullback_coeff hE hEi u e q hy hyq).symm
  have hd : lift (J z) *ᵥ (pullback hw f E hE hEi (dirac hw f u)).coeff e z =
      lift (J z) *ᵥ (dirac hw f v).coeff e z := by
    rw [lift_mulVec_pullback_coeff hE hEi _ e q hz hq, dirac_coeff u q ht, dirac_coeff v e hz]
    exact polyDirac_change (hH.of_le (by simp)) hJ
      ((v.smooth e hz).differentiableAt (by simp))
      ((u.smooth q ht).differentiableAt (by simp)) he hG
      ((hw.chartLogWeight_smooth f q ht).differentiableAt (by simp)) hL
  have hd' := congrArg (lift (J z)⁻¹ *ᵥ ·) hd
  rw [mulVec_mulVec, mulVec_mulVec, ← lift_mul,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hJ), lift_one,
    one_mulVec, one_mulVec] at hd'
  exact hd'

/-- The equivariance identity between the two parity subspaces. -/
theorem pullbackGrade_gradeDirac (b : ℕ) (hE : ContMDiff I(n) I(n) ω E)
    (hEi : ContMDiff I(n) I(n) ω E.symm) (hf : ∀ x, f (E x) = f x)
    (hi : ∀ (e q : Chart n X) z, z ∈ e.val.target → E (e.val.symm z) ∈ q.val.source →
      let H := q.val ∘ E ∘ e.val.symm
      ContDiffAt ℂ ω H z ∧ ∀ a b, w.val e z ![a, b] =
        w.val q (H z) ![fderiv ℂ H z a, fderiv ℂ H z b])
    (u : ↥(grade hw f b)) :
    pullbackGrade hw f ((b + 1) % 2) E hE hEi (gradeDirac hw f b u) =
      gradeDirac hw f b (pullbackGrade hw f b E hE hEi u) :=
  Subtype.ext (pullback_dirac hE hEi hf hi u.val)

end LeanGeometry.Kahler.PolySection
