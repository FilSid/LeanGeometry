module

public import LeanGeometry.Bridges.Kahler.DiracNorm
public import LeanGeometry.Geometry.Kahler.DiracPullbackOperator
import LeanGeometry.Bridges.Kahler.DiracPullbackVolume
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Unitary pullback on smooth polyvectors

The pointwise transformation of the exterior Hermitian product and the
invariance of the weighted volume imply preservation of the weighted inner
product. The resulting bounded operators on the parity subspaces retain
every period of the original automorphism.
-/

public section
namespace LeanGeometry.Kahler.PolySection
noncomputable section

open KAWA MeasureTheory
open scoped ContDiff Manifold InnerProductSpace

local notation "V(" n ")" => (Fin n → ℂ)
local notation "I(" n ")" => 𝓘(ℂ, V(n))

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X] [T2Space X] [CompactSpace X]
    {w : ↥(closedForms n X)} {hw : IsPositiveForm w} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯}
    (b : ℕ) {E : X ≃ₜ X}
    (hE : ContMDiff I(n) I(n) ω E) (hEi : ContMDiff I(n) I(n) ω E.symm)
    (hf : ∀ x, f (E x) = f x)
    (hi : ∀ (e q : Chart n X) z, z ∈ e.val.target → E (e.val.symm z) ∈ q.val.source →
      let H := q.val ∘ E ∘ e.val.symm
      ContDiffAt ℂ ω H z ∧ ∀ a d, w.val e z ![a, d] =
        w.val q (H z) ![fderiv ℂ H z a, fderiv ℂ H z d])

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

include hf hi in
/-- Metric and potential preservation imply invariance of the weighted inner product. -/
theorem inner_pullback (u v : PolySection hw f) :
    ⟪pullback hw f E hE hEi u, pullback hw f E hE hEi v⟫_ℂ = ⟪u, v⟫_ℂ := by
  simp only [inner_eq_integral, pair_pullback hE hEi hi]
  exact (hw.measurePreserving_weightedVolume hf hi).integral_comp E.measurableEmbedding (u.pair v)

include hf hi in
theorem norm_pullback (u : PolySection hw f) : ‖pullback hw f E hE hEi u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
    InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), inner_pullback hE hEi hf hi]

include hf hi in
theorem norm_pullbackGrade (u : ↥(grade hw f b)) :
    ‖pullbackGrade hw f b E hE hEi u‖ = ‖u‖ :=
  norm_pullback hE hEi hf hi u.val

variable (hw f E)

/-- Pullback as a continuous linear operator in the weighted norm. -/
@[expose] def pullbackCLM : PolySection hw f →L[ℂ] PolySection hw f :=
  (pullback hw f E hE hEi).mkContinuous 1 fun u ↦ by rw [norm_pullback hE hEi hf hi, one_mul]

/-- Continuous pullback on one parity. -/
@[expose] def gradePullback : ↥(grade hw f b) →L[ℂ] ↥(grade hw f b) :=
  (pullbackCLM hw f E hE hEi hf hi).restrict fun _ hu ↦ pullback_mem_grade hE hEi hu

variable {hw f E}

@[simp] theorem pullbackCLM_apply (u : PolySection hw f) :
    pullbackCLM hw f E hE hEi hf hi u = pullback hw f E hE hEi u := rfl

@[simp] theorem gradePullback_apply (u : ↥(grade hw f b)) :
    gradePullback hw f b E hE hEi hf hi u = pullbackGrade hw f b E hE hEi u := rfl

theorem gradePullback_pow_apply (p : ℕ) (u : ↥(grade hw f b)) :
    (gradePullback hw f b E hE hEi hf hi ^ p) u = (pullbackGrade hw f b E hE hEi ^ p) u := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, gradePullback_apply, ih]

variable (hw f)

theorem gradePullback_pow_eq_one {p : ℕ} (hp : E ^ p = 1) :
    gradePullback hw f b E hE hEi hf hi ^ p = 1 := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  rw [gradePullback_pow_apply, pullbackGrade_pow_eq_one hw f b hE hEi hp]
  rfl

end
end LeanGeometry.Kahler.PolySection
