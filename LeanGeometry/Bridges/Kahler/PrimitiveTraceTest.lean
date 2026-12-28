module

public import LeanGeometry.Bridges.Kahler.LeviCoordinates

/-! # Taking the trace in the weak base Hessian identity

The coordinate line pairings contain a factor of two on each side.
Summing over the coordinate vectors gives integration by parts for
the trace in the flat horizontal frame.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix MeasureTheory TopologicalSpace
open scoped ContDiff Distributions Topology

variable {d : ℕ}
local notation "E" => EuclideanSpace ℂ (Fin d)
local notation "V" => (Fin d → ℂ)
local notation "q" => euclideanModelEquiv d
local notation "M" => Matrix (Fin d) (Fin d) ℂ

private theorem coord_trace (A : M) :
    (∑ i : Fin d, 2 * (star (Pi.single i 1 : V) ⬝ᵥ (A *ᵥ Pi.single i 1)).re) =
      2 * A.trace.re := by
  simp only [Pi.star_single,star_one,single_dotProduct,one_mul,mulVec_single_one,
    Matrix.col_apply,Matrix.trace,Matrix.diag_apply,Complex.re_sum,Finset.mul_sum]

/-- The trace of the test Hessian is integrable and supported on the
same compact set as its undifferentiated test. -/
theorem integrable_trace_levi_test (B : Opens E) (η : 𝓓(B, ℝ)) :
    let χ := (η : E → ℝ) ∘ q
    let Z := fun x ↦ leviMatrix (fderiv ℝ (fderiv ℝ χ) ((euclideanModelEquiv d).symm x))
    Integrable (fun x ↦ (Z x).trace.re) ∧ ∀ x, x ∉ tsupport η → (Z x).trace.re = 0 := by
  intro χ Z
  have hc : Continuous (fun x ↦ (Z x).trace.re) := by
    have hχ : ContDiff ℝ 2 χ := (η.contDiff.of_le (by simp)).comp
      (euclideanModelEquiv d).contDiff
    have hd := (hχ.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)
    have hh := hd.continuous.comp (euclideanModelEquiv d).symm.continuous
    simp only [Z,Matrix.trace,Matrix.diag_apply,leviMatrix,Matrix.of_apply,leviValue,Complex.re_sum]
    fun_prop
  have hz (x : E) (hx : x ∉ tsupport η) : (Z x).trace.re = 0 := by
    have he : χ =ᶠ[𝓝 ((euclideanModelEquiv d).symm x)] (fun _ ↦ 0) := by
      have h := (euclideanModelEquiv d).continuous.continuousAt (x := (euclideanModelEquiv d).symm x)
      rw [ContinuousAt,(euclideanModelEquiv d).apply_symm_apply] at h
      exact (notMem_tsupport_iff_eventuallyEq.mp hx).comp_tendsto h
    simp only [Z,(he.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]
    simp [Matrix.trace,leviMatrix,leviValue]
  exact ⟨hc.integrable_of_hasCompactSupport
    (HasCompactSupport.intro' η.hasCompactSupport (isClosed_tsupport _) (fun x hx ↦ hz x hx)),hz⟩

/-- Weak integration by parts for a flat trace, including integrability
of both weighted terms for every smooth compact test. -/
theorem integral_trace_weakLevi (B : Opens E) (β : E → M) (b : E → ℝ)
    (hb : LocallyIntegrableOn b B volume)
    (h : ∀ v : V, let L := fun x ↦ 2 * (star v ⬝ᵥ (β x *ᵥ v)).re
      LocallyIntegrableOn L B volume ∧ ∀ η : 𝓓(B, ℝ),
        (∫ x, weakLevi η (q v) x * b x) = ∫ x, η x * L x)
    (η : 𝓓(B, ℝ)) :
    let χ := (η : E → ℝ) ∘ q
    let Z := fun x ↦ leviMatrix (fderiv ℝ (fderiv ℝ χ) ((euclideanModelEquiv d).symm x))
    Integrable (fun x ↦ (Z x).trace.re * b x) ∧
      Integrable (fun x ↦ η x * (β x).trace.re) ∧
      (∫ x, (Z x).trace.re * b x) = ∫ x, η x * (β x).trace.re := by
  intro χ Z
  let u := fun i : Fin d ↦ (Pi.single i 1 : V)
  let F := fun i x ↦ weakLevi η (q (u i)) x * b x
  let G := fun i x ↦ η x * (2 * (star (u i) ⬝ᵥ (β x *ᵥ u i)).re)
  have hi (i : Fin d) : Integrable (F i) := integrable_weakLevi_test_mul hb η _
  have hj (i : Fin d) : Integrable (G i) := η.integrable_smul (h (u i)).1
  have he (x : E) (i : Fin d) :
      weakLevi η (q (u i)) x = 2 * (star (u i) ⬝ᵥ (Z x *ᵥ u i)).re := by
    let z := (euclideanModelEquiv d).symm x
    have hd : ContDiffAt ℝ 2 χ z :=
      (η.contDiff.of_le (by simp)).contDiffAt.comp z (euclideanModelEquiv d).contDiff.contDiffAt
    have hk : χ ∘ (euclideanModelEquiv d).symm = η := by
      funext y
      simp [χ]
    have hl := weakLevi_coordinates hd (u i)
    rw [hk,show q z = x from (euclideanModelEquiv d).apply_symm_apply _,localDDC,
      extDeriv_dC_apply_I hd] at hl
    exact hl
  have hF (x : E) : (Z x).trace.re * b x = (∑ i, F i x) / 2 := by
    simp only [F,he,← Finset.sum_mul,u,coord_trace]
    ring
  have hG (x : E) : η x * (β x).trace.re = (∑ i, G i x) / 2 := by
    simp only [G,u]
    rw [← Finset.mul_sum,coord_trace]
    ring
  simp only [hF,hG]
  refine ⟨(integrable_finsetSum _ fun i _ ↦ hi i).div_const _,
    (integrable_finsetSum _ fun i _ ↦ hj i).div_const _,?_⟩
  rw [integral_div,integral_div,integral_finsetSum _ (fun i _ ↦ hi i),
    integral_finsetSum _ (fun i _ ↦ hj i)]
  exact congrArg (· / 2) (Finset.sum_congr rfl fun i _ ↦ (h (u i)).2 η)

end LeanGeometry.Kahler
