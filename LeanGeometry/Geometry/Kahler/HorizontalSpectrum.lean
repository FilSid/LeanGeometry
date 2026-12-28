module

public import LeanGeometry.Geometry.Kahler.FiberDensity
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # The limiting form is a projection

In Xu–Zhang Lemmas 3.6 and 3.7, the exterior-power coefficient is the
product of the nonzero eigenvalues. The pushforward identity forces a
positive Hermitian contraction to be a projection almost everywhere,
with real trace twice its complex rank.
-/

public section
namespace LeanGeometry.Kahler
open LinearMap MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {n : ℕ}

private theorem eigenvalue_mem_unit_interval {T : Module.End ℂ E}
    (hT : T.IsSymmetric) (hn : Module.finrank ℂ E = n)
    (h : ∀ v, (⟪v, T v⟫_ℂ).re ∈ Icc (0 : ℝ) (‖v‖ ^ 2)) (i : Fin n) :
    hT.eigenvalues hn i ∈ Icc (0 : ℝ) 1 := by
  have hi := h (hT.eigenvectorBasis hn i)
  rw [hT.apply_eigenvectorBasis, inner_smul_right, inner_self_eq_norm_sq_to_K,
    OrthonormalBasis.norm_eq_one, one_pow, RCLike.ofReal_one, one_pow, mul_one] at hi
  exact hi

private theorem trace_real_of_idempotent {T : Module.End ℂ E} (hp : T * T = T) :
    trace ℝ E (T.restrictScalars ℝ) = 2 * Module.finrank ℂ (LinearMap.range T) := by
  have hproj : IsProj ((LinearMap.range T).restrictScalars ℝ) (T.restrictScalars ℝ) := by
    refine ⟨fun x ↦ ⟨x, rfl⟩, ?_⟩
    rintro _ ⟨x,rfl⟩
    exact congrArg (fun L : Module.End ℂ E ↦ L x) hp
  rw [hproj.trace]
  change (Module.finrank ℝ (LinearMap.range T) : ℝ) = _
  rw [finrank_real_of_complex, Nat.cast_mul, Nat.cast_ofNat]

/-- The eigenvalue argument on one regular trivialization. The products
ignore the kernel, so no rank assumption or measurable eigenframe is
needed. The two conclusions concern the same operator at the same points. -/
theorem ae_projection_of_map_withDensity_eigenvalues_eq
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {π : X → Y} [SigmaFinite (μ.map π)]
    {P : X → Module.End ℂ E} (hπ : Measurable π) (hP : ∀ x, (P x).IsSymmetric)
    (hn : Module.finrank ℂ E = n)
    (hbound : ∀ᵐ x ∂μ, ∀ v, (⟪v, P x v⟫_ℂ).re ∈ Icc (0 : ℝ) (‖v‖ ^ 2))
    (hm : Measurable fun x ↦ ∏ i with (hP x).eigenvalues hn i ≠ 0, (hP x).eigenvalues hn i)
    (hmap : (μ.withDensity (fun x ↦ ENNReal.ofReal
      (∏ i with (hP x).eigenvalues hn i ≠ 0, (hP x).eigenvalues hn i))).map π = μ.map π) :
    ∀ᵐ x ∂μ, P x * P x = P x ∧
      trace ℝ E ((P x).restrictScalars ℝ) = 2 * Module.finrank ℂ (LinearMap.range (P x)) := by
  let a := fun x i ↦ if (hP x).eigenvalues hn i ≠ 0 then (hP x).eigenvalues hn i else 1
  have hb : ∀ᵐ x ∂μ, ∀ i, a x i ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [hbound] with x hx i
    dsimp only [a]
    split
    · exact eigenvalue_mem_unit_interval _ _ hx _
    · exact ⟨zero_le_one,le_rfl⟩
  simp only [Finset.prod_filter] at hm hmap
  filter_upwards [ae_eq_one_of_map_withDensity_prod_eq hπ hm hb hmap] with x hx
  have hp : P x * P x = P x := by
    apply ((hP x).eigenvectorBasis hn).toBasis.ext
    intro i
    rw [OrthonormalBasis.coe_toBasis, mul_apply_eq_comp, (hP x).apply_eigenvectorBasis,
      map_smul, (hP x).apply_eigenvectorBasis]
    by_cases hi : (hP x).eigenvalues hn i = 0
    · rw [hi, RCLike.ofReal_zero, zero_smul, zero_smul]
    have hi' : (hP x).eigenvalues hn i = 1 := by
      simpa only [a, ite_eq_left hi] using hx i
    rw [hi', RCLike.ofReal_one, one_smul]
  exact ⟨hp, trace_real_of_idempotent hp⟩

/-- For a continuous representative the projection and constant trace
identities extend over the exceptional set. Full support applies to the
total-space measure, including neighborhoods of exceptional points. -/
theorem projection_and_trace_of_ae {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure] {P : X → E →L[ℂ] E} {d : ℕ}
    (hc : Continuous P)
    (ha : ∀ᵐ x ∂μ, P x * P x = P x ∧
      trace ℝ E ((P x).toLinearMap.restrictScalars ℝ) = 2 * d) (x : X) :
    P x * P x = P x ∧ trace ℝ E ((P x).toLinearMap.restrictScalars ℝ) = 2 * d := by
  let T : (E →L[ℂ] E) →ₗ[ℝ] ℝ := (trace ℝ E).comp
    ((ContinuousLinearMap.coeLM ℝ).comp (ContinuousLinearMap.restrictScalarsₗ ℂ E E ℝ ℝ))
  have ht : Continuous (fun y ↦ trace ℝ E ((P y).toLinearMap.restrictScalars ℝ)) :=
    T.continuous_of_finiteDimensional.comp hc
  have hp := ((hc.mul hc).ae_eq_iff_eq μ hc).mp (ha.mono fun _ hy ↦ hy.1)
  have htr := (ht.ae_eq_iff_eq μ (continuous_const (y := (2 * d : ℝ)))).mp
    (ha.mono fun _ hy ↦ hy.2)
  exact ⟨congrFun hp x, congrFun htr x⟩

end LeanGeometry.Kahler
