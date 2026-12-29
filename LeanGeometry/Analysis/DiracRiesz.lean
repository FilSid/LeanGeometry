module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Complex L² representatives for test functionals

An L² bound allows a functional to descend to the subspace of L² classes
of the tests, even when distinct tests agree almost everywhere. Hahn–Banach
extends this functional and Riesz representation gives a density. Conjugating
the Riesz vector yields the bilinear integral pairing used in weak equations.
Restricting the estimate to a measurable set gives a representative supported
there, including for scalar and finite families of smooth chart tests.
-/

public section
namespace LeanGeometry.DiracCompletion

open MeasureTheory
open scoped InnerProductSpace Distributions

section Representation

variable {X M : Type*} [MeasurableSpace X] {μ : Measure X}
  [AddCommGroup M] [Module ℂ M]

private theorem exists_extension_of_norm_le {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (J : M →ₗ[ℂ] H) (ℓ : M →ₗ[ℂ] ℂ) {C : ℝ}
    (h : ∀ v, ‖ℓ v‖ ≤ C * ‖J v‖) :
    ∃ g : H →L[ℂ] ℂ, ‖g‖ ≤ |C| ∧ ∀ v, g (J v) = ℓ v := by
  have hk : J.ker ≤ ℓ.ker := by
    intro v hv
    have hv' := h v
    rw [LinearMap.mem_ker.mp hv, norm_zero, mul_zero] at hv'
    exact norm_le_zero_iff.mp hv'
  let f := (J.ker.liftQ ℓ hk).comp J.quotKerEquivRange.symm.toLinearMap
  have hf (v : M) (hv : J v ∈ J.range) : f ⟨J v, hv⟩ = ℓ v := by
    change J.ker.liftQ ℓ hk (J.quotKerEquivRange.symm ⟨J v, hv⟩) = ℓ v
    rw [J.quotKerEquivRange_symm_apply_image]
    rfl
  have hb (w : J.range) : ‖f w‖ ≤ |C| * ‖w‖ := by
    obtain ⟨_, v, rfl⟩ := w
    refine (congrArg norm (hf v ⟨v, rfl⟩)).trans_le ?_
    exact (h v).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  obtain ⟨g, hg, hg'⟩ := exists_extension_norm_eq J.range (f.mkContinuous |C| hb)
  refine ⟨g, hg'.trans_le (ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) hb), ?_⟩
  intro v
  exact (hg ⟨J v, v, rfl⟩).trans (hf v _)

/-- L² representation for a linear family of scalar tests on any measure space.
The bound already forces the functional to respect almost-everywhere equality. -/
theorem exists_integral_mul_of_le_eLpNorm
    (F : M →ₗ[ℂ] (X → ℂ)) (hF : ∀ v, MemLp (F v) 2 μ)
    (ℓ : M →ₗ[ℂ] ℂ) {C : ℝ}
    (h : ∀ v, ‖ℓ v‖ ≤ C * (eLpNorm (F v) 2 μ).toReal) :
    ∃ u : X → ℂ, MemLp u 2 μ ∧ (eLpNorm u 2 μ).toReal ≤ |C| ∧
      ∀ v, ℓ v = ∫ x, u x * F v x ∂μ := by
  let J : M →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := fun v ↦ (hF v).toLp (F v)
      map_add' := fun v w ↦ by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (Filter.EventuallyEq.of_eq (map_add F v w))
      map_smul' := fun c v ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (Filter.EventuallyEq.of_eq (map_smul F c v)) }
  have hb (v : M) : ‖ℓ v‖ ≤ C * ‖J v‖ := by
    change ‖ℓ v‖ ≤ C * ‖(hF v).toLp (F v)‖
    rw [Lp.norm_toLp]
    exact h v
  obtain ⟨g, hg, hgv⟩ := exists_extension_of_norm_le J ℓ hb
  let w := (InnerProductSpace.toDual ℂ (Lp ℂ 2 μ)).symm g
  refine ⟨star (w : X → ℂ), (Lp.memLp w).star, ?_, ?_⟩
  · rw [eLpNorm_star, ← Lp.norm_def]
    exact ((InnerProductSpace.toDual ℂ (Lp ℂ 2 μ)).symm.norm_map g).trans_le hg
  · intro v
    have hv : ⟪w, J v⟫_ℂ = ℓ v :=
      (InnerProductSpace.toDual_symm_apply (x := J v) (y := g)).trans (hgv v)
    rw [← hv, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hF v).coeFn_toLp] with x hx
    change ⟪w x, (hF v).toLp (F v) x⟫_ℂ = star (w x) * F v x
    rw [hx, RCLike.inner_apply, mul_comm]
    rfl

/-- If only the part of the test in `K` enters the bound, the density can be
chosen to vanish pointwise outside `K`. -/
theorem exists_supported_integral_mul_of_le_eLpNorm
    {K : Set X} (hK : MeasurableSet K)
    (F : M →ₗ[ℂ] (X → ℂ)) (hF : ∀ v, MemLp (F v) 2 (μ.restrict K))
    (ℓ : M →ₗ[ℂ] ℂ) {C : ℝ}
    (h : ∀ v, ‖ℓ v‖ ≤ C * (eLpNorm (F v) 2 (μ.restrict K)).toReal) :
    ∃ u : X → ℂ, MemLp u 2 μ ∧ Function.support u ⊆ K ∧ (eLpNorm u 2 μ).toReal ≤ |C| ∧
      ∀ v, ℓ v = ∫ x, u x * F v x ∂μ := by
  obtain ⟨u, hu, hu', heq⟩ := exists_integral_mul_of_le_eLpNorm F hF ℓ h
  refine ⟨K.indicator u, (memLp_indicator_iff_restrict hK.nullMeasurableSet).mpr hu,
    Set.support_indicator_subset, ?_, ?_⟩
  · rwa [eLpNorm_indicator_eq_eLpNorm_restrict hK.nullMeasurableSet]
  · intro v
    rw [heq, ← integral_indicator hK]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ K.indicator_mul_left u (F v))

end Representation

section Tests

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] [OpensMeasurableSpace V] {μ : Measure V} [IsFiniteMeasureOnCompacts μ]
  {Ω : TopologicalSpace.Opens V}

private noncomputable def testMap (Ω : TopologicalSpace.Opens V) : 𝓓(Ω, ℂ) →ₗ[ℂ] (V → ℂ) where
  toFun v := v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Riesz representation for complex smooth tests compactly supported in an open chart. -/
theorem exists_integral_mul_test (ℓ : 𝓓(Ω, ℂ) →ₗ[ℂ] ℂ) {C : ℝ}
    (h : ∀ v, ‖ℓ v‖ ≤ C * (eLpNorm v 2 μ).toReal) :
    ∃ u : V → ℂ, MemLp u 2 μ ∧ (eLpNorm u 2 μ).toReal ≤ |C| ∧
      ∀ v, ℓ v = ∫ x, u x * v x ∂μ :=
  exists_integral_mul_of_le_eLpNorm (μ := μ) (testMap Ω)
    (fun v ↦ v.continuous.memLp_of_hasCompactSupport v.hasCompactSupport) ℓ h

/-- A bound in the restricted L² norm gives a density supported in the same set. -/
theorem exists_supported_integral_mul_test {K : Set V} (hK : MeasurableSet K)
    (ℓ : 𝓓(Ω, ℂ) →ₗ[ℂ] ℂ) {C : ℝ}
    (h : ∀ v, ‖ℓ v‖ ≤ C * (eLpNorm v 2 (μ.restrict K)).toReal) :
    ∃ u : V → ℂ, MemLp u 2 μ ∧ Function.support u ⊆ K ∧ (eLpNorm u 2 μ).toReal ≤ |C| ∧
      ∀ v, ℓ v = ∫ x, u x * v x ∂μ :=
  exists_supported_integral_mul_of_le_eLpNorm (μ := μ) hK (testMap Ω)
    (fun v ↦ v.continuous.memLp_of_hasCompactSupport v.hasCompactSupport) ℓ h

/-- A functional on finitely many scalar chart tests can be represented componentwise.
It suffices to bound each coordinate inclusion separately. -/
theorem exists_supported_integral_mul_test_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Set V} (hK : MeasurableSet K) (ℓ : (ι → 𝓓(Ω, ℂ)) →ₗ[ℂ] ℂ) {C : ι → ℝ}
    (h : ∀ i v, ‖ℓ (Pi.single i v)‖ ≤ C i * (eLpNorm v 2 (μ.restrict K)).toReal) :
    ∃ u : ι → V → ℂ, (∀ i, MemLp (u i) 2 μ) ∧ (∀ i, Function.support (u i) ⊆ K) ∧
      (∀ i, (eLpNorm (u i) 2 μ).toReal ≤ |C i|) ∧
      ∀ v, ℓ v = ∑ i, ∫ x, u i x * v i x ∂μ := by
  choose u hu hs hb hv using fun i ↦
    exists_supported_integral_mul_test (μ := μ) hK
      (ℓ.comp (LinearMap.single ℂ (fun _ : ι ↦ 𝓓(Ω, ℂ)) i)) (C := C i) (h i)
  refine ⟨u, hu, hs, hb, fun v ↦ ?_⟩
  calc
    ℓ v = ℓ (∑ i, Pi.single i (v i)) := congrArg ℓ (Finset.univ_sum_single v).symm
    _ = ∑ i, ℓ (Pi.single i (v i)) := map_sum _ _ _
    _ = _ := Finset.sum_congr rfl fun i _ ↦ hv i (v i)

end Tests
end LeanGeometry.DiracCompletion
