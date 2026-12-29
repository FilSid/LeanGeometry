module

public import LeanGeometry.Bridges.Kahler.DiracMultiplierNorm
import LeanGeometry.Analysis.DiracRiesz
import LeanGeometry.Bridges.Kahler.DiracAdjoint
import LeanGeometry.Bridges.Kahler.DiracRellichNorm
import LeanGeometry.Geometry.Kahler.DiracTestExtension
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Local L² representatives of dual functionals on smooth polyvectors

A smooth cutoff supported in a chart turns a bounded global functional into
a finite family of distributions supported in a compact subset of the chart.
Upper bounds for the weighted norm give L² densities for these distributions.
A second cutoff matching the global coefficients near that compact set recovers
the value on arbitrary smooth sections.
-/

public section
namespace LeanGeometry.Kahler.PolySection

open KAWA MeasureTheory DiracCompletion
open scoped ContDiff Manifold Distributions

noncomputable section

local notation "Idx(" n "," b ")" => {I : Finset (Fin n) // Finset.card I % 2 = b}
local notation "V(" n ")" => (Fin n → ℂ)

variable {n b : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold 𝓘(ℂ, V(n)) ω X] [T2Space X] [CompactSpace X]
  {w : ↥(closedForms n X)} {hw : IsPositiveForm w} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯}
  {K : Set V(n)} {Ω : TopologicalSpace.Opens V(n)}

local notation "FunC" => C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℂ), ℂ⟯

omit [IsManifold 𝓘(ℂ, V(n)) ω X] [T2Space X] [CompactSpace X] in
private theorem exists_tests_eq (e : Chart n X)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hΩ : (Ω : Set V(n)) ⊆ e.val.target)
    (t : ↥(grade hw f b)) :
    ∃ v : Idx(n,b) → 𝓓(Ω, ℂ), ∀ i z, z ∈ K → v i z = t.val.coeff e z i.val := by
  have hsm (i : Idx(n,b)) :
      ContDiffOn ℝ ∞ (fun z ↦ t.val.coeff e z i.val) (Ω : Set V(n)) :=
    fun z hz ↦ (contDiffAt_pi.mp (t.val.smooth e (hΩ hz)) i.val).contDiffWithinAt
  choose g hg hc hs _ heq using fun i ↦ (hsm i).exists_contDiff_eventuallyEq_on_isCompact
    hK Ω.isOpen hKΩ
  exact ⟨fun i ↦ ⟨g i, hg i, hc i, hs i⟩, fun i z hz ↦ (heq i z hz).eq_of_nhds⟩

private theorem gradeMultiplier_eq_of_coeff_eq (e : Chart n X) (h : FunC)
    (hs : tsupport (h : X → ℂ) ⊆ e.val ⁻¹' K ∩ e.val.source)
    {t u : ↥(grade hw f b)}
    (heq : ∀ z ∈ K, t.val.coeff e z = u.val.coeff e z) :
    gradeMultiplier hw f b h t = gradeMultiplier hw f b h u := by
  refine Subtype.ext (ext fun q z hz ↦ ?_)
  rw [gradeMultiplier_apply, gradeMultiplier_apply, multiplier_coeff, multiplier_coeff]
  by_cases hx : q.val.symm z ∈ tsupport (h : X → ℂ)
  · obtain ⟨hK, he⟩ := hs hx
    have hq : e.val.symm (e.val (q.val.symm z)) ∈ q.val.source := by
      rw [e.val.left_inv he]
      exact q.val.map_target hz
    have hc (v : PolySection hw f) := v.change e q (e.val.map_source he) hq
    simp only [e.val.left_inv he, q.val.right_inv hz] at hc
    rw [hc t.val, hc u.val, heq _ hK]
  rw [image_eq_zero_of_notMem_tsupport hx, zero_smul, zero_smul]

private theorem gradeMultiplier_extend_eq (e : Chart n X) (h : FunC)
    (hs : tsupport (h : X → ℂ) ⊆ e.val ⁻¹' K ∩ e.val.source) (hKt : K ⊆ e.val.target)
    (hΩ : (Ω : Set V(n)) ⊆ e.val.target)
    (t : ↥(grade hw f b)) (v : Idx(n,b) → 𝓓(Ω, ℂ))
    (heq : ∀ i z, z ∈ K → v i z = t.val.coeff e z i.val) :
    gradeMultiplier hw f b h (extendGrade hw f e b hΩ v) = gradeMultiplier hw f b h t := by
  refine gradeMultiplier_eq_of_coeff_eq e h hs fun z hz ↦ ?_
  funext I
  by_cases hI : I.card % 2 = b
  · exact (extendGrade_coeff hw f e b hΩ v z ⟨I, hI⟩).trans (heq _ z hz)
  rw [(extendGrade hw f e b hΩ v).property e z (hKt hz) I hI, t.property e z (hKt hz) I hI]

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

private theorem exists_norm_bound_on_support (μ : Measure V(n)) [μ.IsAddHaarMeasure]
    (e : Chart n X) (h : FunC) (hK : IsCompact K) (hKt : K ⊆ e.val.target)
    (hs : tsupport (h : X → ℂ) ⊆ e.val ⁻¹' K ∩ e.val.source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : PolySection hw f, ‖multiplier hw f h t‖ ^ 2 ≤
      C * ∑ I, ∫ z in K, ‖t.coeff e z I‖ ^ 2 ∂μ := by
  obtain ⟨_, _, C, hC, hb⟩ :=
    exists_setIntegral_pair_chart_bounds (hw := hw) (f := f) μ e hK hKt
  obtain ⟨A, hA, hpair⟩ := exists_pair_bound_multiplier hw f h
  refine ⟨A * C, mul_nonneg hA hC.le, fun t ↦ ?_⟩
  let u := multiplier hw f h t
  let S := e.val ⁻¹' K ∩ e.val.source
  have hu (x) (hx : x ∉ S) : (u.pair u x).re = 0 := by
    rw [show u.pair u x = 0 from pair_multiplier_zero h t u (fun h' ↦ hx (hs h'))]
    rfl
  rw [norm_sq_eq_integral, ← setIntegral_eq_integral_of_forall_compl_eq_zero hu, mul_assoc]
  calc
    _ ≤ ∫ x in S, A * (t.pair t x).re ∂hw.weightedVolume f :=
      integral_mono (u.pair_integrable u).re.integrableOn
        ((t.pair_integrable t).re.const_mul A).integrableOn (hpair t)
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hb t).2 hA

omit [CompactSpace X] in
private theorem single_norm_sq (μ : Measure V(n)) [μ.IsAddHaarMeasure] (e : Chart n X)
    (hΩ : (Ω : Set V(n)) ⊆ e.val.target) (I : Idx(n,b)) (v : 𝓓(Ω, ℂ)) :
    (∑ J, ∫ z in K, ‖(extendGrade hw f e b hΩ (Pi.single I v)).val.coeff e z J‖ ^ 2 ∂μ) =
      (eLpNorm v 2 (μ.restrict K)).toReal ^ 2 := by
  have hv : MemLp v 2 (μ.restrict K) := v.continuous.memLp_of_hasCompactSupport v.hasCompactSupport
  rw [← Lp.norm_toLp _ hv, hv.norm_toLp_sq, Finset.sum_eq_single I.val]
  · simp only [extendGrade_coeff_single, Pi.single_eq_same]
  · intro J _ hJ
    simp only [extendGrade_coeff_single, Pi.single_eq_of_ne hJ, norm_zero,
      zero_pow (by decide : 2 ≠ 0), integral_zero]
  · simp

private theorem exists_bound_single (μ : Measure V(n)) [μ.IsAddHaarMeasure]
    (e : Chart n X) (h : FunC) (hK : IsCompact K) (hKt : K ⊆ e.val.target)
    (hs : tsupport (h : X → ℂ) ⊆ e.val ⁻¹' K ∩ e.val.source)
    (hΩ : (Ω : Set V(n)) ⊆ e.val.target) (ℓ : ↥(grade hw f b) →L[ℂ] ℂ) :
    ∃ C : ℝ, ∀ I (v : 𝓓(Ω, ℂ)),
      ‖ℓ (gradeMultiplier hw f b h (extendGrade hw f e b hΩ (Pi.single I v)))‖ ≤
      C * (eLpNorm v 2 (μ.restrict K)).toReal := by
  obtain ⟨C, hC, hb⟩ := exists_norm_bound_on_support (hw := hw) (f := f) μ e h hK hKt hs
  refine ⟨‖ℓ‖ * √C, fun I v ↦ (ℓ.le_opNorm _).trans ?_⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg ℓ)
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg)
  rw [mul_pow, Real.sq_sqrt hC, ← single_norm_sq (hw := hw) (f := f) μ e hΩ I v]
  exact hb _

omit [IsManifold 𝓘(ℂ, V(n)) ω X] [T2Space X] [CompactSpace X] in
private theorem integral_mul_eq (μ : Measure V(n)) [μ.IsAddHaarMeasure] (e : Chart n X)
    (t : ↥(grade hw f b)) (u : Idx(n,b) → V(n) → ℂ) (v : Idx(n,b) → 𝓓(Ω, ℂ))
    (hu : ∀ i, MemLp (u i) 2 μ) (hs : ∀ i, Function.support (u i) ⊆ K)
    (hv : ∀ i z, z ∈ K → v i z = t.val.coeff e z i.val) :
    (∑ i, ∫ z, u i z * v i z ∂μ) = ∫ z, ∑ i, u i z * t.val.coeff e z i.val ∂μ := by
  have hi (i : Idx(n,b)) : Integrable (fun z ↦ u i z * v i z) μ := by
    have ht : MemLp (v i) 2 μ := (v i).continuous.memLp_of_hasCompactSupport (v i).hasCompactSupport
    exact (hu i).integrable_mul ht
  rw [← integral_finsetSum _ fun i _ ↦ hi i]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ Finset.sum_congr rfl fun i _ ↦ ?_)
  by_cases hz : z ∈ K
  · rw [hv i z hz]
  rw [show u i z = 0 from not_not.mp (fun hn ↦ hz (hs i hn)), zero_mul, zero_mul]

/-- In local coordinates a bounded functional applied after a cutoff is integration
against a finite family of L² densities with common compact support inside the chart. -/
theorem exists_gradeMultiplier_density (μ : Measure V(n)) [μ.IsAddHaarMeasure]
    (e : Chart n X) (h : FunC) (hs : tsupport (h : X → ℂ) ⊆ e.val.source)
    (ℓ : ↥(grade hw f b) →L[ℂ] ℂ) :
    ∃ (K : Set V(n)) (u : Idx(n,b) → V(n) → ℂ), IsCompact K ∧ K ⊆ e.val.target ∧
      (∀ i, MemLp (u i) 2 μ) ∧ (∀ i, Function.support (u i) ⊆ K) ∧
      ∀ t : ↥(grade hw f b),
        ℓ (gradeMultiplier hw f b h t) = ∫ z, ∑ i, u i z * t.val.coeff e z i.val ∂μ := by
  let K := e.val '' tsupport (h : X → ℂ)
  have hK : IsCompact K :=
    (isClosed_tsupport _).isCompact.image_of_continuousOn (e.val.continuousOn.mono hs)
  have hKt : K ⊆ e.val.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.val.map_source (hs hx)
  have hsub : tsupport (h : X → ℂ) ⊆ e.val ⁻¹' K ∩ e.val.source :=
    fun x hx ↦ ⟨⟨x, hx, rfl⟩, hs hx⟩
  let Ω : TopologicalSpace.Opens V(n) := ⟨e.val.target, e.val.open_target⟩
  have hΩ : (Ω : Set V(n)) ⊆ e.val.target := Set.Subset.rfl
  let L := ℓ.toLinearMap.comp
    ((gradeMultiplier hw f b h).toLinearMap.comp (extendGrade hw f e b hΩ))
  obtain ⟨C, hb⟩ := exists_bound_single μ e h hK hKt hsub hΩ ℓ
  obtain ⟨u, hu, huK, _, heq⟩ := exists_supported_integral_mul_test_pi (μ := μ)
    hK.measurableSet L (C := fun _ ↦ C) hb
  refine ⟨K, u, hK, hKt, hu, huK, fun t ↦ ?_⟩
  obtain ⟨v, hv⟩ := exists_tests_eq e hK hKt hΩ t
  calc
    ℓ (gradeMultiplier hw f b h t) = L v :=
      congrArg ℓ (gradeMultiplier_extend_eq e h hsub hKt hΩ t v hv).symm
    _ = ∑ i, ∫ z, u i z * v i z ∂μ := heq v
    _ = _ := integral_mul_eq μ e t u v hu huK hv

end
end LeanGeometry.Kahler.PolySection
