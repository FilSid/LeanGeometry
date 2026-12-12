module

public import LeanGeometry.GMT.QValued.Sobolev
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import TauCeti.Geometry.Manifold.Riemannian.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Volume comparison on relatively compact coordinate domains

For the actual Riemannian volume measure, the density in a chart is
continuous and strictly positive. Its upper and lower bounds on a compact
subset give two-sided comparison with the pushforward of Lebesgue measure.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Filter Set Metric TopologicalSpace Bundle FiberBundle TauCeti
open scoped NNReal ENNReal Topology Manifold RealInnerProductSpace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {M : Type*} [TopologicalSpace M] [ChartedSpace X M]
    [IsManifold 𝓘(ℝ, X) 1 M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, X) x)]
    [IsContinuousRiemannianBundle X (fun x : M => TangentSpace 𝓘(ℝ, X) x)]
local notation "J" => 𝓘(ℝ, X)
local notation "vol" => riemannianVolume J M

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
private theorem chart_density_bounds (a : M) {U : Set M} (hne : U.Nonempty)
    (hk : IsCompact (closure U)) (hs : closure U ⊆ (chartAt X a).source) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x ∈ U,
      c ≤ chartVolumeDensity (I := J) a x ∧ chartVolumeDensity (I := J) a x ≤ C := by
  have : IsManifold J (0 + 1) M := by simpa using (inferInstance : IsManifold J 1 M)
  have : IsContMDiffRiemannianBundle J 0 X (fun x : M => TangentSpace J x) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  have hsub : closure U ⊆ (trivializationAt X (TangentSpace J) a).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact hs
  have hc := (contMDiffOn_chartVolumeDensity (I := J) (n := 0) a).continuousOn.mono hsub
  obtain ⟨x,hx,hmin⟩ := hk.exists_isMinOn hne.closure hc
  obtain ⟨y,hy,hmax⟩ := hk.exists_isMaxOn hne.closure hc
  exact ⟨_,_,chartVolumeDensity_pos a (hsub hx),chartVolumeDensity_pos a (hsub hy),
    fun z hz => ⟨hmin (subset_closure hz),hmax (subset_closure hz)⟩⟩

attribute [local instance 50] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- A positive finite pair of constants comparing Riemannian volume on U
with coordinate volume pushed forward by the inverse chart. -/
theorem dls_riemannian_volume_comparison [mX : MeasurableSpace X] [BorelSpace X] (σ : Measure X)
    [σ.IsAddHaarMeasure] (a : M) {U : Set M} (ho : IsOpen U)
    (hne : U.Nonempty) (hk : IsCompact (closure U)) (hs : closure U ⊆ (chartAt X a).source) :
    let ν := (σ.restrict ((chartAt X a) '' U)).map (chartAt X a).symm
    ∃ C D : ℝ≥0∞, C ≠ 0 ∧ C ≠ ∞ ∧ D ≠ 0 ∧ D ≠ ∞ ∧
      (vol).restrict U ≤ C • ν ∧ ν ≤ D • (vol).restrict U := by
  have hEq : mX = extChartAtMeasurableSpaceE (E := X) := BorelSpace.measurable_eq
  subst mX
  let e := chartAt X a
  let ρ := (Module.finBasis ℝ X).addHaar
  let k : ℝ≥0∞ := ρ.addHaarScalarFactor σ
  have hk0 : 0 < k := ENNReal.coe_pos.mpr
    (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure ρ σ)
  have hk' : k ≠ ∞ := ENNReal.coe_ne_top
  have he : U ⊆ e.source := subset_closure.trans hs
  have heo := e.isOpen_image_of_subset_source ho he
  have hem : AEMeasurable e.symm (σ.restrict (e '' U)) :=
    (e.continuousOn_symm.mono (e.image_source_eq_target ▸ image_mono he)).aemeasurable
      heo.measurableSet
  obtain ⟨c,C,hc,hC,hb⟩ := chart_density_bounds a hne hk hs
  let d := ENNReal.ofReal c * k
  have hd : d ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.mpr hc).ne' hk0.ne'
  have hd' : d ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hk'
  intro ν
  have hcomp (s : Set M) (hsm : MeasurableSet s) :
      d * ν s ≤ (vol).restrict U s ∧ (vol).restrict U s ≤ ENNReal.ofReal C * k * ν s := by
    have hsub : s ∩ U ⊆ e.source := inter_subset_right.trans he
    have him : e '' (s ∩ U) = e.symm ⁻¹' s ∩ e '' U := by
      rw [e.image_eq_target_inter_inv_preimage hsub,e.image_eq_target_inter_inv_preimage he,
        preimage_inter]
      exact inter_left_comm _ _ _
    have hms : MeasurableSet (e '' (s ∩ U)) := by
      have h' := (measurableEmbedding_extChartAt_restrict (I := J) a).measurableSet_image.mpr
        ((hsm.inter ho.measurableSet).preimage measurable_subtype_coe)
      rw [Set.image_domRestrict,extChartAt_source,inter_eq_self_of_subset_left hsub] at h'
      exact h'
    have hν : ρ (e '' (s ∩ U)) = k * ν s := by
      rw [Measure.isAddLeftInvariant_eq_smul ρ σ,Measure.smul_apply,him]
      change _ = k * ((σ.restrict (e '' U)).map e.symm) s
      rw [Measure.map_apply_of_aemeasurable hem hsm,Measure.restrict_apply' heo.measurableSet]
      rfl
    have hl (y : X) (hy : y ∈ e '' (s ∩ U)) :
        ENNReal.ofReal c ≤ ENNReal.ofReal (chartVolumeDensity (I := J) a (e.symm y)) ∧
        ENNReal.ofReal (chartVolumeDensity (I := J) a (e.symm y)) ≤ ENNReal.ofReal C := by
      obtain ⟨x,hx,rfl⟩ := hy
      rw [e.left_inv (he hx.2)]
      exact ⟨ENNReal.ofReal_le_ofReal (hb x hx.2).1, ENNReal.ofReal_le_ofReal (hb x hx.2).2⟩
    rw [Measure.restrict_apply hsm,riemannianVolume_apply_of_subset hsub,
      chartRiemannianVolume_apply a (hsm.inter ho.measurableSet),extChartAt_source,
      inter_eq_self_of_subset_left hsub]
    change ENNReal.ofReal c * k * ν s ≤
        ∫⁻ y in e '' (s ∩ U), ENNReal.ofReal (chartVolumeDensity (I := J) a (e.symm y)) ∂ρ ∧
      (∫⁻ y in e '' (s ∩ U), ENNReal.ofReal (chartVolumeDensity (I := J) a (e.symm y)) ∂ρ) ≤ _
    rw [mul_assoc,mul_assoc,← hν,← setLIntegral_const,← setLIntegral_const]
    exact ⟨setLIntegral_mono' hms (fun y hy => (hl y hy).1),
      setLIntegral_mono' hms (fun y hy => (hl y hy).2)⟩
  refine ⟨ENNReal.ofReal C * k,d⁻¹,mul_ne_zero (ENNReal.ofReal_pos.mpr hC).ne' hk0.ne',
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hk',ENNReal.inv_ne_zero.mpr hd',
    ENNReal.inv_ne_top.mpr hd,Measure.le_iff.mpr fun s hsm => (hcomp s hsm).2,?_⟩
  apply Measure.le_iff.mpr
  intro s hsm
  rw [Measure.smul_apply,smul_eq_mul]
  apply le_trans _ (mul_le_mul_right (hcomp s hsm).1 _)
  rw [← mul_assoc,ENNReal.inv_mul_cancel hd hd',one_mul]

end LeanGeometry.QValued
