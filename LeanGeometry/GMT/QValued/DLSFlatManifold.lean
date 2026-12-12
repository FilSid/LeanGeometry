module

public import LeanGeometry.GMT.QValued.DLSPoincareFrame
public import TauCeti.Geometry.Manifold.Riemannian.Restriction
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Euclidean open submanifolds

All preferred charts are the inclusion into the model space. In the induced
flat metric the canonical frame reads coordinate vectors unchanged. The
chart volume density relative to the chosen model basis is constant.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Filter Set Metric TopologicalSpace Bundle FiberBundle TauCeti Riemannian.Tensor
open scoped ENNReal Manifold RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Opens E}
local notation "J" => 𝓘(ℝ, E)

/-- The ambient coordinate frame identifies an open subset's tangent space
isometrically with the model space. -/
@[expose] def dlsFlatFrame (x : U) : TangentSpace J x ≃ₗᵢ[ℝ] E where
  toLinearEquiv := (TauCeti.Manifold.tangentSpaceOpenEquiv (I := J) x).toLinearEquiv.trans
    (NormedSpace.fromTangentSpace (x : E)).toLinearEquiv
  norm_map' := by
    intro v
    rw [TauCeti.Manifold.norm_tangentSpace_open,norm_tangentSpace_vectorSpace]
    rfl

omit [FiniteDimensional ℝ E] in
private theorem flat_apply (x : U) (v : TangentSpace J x) :
    dlsFlatFrame x v = (show E from v) := by
  change NormedSpace.fromTangentSpace (x : E)
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := J) x v) = _
  rw [TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
  rfl

omit [FiniteDimensional ℝ E] in
private theorem flatFrame_apply (a x : U) {ι : Type*} (b : Module.Basis ι ℝ E) (i : ι) :
    dlsFlatFrame x ((trivializationAt E (TangentSpace J) a).localFrame b i x) = b i := by
  have hx : x ∈ (chartAt E a).source := by rw [show chartAt E a = chartAt E x from rfl]; exact mem_chart_source E x
  have hbase : x ∈ (trivializationAt E (TangentSpace J) a).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet]
  have he : achart E a = achart E x := rfl
  have hh : x ∈ (tangentBundleCore J U).baseSet (achart E x) := by
    rw [tangentBundleCore_baseSet]
    exact mem_chart_source E x
  rw [flat_apply,← TauCeti.Manifold.symmL_basis_eq_localFrame b hbase i,
    TangentBundle.symmL_trivializationAt_eq_core hx,he]
  exact (tangentBundleCore J U).coordChange_self _ _ hh (b i)

private theorem flat_density (a x : U) :
    chartVolumeDensity (I := J) a x = chartVolumeDensity (I := J) a a := by
  have he : chartGramMatrix (I := J) a x = chartGramMatrix (I := J) a a := by
    ext i j
    rw [chartGramMatrix_apply,chartGramMatrix_apply,chartLocalFrame_def,
      ← (dlsFlatFrame x).inner_map_map,← (dlsFlatFrame a).inner_map_map]
    simp only [flatFrame_apply]
  rw [chartVolumeDensity_def,chartVolumeDensity_def,he]

theorem dls_flat_continuous (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    IsContinuousRiemannianBundle E (fun x : E => TangentSpace 𝓘(ℝ, E) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := 0)

attribute [local instance] dls_flat_continuous
attribute [local instance 50] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- Flat Riemannian volume pushes forward to a positive finite multiple
of Haar measure on the open domain, without a compact-closure assumption. -/
theorem dls_flat_volume [mE : MeasurableSpace E] [BorelSpace E] (σ : Measure E)
    [σ.IsAddHaarMeasure] (a : U) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧
      (riemannianVolume J U).map Subtype.val = c • σ.restrict (U : Set E) := by
  have hEq : mE = extChartAtMeasurableSpaceE (E := E) := BorelSpace.measurable_eq
  subst mE
  let ρ := (Module.finBasis ℝ E).addHaar
  let d := ENNReal.ofReal (chartVolumeDensity (I := J) a a)
  let k : ℝ≥0∞ := ρ.addHaarScalarFactor σ
  have hd : 0 < d := ENNReal.ofReal_pos.mpr (chartVolumeDensity_pos a (by
    rw [TangentBundle.trivializationAt_baseSet]
    exact mem_chart_source E a))
  have hk : 0 < k := ENNReal.coe_pos.mpr
    (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure ρ σ)
  refine ⟨d * k,mul_ne_zero hd.ne' hk.ne',
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top,?_⟩
  ext s hs
  rw [Measure.map_apply measurable_subtype_coe hs,Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply hs]
  have hsub : (Subtype.val : U → E) ⁻¹' s ⊆ (chartAt E a).source := fun y _ => by
    rw [show chartAt E a = chartAt E y from rfl]
    exact mem_chart_source E y
  rw [riemannianVolume_apply_of_subset hsub,
    chartRiemannianVolume_apply a (hs.preimage measurable_subtype_coe),
    extChartAt_source,inter_eq_self_of_subset_left hsub]
  have him : (extChartAt J a) '' ((Subtype.val : U → E) ⁻¹' s) = s ∩ U := by
    change (Subtype.val : U → E) '' (Subtype.val ⁻¹' s) = _
    rw [image_preimage_eq_inter_range,Subtype.range_coe]
  rw [him]
  have hconst : (fun y => ENNReal.ofReal (chartVolumeDensity (I := J) a
      ((extChartAt J a).symm y))) = fun _ => d :=
    funext fun _ => congrArg ENNReal.ofReal (flat_density a _)
  rw [hconst,setLIntegral_const,mul_assoc]
  change d * ρ _ = _
  rw [Measure.isAddLeftInvariant_eq_smul ρ σ,Measure.smul_apply]
  rfl

/-- The Euclidean preferred chart sends each coordinate frame vector back
to the corresponding standard basis vector. -/
theorem dls_flat_chartVector {m : ℕ} {V : Opens (Source m)} (a x : V) (i : Fin m) :
    dlsFlatFrame x (dlsChartVector a i x) = EuclideanSpace.single i 1 := by
  rw [dlsChartVector,flatFrame_apply]
  simp

end LeanGeometry.QValued
