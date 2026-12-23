module
import LeanGeometry.GMT.Rectifiable.TangentPlane
import Mathlib.MeasureTheory.Integral.Bochner.Set
open Filter MeasureTheory Metric Set Topology 
open scoped CompactlySupported ENNReal
#check Set.inter_subset_inter_left
#check setIntegral_sdiff
#check norm_setIntegral_le_of_norm_le_const
#check setIntegral_eq_integral_of_forall_compl_eq_zero
#check IntegrableOn.of_bound
#check integrableOn_iff_integrable_of_support_subset
#check Measure.restrict_apply
#check Measure.restrict_restrict
#check Metric.isBounded_iff_subset_ball
#check Bornology.IsBounded.subset_ball_lt
#check Bornology.IsBounded.exists_pos_norm_le
#check HasCompactSupport.isCompact
#check HasCompactSupport.isBounded_range
#check CompactlySupportedContinuousMap.norm_coe_le_norm
#check CompactlySupportedContinuousMap.toBoundedContinuousFunction
#check mul_sub
#check MeasureTheory.measureReal_def
#check inv_mul_lt_iff₀
#check subset_tsupport
