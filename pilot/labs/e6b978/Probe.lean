module
import LeanGeometry.GMT.Rectifiable.TangentPlane
import Mathlib.MeasureTheory.Integral.Bochner.Set
open Filter MeasureTheory Metric Set Topology
open scoped CompactlySupported ENNReal
#check Measure.integrableOn_of_bounded
#check norm_setIntegral_le_of_norm_le_const
#check setIntegral_eq_integral_of_forall_compl_eq_zero
#check Measure.restrict_restrict
#check setIntegral_sdiff
#check Set.inter_sdiff_distrib_left
#check Set.inter_subset_inter_left
#check Set.sdiff_subset
#check CompactlySupportedContinuousMap.norm_coe_le_norm
#check CompactlySupportedContinuousMap.norm_apply_le_norm
#check HasCompactSupport.isCompact
#check Bornology.IsBounded.exists_pos_norm_lt
#check Measure.restrict_apply
#check ennreal
