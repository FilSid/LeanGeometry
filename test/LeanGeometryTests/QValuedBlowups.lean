module

import LeanGeometry.GMT.QValued.DLSBlowupGeneral
import LeanGeometry.GMT.QValued.DLSFrequencyEndpoint
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedBlowups
open LeanGeometry.QValued MeasureTheory Filter Metric Set Topology TopologicalSpace Bornology
open scoped ENNReal NNReal RealInnerProductSpace
attribute [local instance] matchingMetric
variable {m n Q : ℕ} {Ω : Opens (Source m)} {f : Source m → Sym (Source n) Q}
  {a : Source m → Fin Q → Source n} {L : Source m → Fin Q → Source m →L[ℝ] Source n}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))


variable {x y : Source m} {r R α : ℝ}


variable [NeZero m] [NeZero n] [NeZero Q]

example (hmin : IsDirMinimizing ⟨ball x R,isOpen_ball⟩ f)
    (hc : ContinuousOn f (ball x R)) (hR : 0 < R) (hz : f x = Sym.replicate Q 0)
    (hD : ∀ r ∈ Ioo 0 R, 0 < dlsBallEnergy f x r)
    {ρ : ℕ → ℝ} (ht : Tendsto ρ atTop (𝓝[>] (0 : ℝ))) :
    ∃ (α : ℝ) (d : ℕ → ℕ) (g : Source m → Sym (Source n) Q), 0 < α ∧
      Tendsto (dlsFrequency f x) (𝓝[>] (0:ℝ)) (𝓝 α) ∧ StrictMono d ∧
      TendstoLocallyUniformly (fun j => dlsBlowup f x (ρ (d j))) g atTop ∧
      Continuous g ∧ HasDirichletEnergy (ball (0 : Source m) 1) g 1 ∧
      (∀ U : Opens (Source m), IsBounded (U : Set (Source m)) → IsDirMinimizing U g) ∧
      ∀ y : Source m, g y = dilate (‖y‖ ^ α) (g (‖y‖⁻¹ • y)) := by
  obtain ⟨a,ha,hi,h⟩ := dls_theorem_3_19 hmin hc hR hz hD
  obtain ⟨d,g,hd,hg,h⟩ := h ρ ht
  exact ⟨a,d,g,ha,hi,hd,hg,h.continuous,h.unit_energy,h.minimizing,h.ray⟩

example (hmin : IsDirMinimizing ⟨ball x R,isOpen_ball⟩ f)
    (hR : 0 < R) (hz : dlsEssentialRep f x = Sym.replicate Q 0)
    (hD : ∀ r ∈ Ioo 0 R, 0 < dlsBallEnergy f x r) :
    ∃ α : ℝ, 0 < α ∧ HasDLSBlowupLimit (dlsEssentialRep f) x α :=
  dls_representative_blowup hmin hR hz hD

example {n Q : ℕ} [NeZero n] [NeZero Q] {f : Source 2 → Sym (Source n) Q}
    {x : Source 2} (hmin : IsDirMinimizing ⟨ball x R,isOpen_ball⟩ f)
    (hc : ContinuousOn f (ball x R)) (hR : 0 < R) (hz : f x = Sym.replicate Q 0)
    (hD : ∀ r ∈ Ioo 0 R, 0 < dlsBallEnergy f x r) :
    ∃ α : ℝ, 0 < α ∧ 1 / (Q:ℝ) ≤ α ∧ HasDLSBlowupLimit f x α :=
  dls_theorem_3_19_planar hmin hc hR hz hD

example (hr : 0 < r) (hD : 0 < dlsBallEnergy f x r) (hf : MemMetricSobolev (ball x r) 2 f) :
    HasDirichletEnergy (ball (0 : Source m) 1) (dlsBlowup f x r) 1 :=
  dlsBlowup_unit_energy hr hD hf

example (hmin : IsDirMinimizing ⟨ball x R,isOpen_ball⟩ f)
    (hc : ContinuousOn f (closedBall x R)) (hp : ∀ s ∈ Ioc 0 R, 0 < dlsHeight f x s)
    (hr : 0 < r) (hrR : r ≤ R) :
    (r/R) ^ (2*dlsFrequency f x R) * dlsNormalizedHeight f x R ≤ dlsNormalizedHeight f x r ∧
      dlsNormalizedHeight f x r ≤ (r/R) ^ (2*dlsFrequency f x r) * dlsNormalizedHeight f x R :=
  (dls_corollary_3_18_endpoint isBounded_ball hmin (hc.mono ball_subset_closedBall)
    Subset.rfl hc hp hr hrR le_rfl).1

assert_no_sorry LeanGeometry.QValued.IsSobolevBound.congr_ae
assert_no_sorry LeanGeometry.QValued.HasDirichletEnergy.congr_ae
assert_no_sorry LeanGeometry.QValued.IsDirMinimizing.congr_ae
assert_no_sorry LeanGeometry.QValued.HasDLSBlowupLimit
assert_no_sorry LeanGeometry.QValued.dls_theorem_3_19_of_radial_inequality
assert_no_sorry LeanGeometry.QValued.dls_representative_blowup_of_radial_inequality
assert_no_sorry LeanGeometry.QValued.dls_theorem_3_19_planar
assert_no_sorry LeanGeometry.QValued.dls_eventual_holder_compact
assert_no_sorry LeanGeometry.QValued.dlsBlowup_holder_estimate
assert_no_sorry LeanGeometry.QValued.dlsBlowup_eventually
assert_no_sorry LeanGeometry.QValued.dlsBlowup_compact
assert_no_sorry LeanGeometry.QValued.dls_weak_of_uniform
assert_no_sorry LeanGeometry.QValued.dls_minimum_of_eventual_uniform
assert_no_sorry LeanGeometry.QValued.dls_height_tendsto
assert_no_sorry LeanGeometry.QValued.dls_theorem_3_19
assert_no_sorry LeanGeometry.QValued.dls_representative_blowup
assert_no_sorry LeanGeometry.QValued.dlsSphereMeanSq
assert_no_sorry LeanGeometry.QValued.dlsSphereMeanSq_continuous
assert_no_sorry LeanGeometry.QValued.dlsSphereMeanSq_deriv
assert_no_sorry LeanGeometry.QValued.dls_height_pos_of_energy
assert_no_sorry LeanGeometry.QValued.dls_frequency_lower_of_decay
assert_no_sorry LeanGeometry.QValued.dls_tendsto_mul_zero_pos
assert_no_sorry LeanGeometry.QValued.dls_positive_frequency_limit
assert_no_sorry LeanGeometry.QValued.dls_energy_ratio_tendsto
assert_no_sorry LeanGeometry.QValued.dlsBlowup_energy_tendsto
assert_no_sorry LeanGeometry.QValued.dlsBlowup_frequency_tendsto
assert_no_sorry LeanGeometry.QValued.dlsBlowupScale
assert_no_sorry LeanGeometry.QValued.dlsBlowup
assert_no_sorry LeanGeometry.QValued.dlsBlowupScale_pos
assert_no_sorry LeanGeometry.QValued.dlsBlowupScale_sq
assert_no_sorry LeanGeometry.QValued.dlsBlowup_center
assert_no_sorry LeanGeometry.QValued.dlsBlowup_mapsTo
assert_no_sorry LeanGeometry.QValued.dlsBlowup_continuousOn
assert_no_sorry LeanGeometry.QValued.dlsBlowup_minimizing
assert_no_sorry LeanGeometry.QValued.dlsBlowup_energy
assert_no_sorry LeanGeometry.QValued.dlsBlowup_unit_energy
assert_no_sorry LeanGeometry.QValued.dlsBlowup_height
assert_no_sorry LeanGeometry.QValued.dlsBlowup_frequency
assert_no_sorry LeanGeometry.QValued.IsDLSTangent
assert_no_sorry LeanGeometry.QValued.IsDLSTangent.ray
assert_no_sorry LeanGeometry.QValued.dlsBlowup_limit_ball
assert_no_sorry LeanGeometry.QValued.dlsBlowup_tangent
assert_no_sorry LeanGeometry.QValued.dlsScaleTarget
assert_no_sorry LeanGeometry.QValued.dls_scale_cancel
assert_no_sorry LeanGeometry.QValued.dls_scale_probe
assert_no_sorry LeanGeometry.QValued.IsSobolevBound.scaleTarget
assert_no_sorry LeanGeometry.QValued.IsLeastSobolevBound.scaleTarget
assert_no_sorry LeanGeometry.QValued.HasDirichletEnergy.scaleTarget
assert_no_sorry LeanGeometry.QValued.SameSobolevTrace.scaleTarget
assert_no_sorry LeanGeometry.QValued.IsDirMinimizing.scaleTarget
assert_no_sorry LeanGeometry.QValued.dlsZoom_reverse
assert_no_sorry LeanGeometry.QValued.SameSobolevTrace.zoom
assert_no_sorry LeanGeometry.QValued.IsDirMinimizing.zoom
assert_no_sorry LeanGeometry.QValued.dlsZoom_symm_preimage_ball
assert_no_sorry LeanGeometry.QValued.HasDirichletEnergy.rescale
assert_no_sorry LeanGeometry.QValued.IsDirMinimizing.rescale
assert_no_sorry LeanGeometry.QValued.dls_corollary_3_18_endpoint
assert_no_sorry LeanGeometry.QValued.dls_formula_3_42

end LeanGeometryTests.QValuedBlowups
