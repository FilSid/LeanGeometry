module

public import LeanGeometry.GMT.QValued.DLSSliceField
import LeanGeometry.GMT.QValued.DLSApproxDiffSpeed
import LeanGeometry.GMT.QValued.DLSScalarLocality
import LeanGeometry.GMT.QValued.LipschitzSobolev
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-! # All directional derivatives of a distance probe -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Set Metric Bornology
open scoped Topology ContDiff RealInnerProductSpace ENNReal

variable {m : ℕ} {x : Source m} {r R : ℝ}
local notation "X" => Source m
local notation "S" => (sphere (0:X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "e" => fun j : Fin m => EuclideanSpace.single j (1:ℝ)
attribute [local instance] matchingMetric
open TauCeti
open scoped NNReal

variable {n Q : ℕ} {Ω : Opens (Source m)} {f : Source m → Sym (Source n) Q}
  {a : Source m → Fin Q → Source n} {L : Source m → Fin Q → Source m →L[ℝ] Source n}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))

private theorem probe_slope {u : X → Sym (Source n) Q} {T : Sym (Source n) Q}
    {b : Fin Q → Source n} {M : Fin Q → X →L[ℝ] Source n}
    (h : HasQFDerivAt u b M x) (hd : DifferentiableAt ℝ (fun t => matchingDist (u t) T) x)
    (v : X) :
    |fderiv ℝ (fun t => matchingDist (u t) T) x v| ≤ Real.sqrt (∑ i, ‖M i v‖^2) := by
  have hl := hd.hasFDerivAt.hasLineDerivAt v
  refine le_of_tendsto_of_tendsto (hasDerivAt_iff_tendsto_slope.mp hl).abs (h.metric_speed v) ?_
  filter_upwards with t
  rw [slope_def_field,abs_div,zero_smul,add_zero,sub_zero,← Real.dist_eq]
  exact div_le_div_of_nonneg_right (dist_dist_dist_le_left (u _) (u _) T) (abs_nonneg t)

/-- The gradient of a fixed distance probe is bounded in all directions
simultaneously by the approximate differential of the configuration. -/
theorem dls_probe_directional_bound (hb : IsBounded (Ω : Set X))
    (hf : MemMetricSobolev Ω 2 f)
    (hd : ∀ᵐ y ∂μΩ, HasApproxQFDerivAt f (a y) (L y) y)
    (T : Sym (Source n) Q) {G : X → X}
    (hg : ∀ j, MemLp (fun y => G y j) 2 μΩ)
    (hw : ∀ j, IsWeakPartial Ω (fun y => matchingDist (f y) T) (fun y => G y j) j) :
    ∀ᵐ y ∂μΩ, ∀ v : X, |⟪G y,v⟫| ≤ Real.sqrt (∑ i, ‖L y i v‖^2) := by
  have hc : ∀ᵐ y ∂μΩ, ∃ b M, HasApproxQFDerivAt f b M y ∧
      ∀ v : X, |⟪G y,v⟫| ≤ Real.sqrt (∑ i, ‖M i v‖^2) := by
    apply hf.ae_of_differentiable_coincidences
    intro u K hK
    let w := fun t => matchingDist (u t) T
    have hu := (memMetricSobolev_of_lipschitz Ω Ω.isOpen hb hK.dist_le_mul 2 hf.1).1
    obtain ⟨_,hB⟩ := hu.2.2
    choose A hA hw' _ using (hB.2 T).2
    have hl : LipschitzWith K w := LipschitzWith.of_dist_le_mul fun y z =>
      (dist_dist_dist_le_left (u y) (u z) T).trans (hK.dist_le_mul y z)
    have hl' : LocallyLipschitzOn Ω w := fun _ _ => ⟨_,univ,univ_mem,hl.lipschitzOnWith⟩
    have hd' := hl'.hasWeakFDerivOn_fderiv (Ω := Ω) (μ := volume)
    have he := dls_partial_eq_on hb hf.1 (hf.probe_memLp T) (hu.probe_memLp T) hg hA hw hw'
    filter_upwards [ae_all_iff.mpr he,ae_restrict_of_ae hl.ae_differentiableAt,
      ae_all_iff.mpr fun j => ((hw' j).line hf.1 (hu.probe_memLp T) (hA j)).ae_eq
        (hd'.hasWeakLineDerivOn _)] with y hy hdw hD hfu b M hM v
    have hcoord (j) : G y j = fderiv ℝ w y (e j) :=
      (hy j (by rw [hfu])).trans (hD j)
    have hv : ⟪G y,v⟫ = fderiv ℝ w y v := by
      rw [PiLp.inner_apply,← dls_sum_coord_apply v]
      exact Finset.sum_congr rfl fun j _ => by simp [hcoord]
    rw [hv]
    exact probe_slope hM hdw v
  filter_upwards [hc,hd] with y hy hy' v
  obtain ⟨b,M,hm,hv⟩ := hy
  obtain ⟨τ,_,hL⟩ := hm.unique hy'
  rw [← hL] at hv
  rw [← Equiv.sum_comp τ (fun i => ‖L y i v‖ ^ 2)]
  exact hv v

end LeanGeometry.QValued
