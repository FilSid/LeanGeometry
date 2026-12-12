module

public import LeanGeometry.GMT.QValued.DLSRadialTraceLimit
public import LeanGeometry.GMT.QValued.DLSFrequencyEndpoint
import LeanGeometry.GMT.QValued.DLSProbeSobolev
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# DLS Corollary 3.18 with a Sobolev trace at the outer sphere

At radius R we use the Sobolev trace defined by interior ball averages
of the scalar distance probes. The energy there is the total interior
energy. No continuous extension to the closed ball or extra positivity
assumption on the outer trace is required.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology TauCeti
open scoped ENNReal NNReal RealInnerProductSpace ContDiff Distributions Gradient
attribute [local instance] matchingMetric

variable {d : ℕ} {x : Source (d+1)} {r R : ℝ}
local notation "X" => Source (d+1)
local notation "S" => (sphere (0:X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "V" => (Opens.mk (ball x R) isOpen_ball)
local notation "μB" => volume.restrict (ball x R)
variable {n Q : ℕ} {f g : Source (d+1) → Sym (Source n) Q}

/-- The Almgren height is continuous from the left up to the Sobolev trace. -/
theorem dls_height_trace_limit (hR : 0 < R) (hf : MemMetricSobolev V 2 f)
    (hc : ContinuousOn f (ball x R)) (ht : HasSobolevTrace V f g) :
    Tendsto (dlsHeight f x) (𝓝[<] R) (𝓝 (dlsHeight g x R)) := by
  let T := Sym.replicate Q (0:Source n)
  have hp : ContinuousOn (fun y => matchingDist (f y) T) (ball x R) :=
    continuous_dist.comp_continuousOn (hc.prodMk (continuousOn_const (c:=T)))
  have hh := dls_radial_trace_limit hR (dlsProbeW1p_value (Ω:=V) hf T) hp (ht.2.2 T)
  have h : Tendsto id (𝓝[<] R) (𝓝 R) := tendsto_id.mono_left nhdsWithin_le_nhds
  exact (h.pow d).mul hh

/-- Frequency at the endpoint when g is the trace of the interior map f. -/
@[expose] def dlsTraceFrequency (f g : X → Sym (Source n) Q) (x : X) (R : ℝ) :=
  R * dlsBallEnergy f x R / dlsHeight g x R

private theorem energy_limit (hR : 0 < R) (hf : MemMetricSobolev V 2 f) :
    Tendsto (dlsBallEnergy f x) (𝓝[<] R) (𝓝 (dlsBallEnergy f x R)) := by
  obtain ⟨_,_,_,_,hd⟩ := dls_memLp_derivative_labels (Ω:=V) isBounded_ball hf
  have hD := (dls_ball_energy_ac hf hd hR.le (x:=x) Subset.rfl).1.continuousOn
  rw [uIcc_of_le hR.le] at hD
  have hleft : Tendsto id (𝓝[<] R) (𝓝[Icc 0 R] R) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_id.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [Ioo_mem_nhdsLT hR] with z hz using ⟨hz.1.le,hz.2.le⟩
  exact (hD R ⟨hR.le,le_rfl⟩).tendsto.comp hleft

/-- The endpoint in (3.43) and (3.44) for arbitrary trace representatives.
Trace positivity and the left limit of frequency are included. -/
theorem dls_corollary_3_18_trace
    (hmin : IsDirMinimizing V f) (hc : ContinuousOn f (ball x R))
    (ht : HasSobolevTrace V f g) (hp : ∀ s ∈ Ioo 0 R, 0 < dlsHeight f x s)
    (hr : r ∈ Ioo 0 R) :
    let H := dlsNormalizedHeight f x
    let D := dlsNormalizedEnergy f x
    let I := dlsFrequency f x
    let H₀ := dlsNormalizedHeight g x R
    let I₀ := dlsTraceFrequency f g x R
    0 < dlsHeight g x R ∧ Tendsto I (𝓝[<] R) (𝓝 I₀) ∧
    ((r/R) ^ (2*I₀) * H₀ ≤ H r ∧ H r ≤ (r/R) ^ (2*I r) * H₀) ∧
    (0 < I₀ → I r / I₀ * (r/R) ^ (2*I₀) * D R ≤ D r ∧
      D r ≤ (r/R) ^ (2*I r) * D R) := by
  intro H D I H₀ I₀
  have hR := hr.1.trans hr.2
  have h₁ : Tendsto id (𝓝[<] R) (𝓝 R) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hd := energy_limit hR hmin.sobolev
  have hh := dls_height_trace_limit hR hmin.sobolev hc ht
  have hH : Tendsto H (𝓝[<] R) (𝓝 H₀) := hh.div (h₁.pow _) (pow_pos hR _).ne'
  have hD : Tendsto D (𝓝[<] R) (𝓝 (D R)) := hd.div (h₁.rpow_const (.inl hR.ne')) (Real.rpow_pos_of_pos hR _).ne'
  have hbase : Tendsto (fun z => r / z) (𝓝[<] R) (𝓝 (r/R)) :=
    tendsto_const_nhds.div h₁ hR.ne'
  have hup := hbase.rpow_const (p:=2*I r) (Or.inl (div_pos hr.1 hR).ne')
  have he : ∀ᶠ z in 𝓝[<] R,
      ((r/z) ^ (2*I z) * H z ≤ H r ∧ H r ≤ (r/z) ^ (2*I r) * H z) ∧
      (0 < I z → I r / I z * (r/z) ^ (2*I z) * D z ≤ D r ∧
        D r ≤ (r/z) ^ (2*I r) * D z) := by
    filter_upwards [Ioo_mem_nhdsLT hr.2] with z hz using
      dls_corollary_3_18 isBounded_ball hmin hc Subset.rfl hp hr.1 hz.1.le hz.2
  have hupper := ge_of_tendsto (hup.mul hH) (he.mono fun _ h => h.1.2)
  have hpos : 0 < dlsHeight g x R := by
    refine lt_of_le_of_ne (dls_height_nonneg _ _ hR.le) ?_
    intro hz
    have hzero : H₀ = 0 := by unfold H₀ dlsNormalizedHeight; rw [← hz,zero_div]
    rw [hzero,mul_zero] at hupper
    exact (show 0 < H r from div_pos (hp _ hr) (pow_pos hr.1 _)).not_ge hupper
  have hI : Tendsto I (𝓝[<] R) (𝓝 I₀) := (h₁.mul hd).div hh hpos.ne'
  have hlo := hbase.rpow (hI.const_mul 2) (Or.inl (div_pos hr.1 hR).ne')
  refine ⟨hpos,hI,⟨le_of_tendsto (hlo.mul hH) (he.mono fun _ h => h.1.1),hupper⟩,fun hi => ?_⟩
  have h := (he.and (hI.eventually (lt_mem_nhds hi))).mono fun _ h => h.1.2 h.2
  exact ⟨le_of_tendsto (((tendsto_const_nhds.div hI hi.ne').mul hlo).mul hD)
    (h.mono fun _ he => he.1),ge_of_tendsto (hup.mul hD) (h.mono fun _ he => he.2)⟩

/-- The original single-function notation is valid when the value
assigned on the outer sphere agrees with the Sobolev trace. -/
theorem dls_corollary_3_18_up_to_trace
    (hmin : IsDirMinimizing V f) (hc : ContinuousOn f (ball x R))
    (ht : HasSobolevTrace V f f) (hp : ∀ s ∈ Ioo 0 R, 0 < dlsHeight f x s)
    {t : ℝ} (hr : 0 < r) (hrt : r < t) (htR : t ≤ R) :
    let H := dlsNormalizedHeight f x
    let D := dlsNormalizedEnergy f x
    let I := dlsFrequency f x
    ((r/t) ^ (2*I t) * H t ≤ H r ∧ H r ≤ (r/t) ^ (2*I r) * H t) ∧
    (0 < I t → I r / I t * (r/t) ^ (2*I t) * D t ≤ D r ∧ D r ≤ (r/t) ^ (2*I r) * D t) := by
  rcases htR.eq_or_lt with rfl | htR
  · exact (dls_corollary_3_18_trace hmin hc ht hp ⟨hr,hrt⟩).2.2
  exact dls_corollary_3_18 isBounded_ball hmin hc Subset.rfl hp hr hrt.le htR

end LeanGeometry.QValued
