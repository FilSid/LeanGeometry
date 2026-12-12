module

public import LeanGeometry.GMT.QValued.DLSComplexDensity
public import LeanGeometry.GMT.QValued.DLSMetricTraceAll
import LeanGeometry.GMT.QValued.DLSTraceBall
import LeanGeometry.GMT.QValued.HirschRetraction
import Mathlib.Tactic.Linarith

/-! # Sobolev traces under the power map

For DLS Lemma 3.12 the trace of the rolled function must agree with
the roll of the trace. Here the two traces are actual ball-average
Sobolev traces. The continuity of the boundary datum is not needed.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric Filter TopologicalSpace
open scoped Topology ENNReal NNReal
attribute [local instance] matchingMetric

local notation "𝔹" => (ball (0:Source 2) 1)
local notation "Ω" => (dlsUnitBall (Source 2))
local notation "ν" => dlsBoundaryMeasure Ω

variable {n Q : ℕ}

private theorem boundary_measure : ν = (μH[1]).restrict (sphere (0:Source 2) 1) := by
  change (μH[(2:ℕ)- (1:ℝ)]).restrict (frontier 𝔹) = _
  rw [frontier_ball _ one_ne_zero]
  norm_num

private theorem sphere_power_lipschitz (Q : ℕ) :
    LipschitzOnWith Q (fun x => dlsPlane (dlsPlane.symm x ^ Q)) (sphere (0:Source 2) 1) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [mem_sphere,dist_zero_right] at hx hy
  rw [dlsPlane.isometry.dist_eq,NNReal.coe_natCast]
  induction Q with
  | zero => simp
  | succ Q ih =>
    let a := dlsPlane.symm x
    let b := dlsPlane.symm y
    have h₁ : dist (a^Q*a) (a^Q*b) = dist x y := by
      rw [dist_eq_norm,← mul_sub,norm_mul,norm_pow,← dist_eq_norm]
      unfold a b
      rw [dlsPlane.symm.norm_map,hx,one_pow,one_mul,dlsPlane.symm.isometry.dist_eq]
    have h₂ : dist (a^Q*b) (b^Q*b) = dist (a^Q) (b^Q) := by
      rw [dist_eq_norm,← sub_mul,norm_mul,← dist_eq_norm,show ‖b‖ = 1 from
        (dlsPlane.symm.norm_map y).trans hy,mul_one]
    rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul,add_comm]
    exact (dist_triangle _ (a^Q * b) _).trans (add_le_add h₁.le (h₂.le.trans ih))

/-- Surface-null exceptional sets remain null on taking any root branch. -/
theorem dlsRootPoint_ae (i : Fin Q) {P : Source 2 → Prop} (hp : ∀ᵐ x ∂ν, P x) :
    ∀ᵐ x ∂ν, P (dlsRootPoint i x) := by
  rw [boundary_measure,ae_iff,Measure.restrict_apply' isClosed_sphere.measurableSet] at hp ⊢
  let S := {x | ¬ P x} ∩ sphere (0:Source 2) 1
  have h := ((sphere_power_lipschitz Q).mono (show S ⊆ _ from inter_subset_right)).hausdorffMeasure_image_le
    (d := 1) zero_le_one
  have hz : μH[1] S = 0 := hp
  rw [hz,mul_zero] at h
  refine measure_mono_null ?_ (nonpos_iff_eq_zero.mp h)
  intro x hx
  have h₁ := hx.2
  rw [mem_sphere,dist_zero_right] at h₁
  refine ⟨dlsRootPoint i x,⟨hx.1,?_⟩,?_⟩
  · rw [mem_sphere,dist_zero_right]
    exact dlsRootPoint_norm i h₁
  · simp only [dlsRootPoint,dlsPlane.symm_apply_apply,dlsRootBranch_pow,dlsPlane.apply_symm_apply]

private theorem ae_regular_boundary :
    ∀ᵐ x ∂ν, ‖x‖ = 1 ∧ dlsPlane.symm x ∈ Complex.slitPlane := by
  rw [boundary_measure]
  let : NullSingletonClass (μH[1] : Measure (Source 2)) :=
    Measure.nullSingletonClass_hausdorff _ zero_lt_one
  have hne : ∀ᵐ x ∂(μH[1] : Measure (Source 2)), x ≠ dlsPlane (-1) := by simp [ae_iff]
  filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet,ae_restrict_of_ae hne] with x hx hn
  rw [mem_sphere,dist_zero_right] at hx
  refine ⟨hx,Complex.mem_slitPlane_iff.mpr ?_⟩
  by_contra! h
  apply hn
  apply dlsPlane.symm.injective
  rw [dlsPlane.symm_apply_apply]
  have he := Complex.normSq_eq_norm_sq (dlsPlane.symm x)
  rw [Complex.normSq_apply,dlsPlane.symm.norm_map,hx,h.2] at he
  apply Complex.ext
  · simp only [Complex.neg_re,Complex.one_re]
    nlinarith [h.1]
  · simpa only [Complex.neg_im, Complex.one_im, neg_zero] using h.2

/-- Intrinsic density limits determine the Sobolev trace on this disk. -/
private theorem disk_trace_iff {f a : Source 2 → Sym (Source n) Q}
    (hf : MemMetricSobolev 𝔹 2 f) :
    HasSobolevTrace Ω f a ↔ ∀ᵐ x ∂ν, Tendsto f (dlsInteriorDensity Ω x) (𝓝 (a x)) := by
  rw [← hasSobolevTraceAt_two]
  exact hasSobolevTraceAt_iff_density (n := 1) (IsDLSLipschitzDomain.ball _ _)
    isBounded_ball hf


theorem rollDisk_one {E : Type*} (ζ : ℂ → E) (x : ℂ) :
    rollDisk 1 ζ x = Sym.replicate 1 (ζ x) := by
  have h := rollDisk_labels (Q:=1) ζ x
  rw [pow_one] at h
  apply Subtype.ext
  refine h.symm.trans ?_
  change _ = Multiset.replicate 1 (ζ x)
  simp [List.ofFn_succ,dlsRootOrbit]

/-- A.e. density limits on the boundary for scalar or vector Sobolev data. -/
theorem dlsVectorTrace_density [NeZero n]
    {ζ a : Source 2 → Source n} {G : Fin 2 → Source 2 → Source n}
    (hζ : DLSVectorGradient Ω 2 ζ G)
    (ha : HasSobolevTrace Ω (fun x => Sym.replicate 1 (ζ x)) (fun x => Sym.replicate 1 (a x))) :
    ∀ᵐ x ∂ν, Tendsto ζ (dlsInteriorDensity Ω x) (𝓝 (a x)) := by
  have hf : MemMetricSobolev 𝔹 2 (fun x => Sym.replicate 1 (ζ x)) := by
    simpa only [Function.comp_def,rollDisk_one,dlsPlane.apply_symm_apply] using
      (dls_lemma_3_12_columns (Q:=1) (by decide) hζ).1
  filter_upwards [(disk_trace_iff hf).mp ha] with x hx
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hx ε hε] with y hy
  rw [← matchingDist_one_replicate]
  exact hy

/-- The power-map construction in Lemma 3.12 commutes with weak traces. -/
theorem dls_lemma_3_12_trace [NeZero n] (hQ : 0 < Q)
    {ζ a : Source 2 → Source n} {G : Fin 2 → Source 2 → Source n}
    (hζ : DLSVectorGradient Ω 2 ζ G)
    (ha : HasSobolevTrace Ω (fun x => Sym.replicate 1 (ζ x)) (fun x => Sym.replicate 1 (a x))) :
    HasSobolevTrace Ω (rollDisk Q (ζ ∘ dlsPlane) ∘ dlsPlane.symm)
      (rollDisk Q (a ∘ dlsPlane) ∘ dlsPlane.symm) := by
  apply (disk_trace_iff (dls_lemma_3_12_columns hQ hζ).1).mpr
  have hlim := dlsVectorTrace_density hζ ha
  filter_upwards [ae_regular_boundary,ae_all_iff.mpr fun i : Fin Q => dlsRootPoint_ae i hlim]
    with x hx hz
  have ht : Tendsto (fun y => fun i : Fin Q => ζ (dlsRootPoint i y))
      (dlsInteriorDensity Ω x) (𝓝 (fun i => a (dlsRootPoint i x))) :=
    tendsto_pi_nhds.mpr fun i => (hz i).comp (dlsRootPoint_density i hx.1 hx.2)
  let e := (PiLp.homeomorph 2 (fun _ : Fin Q => Source n)).symm
  have h := (forgetLabels_lipschitz.continuous.comp e.continuous).continuousAt.tendsto.comp ht
  have he (f : Source 2 → Source n) (y : Source 2) :
      forgetLabels (e (fun i => f (dlsRootPoint i y))) = (rollDisk Q (f ∘ dlsPlane) ∘ dlsPlane.symm) y :=
    Sym.ext (rollDisk_cpow_labels hQ (f ∘ dlsPlane) (dlsPlane.symm y))
  change Tendsto (fun y => forgetLabels (e (fun i => ζ (dlsRootPoint i y)))) _
    (𝓝 (forgetLabels (e (fun i => a (dlsRootPoint i x))))) at h
  simp only [he] at h
  exact h


/-- The unit-speed angular parametrization of the boundary of the planar disk. -/
@[expose] def dlsUnitCircle (θ : ℝ) : Source 2 := dlsPlane (Complex.exp ((θ:ℂ)*Complex.I))

local notation "𝓛" => (2 * Real.pi)
local notation "𝓘" => (Icc 0 (2 * Real.pi))

/-- DLS Lemma 3.12, including both energies and the trace identification.
The Sobolev trace is represented by an absolutely continuous loop on the cut circle. -/
theorem dls_lemma_3_12 [NeZero n] (hQ : 0 < Q)
    {ζ a : Source 2 → Source n} {G : Fin 2 → Source 2 → Source n}
    (hζ : DLSVectorGradient Ω 2 ζ G)
    (ha : HasSobolevTrace Ω (fun x => Sym.replicate 1 (ζ x)) (fun x => Sym.replicate 1 (a x)))
    (hc : AbsolutelyContinuousOnInterval (a ∘ dlsUnitCircle) 0 𝓛)
    (hd : MemLp (deriv (a ∘ dlsUnitCircle)) 2 (volume.restrict 𝓘)) :
    HasDirichletEnergy 𝔹 (rollDisk Q (ζ ∘ dlsPlane) ∘ dlsPlane.symm)
      (∫ x in 𝔹, ∑ j, ‖G j x‖^2) ∧
    HasSobolevTrace Ω (rollDisk Q (ζ ∘ dlsPlane) ∘ dlsPlane.symm)
      (rollDisk Q (a ∘ dlsPlane) ∘ dlsPlane.symm) ∧
    HasCircleEnergy (rollDisk Q (a ∘ dlsPlane) ∘ dlsPlane.symm ∘ dlsUnitCircle)
      ((1 / (Q:ℝ)) * ∫ t in 𝓘, ‖deriv (a ∘ dlsUnitCircle) t‖^2) := by
  refine ⟨dls_lemma_3_12_columns hQ hζ, dls_lemma_3_12_trace hQ hζ ha, ?_⟩
  simp only [Function.comp_def,dlsUnitCircle,dlsPlane.symm_apply_apply]
  exact rollDisk_boundary_energy hQ (a ∘ dlsPlane) hc hd

end LeanGeometry.QValued
