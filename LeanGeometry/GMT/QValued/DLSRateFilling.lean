module

public import LeanGeometry.GMT.QValued.DLSRatePower
import LeanGeometry.GMT.QValued.DLSTraceOperator
import LeanGeometry.GMT.QValued.DLSTraceBall
import LeanGeometry.GMT.QValued.HirschRetraction

/-! # A comparison map for (5.15) without an infinite harmonic series

For a real interval [a,b] containing no integer in its interior, use
the degree a cone on the low band, the degree b cone on the upper band.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Metric Filter Set
open TauCeti
open scoped Topology NNReal RealInnerProductSpace

local notation "𝓛" => (2 * Real.pi)
local notation "𝓘" => (Icc 0 (2 * Real.pi))
local notation "μ" => volume.restrict 𝓘

private theorem period_pos : 0 < 𝓛 := by positivity
local notation "𝔻" => (ball (0:ℂ) 1)
local notation "𝓡" => (Set.prod (Ioo (0:ℝ) 1) (Ioo 0 𝓛))
local notation "𝔹" => (ball (0:Source 2) 1)
local notation "𝒟" => (dlsUnitBall (Source 2))

variable {n Q : ℕ} {a b : ℝ} {f u v : ℝ → Source n}
attribute [local instance] matchingMetric

private theorem algebra (ha : 0 < a) (hab : a ≤ b) {X U Y V : ℝ}
    (hl : U ≤ a^2*X) (hh : b^2*Y ≤ V) :
    (a+b) * ((a^2*X+U)/(2*a) + (b^2*Y+V)/(2*b)) ≤ (U+V)+a*b*(X+Y) := by
  have hb := ha.trans_le hab
  have he : (U+V)+a*b*(X+Y) - (a+b) * ((a^2*X+U)/(2*a) + (b^2*Y+V)/(2*b)) =
      (b-a) * ((a^2*X-U)/(2*a) + (V-b^2*Y)/(2*b)) := by
    field_simp
    ring
  rw [← sub_nonneg,he]
  exact mul_nonneg (sub_nonneg.mpr hab) (add_nonneg
    (div_nonneg (sub_nonneg.mpr hl) (by positivity))
    (div_nonneg (sub_nonneg.mpr hh) (by positivity)))

private theorem branch_loop (ha : 0 < a) (hu : AbsolutelyContinuousOnInterval u 0 𝓛)
    (hp : u 𝓛 = u 0) :
    ContinuousOn (dlsBranch a u ∘ dlsPlane.symm) (closure 𝔹) ∧
    ∀ t ∈ 𝓘, dlsBranch a u (dlsPhase t) = u t := by
  have hc := hu.continuousOn
  rw [uIcc_of_le period_pos.le] at hc
  constructor
  · refine (dlsBranch_continuous ha hp hc).comp dlsPlane.symm.continuous.continuousOn ?_
    rw [closure_ball _ one_ne_zero]
    exact fun x hx => by
      simpa only [mem_closedBall,dist_zero_right,dlsPlane.symm.norm_map] using hx
  · intro t ht
    simpa using dlsBranch_polar ha hp zero_le_one ht

/-- A single-valued W¹,² filling achieving the weighted boundary estimate
corresponding to the gap between consecutive angular frequencies. -/
theorem dls_rate_filling (ha : 0 < a) (hab : a ≤ b) (hgap : b ≤ ⌊a⌋ + (1:ℝ))
    (hf : AbsolutelyContinuousOnInterval f 0 𝓛) (hp : f 𝓛 = f 0)
    (hd : MemLp (deriv f) 2 μ) :
    ∃ (ζ : Source 2 → Source n) (G : Fin 2 → Source 2 → Source n),
      DLSVectorGradient 𝒟 2 ζ G ∧
      HasSobolevTrace 𝒟 (fun x => Sym.replicate 1 (ζ x)) (fun x => Sym.replicate 1 (ζ x)) ∧
      (∀ t ∈ 𝓘, ζ (dlsUnitCircle t) = f t) ∧
      (a+b) * (∫ x in 𝔹, ∑ j, ‖G j x‖^2) ≤ dlsLoopSq (deriv f) + a*b*dlsLoopSq f := by
  have hb := ha.trans_le hab
  obtain ⟨u,v,rfl,hu,hpu,hdu,hv,hpv,hdv,he,he',hl,hh⟩ :=
    dls_vector_gap hb hgap hf hp hd
  have h := (dlsBranch_gradient ha hu hpu hdu).add (dlsBranch_gradient hb hv hpv hdv)
  obtain ⟨G,hG,hcost⟩ := h.to_vector
  obtain ⟨hcu,heu⟩ := branch_loop ha hu hpu
  obtain ⟨hcv,hev⟩ := branch_loop hb hv hpv
  let ζ := (dlsBranch a u + dlsBranch b v) ∘ dlsPlane.symm
  refine ⟨ζ,G,hG,?_,?_,?_⟩
  · have hi : Isometry (fun v : Source n => Sym.replicate 1 v) :=
      Isometry.of_dist_eq fun a b => matchingDist_one_replicate a b
    have hc : ContinuousOn ζ (closure 𝔹) := hcu.add hcv
    exact ((IsDLSLipschitzDomain.ball (n:=1) 0 1).trace_iff_continuousOn
      isBounded_ball (hi.continuous.comp_continuousOn hc) EventuallyEq.rfl).mpr EventuallyEq.rfl
  · intro t ht
    change (dlsBranch a u + dlsBranch b v) (dlsPlane.symm (dlsPlane (dlsPhase t))) = _
    rw [dlsPlane.symm_apply_apply,Pi.add_apply,heu t ht,hev t ht]
    rfl
  · rw [hcost,dls_pair_power_energy ha hb hu hpu hdu hv hpv hdv he he',he,he']
    exact algebra ha hab hl hh

end LeanGeometry.QValued
