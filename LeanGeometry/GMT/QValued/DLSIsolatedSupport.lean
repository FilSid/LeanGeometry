module

public import LeanGeometry.GMT.QValued.DLSIsolatedSelect
public import LeanGeometry.GMT.QValued.DLSBranchJoin
import LeanGeometry.GMT.QValued.DLSBlowup
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! # Isolated variation of support under splitting and ramified coverings -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TauCeti InnerProductSpace TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {n P Q : ℕ} {Ω : Opens (Source 2)} {f g : Source 2 → Sym (Source n) Q}
local notation "μΩ" => volume.restrict (Ω : Set (Source 2))

variable {x y : Source 2} {r R α : ℝ}
local notation "X" => Source 2
variable {K L : ℕ} {A B' : Sym (Source n) Q}
local notation "Y" => Source n
local notation "Z" => Sym Y Q
local notation "o" => Sym.replicate Q (0:Y)

local notation "𝔹" => ball (0:X) 1
local notation "𝒟" => dlsUnitBall X
local notation "𝔻" => ball (0:ℂ) 1
local notation "𝒰" => dlsUnitBall ℂ
local notation "μ" => volume.restrict 𝔻

local notation "𝔹c" => closedBall (0:X) 1
local notation "ν" => volume.restrict 𝔹
variable {ι : Type} [Fintype ι] {k : ι → ℕ}
local notation "𝔓" => (𝔹c \ {(0:X)})
variable {a A₀ : Source 2 → ∀ i, Sym (Source n) (k i)} {δ : Source 2 → ℝ}

/-- Outside the center in a small disk the support count is locally constant. -/
abbrev DLSFixedSupport (f : X → Z) (x : X) : Prop :=
  ∀ᶠ z in 𝓝[≠] x, ∀ᶠ w in 𝓝 z, dlsSupportCard (f w) = dlsSupportCard (f z)

abbrev DLSLowerSupports (Q n : ℕ) : Prop :=
  ∀ (K : ℕ) [NeZero K], K < Q → ∀ (u : X → Sym (Source n) K),
    IsDirMinimizing 𝒟 u → ContinuousOn u 𝔹 → DLSFixedSupport u 0

private theorem in_puncture :
    ∀ᶠ z in 𝓝[≠] (0:X), z ∈ 𝔓 ∧ ∀ᶠ w in 𝓝 z, w ∈ 𝔓 := by
  have hb : 𝔹 ∈ 𝓝 (0:X) := isOpen_ball.mem_nhds (mem_ball_self one_pos)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hb,self_mem_nhdsWithin] with z hz hz'
  refine ⟨⟨ball_subset_closedBall hz,hz'⟩,?_⟩
  filter_upwards [isOpen_ball.mem_nhds hz,isClosed_singleton.isOpen_compl.mem_nhds hz']
    with w hw hw'
  exact ⟨ball_subset_closedBall hw,hw'⟩

theorem DLSClusterModel.support_binary {l : Bool → ℕ}
    {T : X → ∀ i, Sym Y (l i)} (h : DLSClusterModel f T δ)
    (h₁ : 0 < l true) (h₂ : 0 < l false) (he : l true + l false = Q)
    (hm : IsDirMinimizing 𝒟 f) (ih : DLSLowerSupports Q n) : DLSFixedSupport f 0 := by
  let : NeZero (l true) := ⟨h₁.ne'⟩
  let : NeZero (l false) := ⟨h₂.ne'⟩
  obtain ⟨a,ha⟩ := h.select
  let u (z : X) := a z true
  let v (z : X) := a z false
  have he' (z : X) (hz : z ∈ 𝔓) : (u z).val + (v z).val = (f z).val := by
    simpa only [u,v,Fintype.sum_bool] using (ha.sum z hz).symm
  have hh : f =ᵐ[ν] fun z => dlsJoin he (u z) (v z) := by
    filter_upwards [ae_restrict_mem measurableSet_ball,
      show ∀ᵐ z ∂ν, z ≠ 0 from compl_mem_ae_iff.mpr (measure_singleton (0:X))] with z hz hn
    exact Subtype.ext (he' _ ⟨ball_subset_closedBall hz,hn⟩).symm
  have hl : IsDLSLipschitzDomain 𝒟 := IsDLSLipschitzDomain.ball 0 1
  obtain ⟨D,hD,_⟩ := id hm
  obtain ⟨hu,hv⟩ := (hm.congr_ae hh).of_join hl isBounded_ball (ha.memMetric h hD.1 true)
    (ha.memMetric h hD.1 false)
  have hu' := ih _ (by omega : l true < Q) u hu ((ha.continuous h true).mono ball_subset_closedBall)
  have hv' := ih _ (by omega : l false < Q) v hv ((ha.continuous h false).mono ball_subset_closedBall)
  have hc (z : X) (hz : z ∈ 𝔓) :
      dlsSupportCard (f z) = dlsSupportCard (u z) + dlsSupportCard (v z) :=
    dlsSupportCard_add (he' z hz) (ha.disjoint h hz true false (by decide))
  filter_upwards [hu',hv',in_puncture] with z hz hz' hp
  filter_upwards [hz,hz',hp.2] with w hw hw' hwp
  rw [hc z hp.1,hc w hwp,hw,hw']

theorem dlsPowerPoint_root (i : Fin P) (x : X) :
    dlsPowerPoint P (dlsRootPoint i x) = x := by
  rw [dlsPowerPoint,dlsRootPoint,dlsPlane.symm_apply_apply,dlsRootBranch_pow,
    dlsPlane.apply_symm_apply]

private theorem root_punctured (i : Fin P) :
    Tendsto (dlsRootPoint i) (𝓝[≠] (0:X)) (𝓝[≠] (0:X)) := by
  have hp := Nat.zero_lt_of_lt i.isLt
  have he (x : X) : ‖dlsRootPoint i x‖ ^ P = ‖x‖ := by
    rw [← dlsPowerPoint_norm,dlsPowerPoint_root]
  refine tendsto_nhdsWithin_iff.mpr ⟨Metric.tendsto_nhds.mpr ?_,?_⟩
  · intro ε hε
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:X) (pow_pos hε P))]
      with x hx
    rw [dist_zero_right]
    rw [mem_ball,dist_zero_right,← he x] at hx
    exact lt_of_pow_lt_pow_left₀ _ hε.le hx
  filter_upwards [self_mem_nhdsWithin] with x hx hn
  change dlsRootPoint i x = 0 at hn
  have h := he x
  rw [hn,norm_zero,zero_pow hp.ne'] at h
  exact hx (norm_eq_zero.mp h.symm)

theorem dlsPowerPoint_map_nhds (hP : 0 < P) (hx : x ≠ 0) :
    Filter.map (dlsPowerPoint P) (𝓝 x) = 𝓝 (dlsPowerPoint P x) := by
  have hn : dlsPlane.symm x ≠ 0 := (map_ne_zero_iff _ dlsPlane.symm.injective).mpr hx
  have hd : (P:ℂ) * (dlsPlane.symm x)^(P-1) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hP.ne') (pow_ne_zero _ hn)
  have h₀ := (hasStrictDerivAt_pow P (dlsPlane.symm x)).map_nhds_eq hd
  have h₁ := (dlsPlane.symm.toHomeomorph).map_nhds_eq x
  have h₂ := (dlsPlane.toHomeomorph).map_nhds_eq ((dlsPlane.symm x)^P)
  change Filter.map (dlsPlane ∘ (fun z : ℂ => z^P) ∘ dlsPlane.symm) _ = _
  rw [← Filter.map_map,← Filter.map_map]
  exact (congrArg (Filter.map dlsPlane) ((congrArg (Filter.map (fun z : ℂ => z^P)) h₁).trans
    h₀)).trans h₂


private theorem orbit_continuous (i : Fin P) : Continuous (dlsOrbitPoint i) := by
  unfold dlsOrbitPoint
  fun_prop

theorem dlsOrbitPoint_punctured (i : Fin P) (hx : x ∈ 𝔓) : dlsOrbitPoint i x ∈ 𝔓 := by
  constructor
  · simpa only [mem_closedBall,dist_zero_right,dlsOrbitPoint_norm] using hx.1
  · exact (norm_pos_iff.mp ((dlsOrbitPoint_norm i x).symm ▸
      (norm_pos_iff.mpr (show x ≠ 0 from hx.2)) : 0 < ‖dlsOrbitPoint i x‖))

private theorem orbit_punctured (i : Fin P) :
    Tendsto (dlsOrbitPoint i) (𝓝[≠] (0:X)) (𝓝[≠] (0:X)) := by
  have he : dlsOrbitPoint i 0 = 0 := norm_eq_zero.mp ((dlsOrbitPoint_norm i 0).trans norm_zero)
  have h : Tendsto (dlsOrbitPoint i) (𝓝 (0:X)) (𝓝 (0:X)) := by
    simpa only [he] using ((orbit_continuous i).continuousAt (x:=0)).tendsto
  refine tendsto_nhdsWithin_iff.mpr ⟨h.mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [in_puncture] with x hx
  exact (dlsOrbitPoint_punctured i hx.1).2

private theorem descend_support [NeZero P] {ζ : X → Sym Y K} (hζ : DLSFixedSupport ζ 0)
    (he : ∀ z ∈ 𝔓, dlsSupportCard (f (dlsPowerPoint P z)) =
      ∑ i : Fin P, dlsSupportCard (ζ (dlsOrbitPoint i z))) : DLSFixedSupport f 0 := by
  have h : ∀ᶠ z in 𝓝[≠] (0:X), ∀ᶠ w in 𝓝 (dlsPowerPoint P z),
      dlsSupportCard (f w) = dlsSupportCard (f (dlsPowerPoint P z)) := by
    have ht : ∀ᶠ z in 𝓝[≠] (0:X), ∀ i : Fin P, ∀ᶠ w in 𝓝 z,
        dlsSupportCard (ζ (dlsOrbitPoint i w)) = dlsSupportCard (ζ (dlsOrbitPoint i z)) := by
      apply Filter.eventually_all.mpr
      intro i
      filter_upwards [(orbit_punctured i).eventually hζ] with z hz
      exact (orbit_continuous i).continuousAt.eventually hz
    filter_upwards [ht,in_puncture] with z hz hz'
    rw [← dlsPowerPoint_map_nhds (NeZero.pos P) (show z ≠ 0 from hz'.1.2),eventually_map]
    filter_upwards [Filter.eventually_all.mpr hz,hz'.2] with w hw hw'
    rw [he w hw',he z hz'.1]
    exact Finset.sum_congr rfl fun i _ => hw i
  filter_upwards [(root_punctured (0:Fin P)).eventually h] with z hz
  rwa [dlsPowerPoint_root] at hz

theorem DLSClusterModel.support_cover [NeZero n] [NeZero K] [NeZero P]
    (hP : 1 < P) (he : P*K=Q) (hm : IsDirMinimizing 𝒟 f) (hc : ContinuousOn f 𝔹c)
    {T : X → Fin P → Sym Y K} (h : DLSClusterModel (f ∘ dlsPowerPoint P) T δ)
    (ht : ∀ z ∈ 𝔓, ∀ i, T z i = T (dlsOrbitPoint i z) 0)
    (hr : ∀ z ∈ 𝔓, ∀ i : Fin P, δ z = δ (dlsOrbitPoint i z))
    (ih : DLSLowerSupports Q n) : DLSFixedSupport f 0 := by
  obtain ⟨a,ha⟩ := h.select
  let ζ (z : X) := a z 0
  have hζ := ha.continuous h 0
  have heq (z : X) (hz : z ∈ 𝔓) (i : Fin P) : a z i = ζ (dlsOrbitPoint i z) :=
    ha.block_unique h hz (dlsOrbitPoint_punctured i hz)
      (congrArg f (dlsPowerPoint_orbit i z).symm) (ht z hz i) (hr z hz i)
  have hB : DLSBranchBound P ζ f := by
    intro z hz hn
    obtain ⟨W,hW,hw,hd⟩ := ha.local_cost h (x:=z) ⟨hz,hn⟩
    refine ⟨W \ {0},hW.sdiff isClosed_singleton,⟨hw,hn⟩,fun y hy w hw' => ?_⟩
    simp_rw [← heq y ⟨ball_subset_closedBall hy.2,hy.1.2⟩,
      ← heq w ⟨ball_subset_closedBall hw'.2,hw'.1.2⟩]
    exact hd _ ⟨hy.1.1,ball_subset_closedBall hy.2⟩ _ ⟨hw'.1.1,ball_subset_closedBall hw'.2⟩
  have hr' : EqOn (dlsRoll he ζ) f 𝔹 := by
    intro z hz
    let w := dlsRootPoint (0 : Fin P) z
    have hw : dlsPowerPoint P w = z := dlsPowerPoint_root _ _
    rw [← hw]
    apply Subtype.ext
    rw [dlsRoll_power_val]
    by_cases hn : w = 0
    · rw [hn,show f (dlsPowerPoint P 0) = o from h.zero]
      have hz' (i : Fin P) : dlsOrbitPoint i 0 = 0 :=
        norm_eq_zero.mp ((dlsOrbitPoint_norm i 0).trans norm_zero)
      simp only [hz',ζ,ha.zero,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
      change P • Multiset.replicate K (0:Y) = Multiset.replicate Q 0
      rw [← Multiset.nsmul_singleton,← Multiset.nsmul_singleton,smul_smul,he]
    have hw' : w ∈ 𝔓 := ⟨ball_subset_closedBall (dlsRootPoint_mem _ hz),hn⟩
    simp_rw [← heq w hw']
    exact (ha.sum w hw').symm
  have hK : K < Q := by
    rw [← he]
    exact lt_mul_of_one_lt_left (NeZero.pos K) hP
  have hs := ih K hK ζ (hB.minimizing he hζ hc hr' hm) (hζ.mono ball_subset_closedBall)
  refine descend_support (P:=P) hs ?_
  intro z hz
  simp_rw [← heq z hz]
  exact dlsSupportCard_sum (ha.sum _ hz) (ha.disjoint h hz)

end LeanGeometry.QValued
