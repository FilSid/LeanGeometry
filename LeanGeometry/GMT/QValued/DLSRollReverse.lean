module

import LeanGeometry.GMT.QValued.DLSJoin
import LeanGeometry.GMT.QValued.DLSEmbeddedTrace
import LeanGeometry.GMT.QValued.DLSBlowup
public import LeanGeometry.GMT.QValued.DLSTraceBall
public import LeanGeometry.GMT.QValued.DLSRollEnergy
public import LeanGeometry.GMT.QValued.DLSRollPower
public import LeanGeometry.GMT.QValued.DLSRollRemovable

/-! # Intrinsic energy of branches on a planar cover -/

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
variable {V : Source 2 → Sym (Source n) Q} {b : Fin 2 → Source 2 → ℝ} {D E : ℝ}

@[expose] def dlsPowerPoint (P : ℕ) (x : X) := dlsPlane ((dlsPlane.symm x)^P)

@[expose] def dlsOrbitPoint (i : Fin P) (x : X) :=
  dlsPlane (dlsRootRotation i (dlsPlane.symm x))

theorem dlsOrbitPoint_norm (i : Fin P) (x : X) : ‖dlsOrbitPoint i x‖ = ‖x‖ := by
  rw [dlsOrbitPoint,dlsPlane.norm_map,(dlsRootRotation i).norm_map,dlsPlane.symm.norm_map]

theorem dlsOrbitPoint_zero [NeZero P] (x : X) : dlsOrbitPoint (0:Fin P) x = x := by
  simp only [dlsOrbitPoint,dlsRootRotation_apply,dlsRootOrbit,Fin.val_zero,pow_zero,
    mul_one,dlsPlane.apply_symm_apply]

theorem dlsPowerPoint_norm (P : ℕ) (x : X) : ‖dlsPowerPoint P x‖ = ‖x‖^P := by
  rw [dlsPowerPoint,dlsPlane.norm_map,norm_pow,dlsPlane.symm.norm_map]

theorem dlsPowerPoint_orbit (i : Fin P) (x : X) :
    dlsPowerPoint P (dlsOrbitPoint i x) = dlsPowerPoint P x := by
  simp only [dlsPowerPoint,dlsOrbitPoint,dlsPlane.symm_apply_apply,
    dlsRootRotation_apply,dlsRootOrbit_pow]

theorem dlsRoll_power_val (h : P*K=Q) (ζ : X → Sym Y K) (x : X) :
    (dlsRoll h ζ (dlsPowerPoint P x)).val =
      ∑ i : Fin P, (ζ (dlsOrbitPoint i x)).val :=
  dlsRoll_val h ζ _

theorem HasDirichletEnergy.power [NeZero n] [NeZero Q] (hf : HasDirichletEnergy 𝔹 f D)
    (hP : 0 < P) (hc : ContinuousOn f 𝔹c) :
    HasDirichletEnergy 𝔹 (f ∘ dlsPowerPoint P) (P * D) := by
  obtain ⟨N,c,ξ,hc',_,hξ,hinv,_,hw⟩ := dls_white_energy_embedding Q n
  obtain ⟨G,hG,hE⟩ := hw 2 𝒟 isBounded_ball f hf.1
  obtain ⟨A,hA,hAE⟩ := hG.to_disk
  have hc'' : ContinuousOn ((ξ ∘ f) ∘ dlsPlane) (closedBall (0:ℂ) 1) := by
    apply (hξ.continuous.comp_continuousOn hc).comp dlsPlane.continuous.continuousOn
    intro z hz
    simpa using hz
  obtain ⟨B,hB,hBE⟩ := hA.power hP hc''
  obtain ⟨H,hH,hHE⟩ := hB.to_vector
  have h' : MemMetricSobolev 𝔹 2 (f ∘ dlsPowerPoint P) :=
    (dls_sobolev_iff_vectorGradient (Ω := 𝒟) (C:=⟨c,hc'.le⟩) isBounded_ball
      (by norm_num) hξ hinv).mpr ⟨H,hH⟩
  obtain ⟨L,hL,hLE⟩ := hw 2 𝒟 isBounded_ball _ h'
  have he : (∫ x in 𝔹, ∑ j, ‖L j x‖^2) = ∫ x in 𝔹, ∑ j, ‖H j x‖^2 := by
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.mpr (hL.ae_eq hH)] with x hx
    exact Finset.sum_congr rfl fun i _ => congrArg (fun v => ‖v‖^2) (hx i)
  rw [hf.unique hE,show (𝒟 : Set X) = 𝔹 from rfl,← hAE,← hBE,← hHE,← he]
  exact hLE

theorem dls_branch_memMetric {u : X → Sym Y K}
    (hf : MemMetricSobolev 𝔹 2 f) (hc : ContinuousOn u 𝔹c)
    (h : ∀ x ∈ 𝔹c, x ≠ 0 → ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
      ∀ y ∈ W ∩ 𝔹, ∀ z ∈ W ∩ 𝔹, dist (u y) (u z) ≤ dist (f y) (f z)) :
    MemMetricSobolev 𝔹 2 u := by
  let : ProperSpace Z := matching_properSpace
  obtain ⟨b,hb⟩ := hf.2.2
  apply IsSobolevBound.memMetric (s:=𝔹) (b:=b) _ one_le_two
  refine ⟨hb.1,fun T => ?_⟩
  refine dls_scalar_bound_of_punctured (V:=f) (u:=fun x => dist (u x) T)
    (fun j => (hb.1 j).1) hb.2 (fun x hx => (hc x hx).dist continuousWithinAt_const) ?_
  intro x hx hn
  obtain ⟨W,hW,hw,h'⟩ := h x hx hn
  refine ⟨W,hW,hw,fun y hy z hz => ?_⟩
  rw [Real.dist_eq]
  exact (abs_dist_sub_le _ _ _).trans (h' _ hy _ hz)


private theorem branch_bound_of_tests {u : X → Source n} {G : Fin 2 → X → Source n} (hG : DLSVectorGradient 𝒟 2 u G)
    (h : ∀ L : Source n → ℝ, LipschitzWith 1 L → DLSScalarBound 𝒟 2 (L ∘ u) b)
    (j : Fin 2) : ∀ᵐ x ∂ν, ‖G j x‖ ≤ b j x := by
  let B := closedBall (0 : Source n) 1
  let : Nonempty B := ⟨⟨0,by simp [B]⟩⟩
  let T := denseSeq B
  have hT : DenseRange T := denseRange_denseSeq _
  have hdir (i : ℕ) : ∀ᵐ x ∂ν, ⟪(T i : Source n),G j x⟫ ≤ b j x := by
    let a : Source n := T i
    have ha : ‖a‖ ≤ 1 := by
      simpa only [B,mem_closedBall,dist_zero_right] using (T i).property
    let L := innerSL ℝ a
    have hl : LipschitzWith 1 L := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [dist_eq_norm,← map_sub,dist_eq_norm,NNReal.coe_one,one_mul]
      exact (norm_inner_le_norm a _).trans (mul_le_of_le_one_left (norm_nonneg _) ha)
    have ht := h L hl
    obtain ⟨g,hg,hd,he⟩ := ht.2 j
    have hder := ((hG.2 j).2.clm_comp L).ae_eq (hd.line (by norm_num) ht.1 hg)
    filter_upwards [he,hder] with x hx hdx
    change L (G j x) = g x at hdx
    change L (G j x) ≤ _
    exact (le_abs_self _).trans (hdx.symm ▸ hx)
  filter_upwards [ae_all_iff.mpr hdir] with x hx
  obtain ⟨a,ha⟩ := dls_norm_witness (G j x)
  rw [← ha]
  exact hT.induction_on (p := fun t => ⟪(t : Source n),G j x⟫ ≤ b j x) a
    (isClosed_le (continuous_subtype_val.inner continuous_const) continuous_const) hx


private theorem branch_test_energy {N : ℕ} {u : X → Source N} {G : Fin 2 → X → Source N}
    (hG : DLSVectorGradient 𝒟 2 u G) (hV : HasDirichletEnergy 𝔹 V D)
    (hc : ContinuousOn u 𝔹c)
    (h : ∀ x ∈ 𝔹c, x ≠ 0 → ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
      ∀ y ∈ W ∩ 𝔹, ∀ z ∈ W ∩ 𝔹, dist (u y) (u z) ≤ dist (V y) (V z)) :
    (∫ x in 𝔹, ∑ j, ‖G j x‖^2) ≤ D := by
  let : ProperSpace Z := matching_properSpace
  obtain ⟨_,c,hc',rfl⟩ := hV
  have htest (L : Source N → ℝ) (hL : LipschitzWith 1 L) : DLSScalarBound 𝒟 2 (L ∘ u) c := by
    refine dls_scalar_bound_of_punctured (V:=V) (fun j => (hc'.1.1 j).1)
      hc'.1.2 (hL.continuous.comp_continuousOn hc) ?_
    intro x hx hn
    obtain ⟨W,hW,hw,h'⟩ := h x hx hn
    refine ⟨W,hW,hw,fun y hy z hz => ?_⟩
    exact (hL.dist_le_mul (u y) (u z)).trans (by
      rw [NNReal.coe_one,one_mul];exact h' y hy z hz)
  have hi (i : Fin 2) : Integrable (fun x => ‖G i x‖^2) ν :=
    (memLp_two_iff_integrable_sq_norm (hG.2 i).1.aestronglyMeasurable).mp (hG.2 i).1
  refine integral_mono_ae (integrable_finsetSum _ (fun i _ => hi i))
    (integrable_finsetSum _ fun i _ => (hc'.1.1 i).1.integrable_sq) ?_
  filter_upwards [ae_all_iff.mpr (branch_bound_of_tests hG htest)] with x hx
  exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hx i) _


/-- Local matching of the P distinct blocks, allowing coincidences inside each block. -/
@[expose] def DLSBranchBound (P : ℕ) (ζ : X → Sym Y K) (f : X → Z) : Prop :=
  ∀ x ∈ 𝔹c, x ≠ 0 → ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
    ∀ y ∈ W ∩ 𝔹, ∀ z ∈ W ∩ 𝔹, (∑ i : Fin P,
      dist (ζ (dlsOrbitPoint i y)) (ζ (dlsOrbitPoint i z)) ^ 2) ≤
        dist (f (dlsPowerPoint P y)) (f (dlsPowerPoint P z)) ^ 2

variable [NeZero P] [NeZero Q] [NeZero n] [NeZero K] {ζ : Source 2 → Sym (Source n) K}

omit [NeZero Q] [NeZero n] [NeZero K] in
private theorem orbit_energy_le {N : ℕ} {ξ : Sym Y K → Source N} (hξ : LipschitzWith 1 ξ)
    {G : Fin 2 → X → Source N} (hG : DLSVectorGradient 𝒟 2 (ξ ∘ ζ) G)
    (hc : ContinuousOn ζ 𝔹c) (hf : HasDirichletEnergy 𝔹 (f ∘ dlsPowerPoint P) (P * D))
    (hb : DLSBranchBound P ζ f) :
    (∫ x in 𝔹, ∑ j, ‖G j x‖^2) ≤ D := by
  obtain ⟨A,hA,hAE⟩ := hG.to_disk
  obtain ⟨B,hB,hBE⟩ := hA.root_orbit P
  let e := (stdOrthonormalBasis ℝ (PiLp 2 (fun _ : Fin P => Source N))).repr
  let L := e.toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨H,hH,hHE⟩ := (hB.clm L).to_vector
  have hnorm (v) : ‖L v‖ = ‖v‖ := e.norm_map v
  simp only [dlsPlaneDensity,ContinuousLinearMap.comp_apply,hnorm] at hHE
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < P from Nat.cast_pos.mpr (NeZero.pos P))
  rw [← hAE,← hBE]
  change (_ : ℝ) ≤ _
  refine hHE.ge.trans ?_
  refine branch_test_energy hH hf ?_ ?_
  · apply L.continuous.comp_continuousOn
    change ContinuousOn (fun x => WithLp.toLp 2 (fun i : Fin P =>
      ξ (ζ (dlsOrbitPoint i x)))) 𝔹c
    apply (PiLp.continuous_toLp 2 (fun _ : Fin P => Source N)).comp_continuousOn
    apply continuousOn_pi.mpr
    intro i
    apply hξ.continuous.comp_continuousOn
    apply hc.comp' (by unfold dlsOrbitPoint;fun_prop)
    intro x hx
    rwa [mem_closedBall,dist_zero_right,dlsOrbitPoint_norm,← dist_zero_right,← mem_closedBall]
  intro x hx hn
  obtain ⟨W,hW,hw,h'⟩ := hb x hx hn
  refine ⟨W,hW,hw,fun y hy z hz => ?_⟩
  let a (x : X) := WithLp.toLp 2 (fun i : Fin P => ξ (ζ (dlsOrbitPoint i x)))
  change dist (e (a y)) (e (a z)) ≤ _
  rw [e.isometry.dist_eq]
  apply le_of_sq_le_sq _ (dist_nonneg)
  refine le_trans ?_ (h' y hy z hz)
  rw [dist_eq_norm,PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [PiLp.sub_apply,← dist_eq_norm]
  refine pow_le_pow_left₀ dist_nonneg ?_ _
  exact (hξ.dist_le_mul _ _).trans (by rw [NNReal.coe_one,one_mul])

theorem DLSBranchBound.energy_le (hb : DLSBranchBound P ζ f)
    (hc : ContinuousOn ζ 𝔹c) (h : ContinuousOn f 𝔹c) (hf : HasDirichletEnergy 𝔹 f D) :
    ∃ E, HasDirichletEnergy 𝔹 ζ E ∧ E ≤ D := by
  have hp := hf.power (NeZero.pos P) h
  have hζ : MemMetricSobolev 𝔹 2 ζ := by
    refine dls_branch_memMetric hp.1 hc ?_
    intro x hx hn
    obtain ⟨W,hW,hw,h'⟩ := hb x hx hn
    refine ⟨W,hW,hw,fun y hy z hz => ?_⟩
    apply le_of_sq_le_sq _ dist_nonneg
    refine le_trans ?_ (h' y hy z hz)
    have h0 := Finset.single_le_sum (s:=Finset.univ)
      (f:=fun i : Fin P => dist (ζ (dlsOrbitPoint i y)) (ζ (dlsOrbitPoint i z)) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ 0)
    rw [dlsOrbitPoint_zero,dlsOrbitPoint_zero] at h0
    exact h0
  obtain ⟨_,_,ξ,_,_,hξ,_,_,hw⟩ := dls_white_energy_embedding K n
  obtain ⟨G,hG,hE⟩ := hw 2 𝒟 isBounded_ball ζ hζ
  exact ⟨_,hE,orbit_energy_le hξ hG hc hp hb⟩

omit [NeZero Q] in
theorem DLSBranchBound.minimizing (hb : DLSBranchBound P ζ f)
    (h : P*K=Q) (hc : ContinuousOn ζ 𝔹c) (hfc : ContinuousOn f 𝔹c)
    (he : EqOn (dlsRoll h ζ) f 𝔹) (hf : IsDirMinimizing 𝒟 f) :
    IsDirMinimizing 𝒟 ζ := by
  let : NeZero Q := ⟨by rw [← h]; exact Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  have hl : IsDLSLipschitzDomain 𝒟 := IsDLSLipschitzDomain.ball 0 1
  obtain ⟨D,hD,hbest⟩ := hf
  obtain ⟨E,hE,hle⟩ := hb.energy_le hc hfc hD
  obtain ⟨a,ha,_⟩ := hl.trace_exists isBounded_ball hE.1
  have hEq : f =ᵐ[ν] dlsRoll h ζ := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact (he hx).symm
  have ht := (dlsRoll_energy_trace h hE ha).2
  refine (hl.minimizing_iff isBounded_ball hE ha).mpr ?_
  intro v b e hv hvb hba
  obtain ⟨⟨d,hd,hde⟩,ht'⟩ := dlsRoll_energy_trace h hv (hvb.congr_boundary hba)
  exact hle.trans (((hl.minimizing_iff isBounded_ball (hD.congr_ae hEq) ht).mp
    ((show IsDirMinimizing 𝒟 f from ⟨D,hD,hbest⟩).congr_ae hEq) _ _ _ hd ht' EventuallyEq.rfl).trans hde)

end LeanGeometry.QValued
