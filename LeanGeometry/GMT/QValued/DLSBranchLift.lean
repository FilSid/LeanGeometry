module

public import LeanGeometry.GMT.QValued.DLSBranchHarmonic
public import LeanGeometry.GMT.QValued.DLSHarmonicSheet
import LeanGeometry.GMT.QValued.DLSBarycenterFactors
import LeanGeometry.GMT.QValued.DLSTheorem08
import LeanGeometry.GMT.QValued.DLSEmbeddedTrace
import LeanGeometry.GMT.QValued.DLSJoin
import LeanGeometry.GMT.QValued.DLSTraceBall
import LeanGeometry.GMT.QValued.DLSFrequencyData

/-! # Minimality of a lifted branch

Roll up arbitrary single-valued competitors on the disk. Lemma 3.12
preserves their energies and transports the trace, so the lifted
single-valued function minimizes the Dirichlet integral.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric Filter TopologicalSpace InnerProductSpace
open scoped Topology
attribute [local instance] matchingMetric

local notation "𝔻" => (ball (0:ℂ) 1)
local notation "𝔹" => (ball (0:Source 2) 1)
local notation "𝒟" => (dlsUnitBall (Source 2))
variable {Q n : ℕ} [NeZero n] {u : ℂ → Source n} {D : ℂ → ℂ →L[ℝ] Source n}

private theorem singleton_columns {v : Source 2 → Source n} {G : Fin 2 → Source 2 → Source n}
    (hv : DLSVectorGradient 𝒟 2 v G) :
    HasDirichletEnergy 𝔹 (fun x => Sym.replicate 1 (v x))
      (∫ x in 𝔹, ∑ j, ‖G j x‖^2) := by
  have hh := dls_lemma_3_12_columns (Q:=1) one_pos hv
  simpa only [Function.comp_def,rollDisk_one,dlsPlane.apply_symm_apply] using hh

omit [NeZero n] in
private theorem singleton_reindex (w : Source 2 → Sym (Source n) 1) :
    (fun x => Sym.replicate 1 ((dlsOne ∘ w) x)) = w :=
  funext fun x => dls_singleton_eq (w x)

/-- A lifted Sobolev branch is itself a single-valued minimizer. -/
theorem dls_rolled_branch_minimizing (hQ : 0 < Q) (hu : DLSBallGradient u D)
    (hm : IsDirMinimizing 𝒟 (rollDisk Q u ∘ dlsPlane.symm)) :
    IsDirMinimizing 𝒟 (fun x => Sym.replicate 1 (u (dlsPlane.symm x))) := by
  let F := u ∘ dlsPlane.symm
  have hF : F ∘ dlsPlane = u := by funext z; simp [F]
  obtain ⟨G,hG,_⟩ := hu.to_vector
  have he := singleton_columns hG
  have h𝒟 : IsDLSLipschitzDomain 𝒟 := IsDLSLipschitzDomain.ball (n:=1) 0 1
  obtain ⟨a,ha,_⟩ := h𝒟.trace_exists isBounded_ball he.1
  let A := dlsOne ∘ a
  have ha' : HasSobolevTrace 𝒟 (fun x => Sym.replicate 1 (F x))
      (fun x => Sym.replicate 1 (A x)) := by rw [singleton_reindex a]; exact ha
  refine ⟨_,he,?_⟩
  intro w e hw ht
  obtain ⟨b,hb,_⟩ := h𝒟.trace_exists isBounded_ball hw.1
  have hb' := hb.congr_boundary ((h𝒟.sameTrace_iff isBounded_ball hw.1 he.1 hb ha).mp ht)
  obtain ⟨hw₁,c,hc,hw₂⟩ := hw
  obtain ⟨H,hH⟩ := hc.1.vectorGradient (Ω:=𝒟) isBounded_ball one_le_two
    (dlsOne_isometry (E:=Source n)).lipschitzWith
  have he' := singleton_columns hH
  rw [singleton_reindex] at he'
  have hT : HasSobolevTrace 𝒟 (fun x => Sym.replicate 1 ((dlsOne ∘ w) x))
      (fun x => Sym.replicate 1 (A x)) := by
    rw [singleton_reindex w,singleton_reindex a]
    exact hb'
  have h₁ := dls_lemma_3_12_columns hQ hG
  have h₂ := dls_lemma_3_12_columns hQ hH
  have h₃ := dls_lemma_3_12_trace hQ hG ha'
  have h₄ := dls_lemma_3_12_trace hQ hH hT
  rw [← hF] at hm
  have h := (h𝒟.minimizing_iff isBounded_ball h₁ h₃).mp hm
  refine (h _ _ _ h₂ h₄ EventuallyEq.rfl).trans_eq ?_
  exact he'.unique ⟨hw₁,c,hc,hw₂⟩

/-- Every continuous Sobolev branch of a rolled-up minimizer is harmonic. -/
theorem dls_rolled_branch_harmonic (hQ : 0 < Q) (hu : DLSBallGradient u D)
    (hc : ContinuousOn u 𝔻) (hm : IsDirMinimizing 𝒟 (rollDisk Q u ∘ dlsPlane.symm)) :
    HarmonicOnNhd u 𝔻 := by
  have h := dls_rolled_branch_minimizing hQ hu hm
  have h𝒟 : IsDLSLipschitzDomain 𝒟 := IsDLSLipschitzDomain.ball (n:=1) 0 1
  obtain ⟨w,hw⟩ := dls_one_lift_exists h𝒟 isBounded_ball h.sobolev
  obtain ⟨v,hv,he⟩ := (hw.harmonic_iff h𝒟 isBounded_ball).mp h
  have hc' : ContinuousOn (u ∘ dlsPlane.symm) 𝔹 :=
    hc.comp dlsPlane.symm.continuous.continuousOn fun x hx => by
      simpa only [mem_ball,dist_zero_right,dlsPlane.symm.norm_map] using hx
  have he' : u ∘ dlsPlane.symm =ᵐ[volume.restrict 𝔹] v := by
    simpa only [Function.comp_def,dlsOne,dls_singleton_value] using! he
  have heq := Measure.eqOn_open_of_ae_eq he' isOpen_ball hc' hv.contDiffOn.continuousOn
  have hu' : HarmonicOnNhd (u ∘ dlsPlane.symm) 𝔹 := by
    intro x hx
    exact (harmonicAt_congr_nhds (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx))).mpr
      (hv x hx)
  simpa only [Function.comp_def,dlsPlane.symm_apply_apply] using dls_harmonic_plane hu'

end LeanGeometry.QValued
