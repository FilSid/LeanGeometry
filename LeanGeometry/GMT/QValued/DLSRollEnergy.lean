module

public import LeanGeometry.GMT.QValued.DLSRollTransfer
import LeanGeometry.GMT.QValued.DLSWhiteEnergy
import LeanGeometry.GMT.QValued.DLSIntervalRigidity
import LeanGeometry.GMT.QValued.DLSTraceBall
import LeanGeometry.GMT.QValued.HirschRetraction

/-! # Energy and traces under the multi-valued power construction -/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric TopologicalSpace Bornology
open scoped ENNReal NNReal Topology
attribute [local instance] matchingMetric

variable {m n P K Q N : ℕ}
local notation "X" => Source 2
local notation "Y" => Source n
local notation "Z" => Sym Y K
local notation "𝔹" => ball (0:X) 1
local notation "𝒟" => dlsUnitBall X
variable {ξ : Sym (Source n) K → Source N} {C : ℝ≥0}

private theorem trace_density_iff {u v : X → Z} (hf : MemMetricSobolev 𝔹 2 u) :
    HasSobolevTrace 𝒟 u v ↔
      ∀ᵐ x ∂dlsBoundaryMeasure 𝒟, Tendsto u (dlsInteriorDensity 𝒟 x) (𝓝 (v x)) := by
  rw [← hasSobolevTraceAt_two]
  exact hasSobolevTraceAt_iff_density (n:=1) (IsDLSLipschitzDomain.ball _ _)
    isBounded_ball hf

variable {ζ a : Source 2 → Sym (Source n) K} {E : ℝ}

private theorem encoded_trace [NeZero N] [NeZero P] (hξ : LipschitzWith 1 ξ)
    {G : Fin 2 → X → Source N} (hG : DLSVectorGradient 𝒟 2 (ξ ∘ ζ) G)
    (hf : MemMetricSobolev 𝔹 2 ζ) (ht : HasSobolevTrace 𝒟 ζ a) :
    HasSobolevTrace 𝒟 (dlsEncodedRoll P ξ ζ) (dlsEncodedRoll P ξ a) := by
  apply dls_lemma_3_12_trace (NeZero.pos P) (a:=ξ ∘ a) hG
  have hm : MemMetricSobolev 𝔹 2 (fun x => Sym.replicate 1 ((ξ ∘ ζ) x)) := by
    simpa only [Function.comp_def,rollDisk_one,dlsPlane.apply_symm_apply] using
      (dls_lemma_3_12_columns (Q:=1) (by decide) hG).1
  apply (trace_density_iff hm).mpr
  filter_upwards [(trace_density_iff hf).mp ht] with x hx
  have he : Continuous (Sym.replicate 1 : Source N → Sym (Source N) 1) :=
    (LipschitzWith.mk_one (fun y z => (matchingDist_one_replicate y z).le)).continuous
  exact he.continuousAt.tendsto.comp (hξ.continuous.continuousAt.tendsto.comp hx)

private theorem target_pos [NeZero n] [NeZero K] (hi : Function.Injective ξ) : NeZero N := by
  constructor
  intro he
  subst N
  obtain ⟨u,v,hu⟩ := exists_pair_ne (Source n)
  have hs : Sym.replicate K u = Sym.replicate K v := hi (Subsingleton.elim _ _)
  apply hu
  simpa only [sheetBarycenter_replicate] using congrArg sheetBarycenter hs

/-- A K-valued competitor can be pushed forward by z ↦ z^P. Flattening
the resulting P blocks preserves the trace and costs no additional energy. -/
theorem dlsRoll_energy_trace (h : P*K=Q) [NeZero P] [NeZero K] [NeZero n]
    (hζ : HasDirichletEnergy 𝔹 ζ E) (ht : HasSobolevTrace 𝒟 ζ a) :
    (∃ e, HasDirichletEnergy 𝔹 (dlsRoll h ζ) e ∧ e ≤ E) ∧
      HasSobolevTrace 𝒟 (dlsRoll h ζ) (dlsRoll h a) := by
  obtain ⟨N,c,ξ,hc,hi,hξ,hinv,hloc,hw⟩ := dls_white_energy_embedding K n
  let : NeZero N := target_pos hi
  let C : ℝ≥0 := ⟨c,hc.le⟩
  obtain ⟨G,hG,hE⟩ := hw 2 𝒟 isBounded_ball ζ hζ.1
  have he : HasDirichletEnergy 𝔹 (dlsEncodedRoll P ξ ζ) E := by
    rw [hζ.unique hE]
    exact dls_lemma_3_12_columns (NeZero.pos P) hG
  obtain ⟨e,he',hle⟩ := dlsRoll_le_encoded (C:=C) h hinv hloc he
  refine ⟨⟨e,he',hle⟩,(trace_density_iff he'.1).mpr ?_⟩
  have ha := (trace_density_iff he.1).mp (encoded_trace hξ hG hζ.1 ht)
  filter_upwards [ha] with x hx
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hx (ε/c) (div_pos hε hc)] with y hy
  exact (dlsRoll_dist_le (C:=C) (ζ:=ζ) (a:=a) h hinv y x).trans_lt
    ((lt_div_iff₀' hc).mp hy)

end LeanGeometry.QValued
