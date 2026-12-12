module

public import LeanGeometry.GMT.QValued.DLSSingularJoin
import LeanGeometry.GMT.QValued.DLSEnergyDecayLocal
import LeanGeometry.GMT.QValued.DLSTraceBall

/-! # DLS Theorem 0.11. Continuous separated splitting off Σ_{Q,f} -/

public section
noncomputable section
namespace LeanGeometry.QValued
open InnerProductSpace TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω : Opens (Source m)} {f g : Source m → Sym (Source n) Q}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))

variable {x y : Source m} {r R α : ℝ}
local notation "X" => Source m
variable {K L : ℕ} {A B' : Sym (Source n) Q}
local notation "Y" => Source n
local notation "Z" => Sym Y Q
local notation "o" => Sym.replicate Q (0:Y)


private theorem finite_separation (hx : x ∈ (Ω : Set X)) (hn : x ∉ dlsFullMultiplicity Ω f) :
    dlsSeparation (f x) < ⊤ := by
  by_contra hf
  apply hn
  by_cases h : ∃ a, a ∈ f x
  · obtain ⟨a,ha⟩ := h
    exact ⟨hx,a,Sym.eq_replicate.mpr fun b hb =>
      by_contra fun hne => hf ((dlsSeparation_lt_top_iff _).mpr ⟨b,hb,a,ha,hne⟩)⟩
  exact ⟨hx,0,Sym.eq_replicate.mpr fun b hb => (h ⟨b,hb⟩).elim⟩

private theorem exists_split_radius (hc : ContinuousOn f Ω) (hx : x ∈ (Ω : Set X))
    (hn : dlsSeparation (f x) < ⊤) :
    ∃ r : ℝ, 0 < r ∧ ball x r ⊆ (Ω : Set X) ∧
      ∀ y ∈ ball x r, matchingDist (f y) (f x) ≤
        dlsDecompositionConstant Q * Metric.diam {z | z ∈ f x} := by
  classical
  obtain ⟨a,ha,b,hb,hab⟩ := (dlsSeparation_lt_top_iff _).mp hn
  have hbd : IsBounded {z | z ∈ f x} :=
    (f x).val.toFinset.finite_toSet.isBounded.subset fun _ hz => Multiset.mem_toFinset.mpr hz
  have hd : 0 < Metric.diam {z | z ∈ f x} :=
    (dist_pos.mpr hab).trans_le (Metric.dist_le_diam_of_mem hbd ha hb)
  have hu := Ω.isOpen.mem_nhds hx
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (inter_mem hu
    ((hc.continuousAt hu).preimage_mem_nhds
      (ball_mem_nhds _ (mul_pos (dlsDecompositionConstant_pos Q) hd))))
  exact ⟨r,hr,fun _ hy => (h hy).1,fun _ hy => (mem_ball.mp (h hy).2).le⟩

private theorem local_minimizing_factor [NeZero m]
    (hf : IsDirMinimizing ⟨ball x r,isOpen_ball⟩ f) (hk : K + L = Q)
    {u : X → Sym Y K} {v : X → Sym Y L}
    (he : ∀ y ∈ ball x r, (u y).val + (v y).val = (f y).val) {D A B : ℝ}
    (hD : HasDirichletEnergy (ball x r) f D) (hu : HasDirichletEnergy (ball x r) u A)
    (hv : HasDirichletEnergy (ball x r) v B) (hle : A + B ≤ D) :
    IsDirMinimizing ⟨ball x r,isOpen_ball⟩ u := by
  have he' : f =ᵐ[volume.restrict (ball x r)] fun y => dlsJoin hk (u y) (v y) :=
    (ae_restrict_mem measurableSet_ball).mono fun y hy => Subtype.ext (he y hy).symm
  cases m with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    exact (hf.congr_ae he').factor_of_join (IsDLSLipschitzDomain.ball _ _) isBounded_ball
      hk (fun _ => rfl) (hD.congr_ae he') hu hv hle

/-- Local decomposition with separated continuous minimizing factors
near each point not of full multiplicity. -/
theorem IsDirMinimizing.local_split [NeZero m] (hmin : IsDirMinimizing Ω f)
    (hc : ContinuousOn f Ω) (hx : x ∈ (Ω : Set X)) (hn : x ∉ dlsFullMultiplicity Ω f) :
    ∃ r : ℝ, 0 < r ∧ ball x r ⊆ (Ω : Set X) ∧
      ∃ K L : ℕ, 0 < K ∧ 0 < L ∧ K + L = Q ∧
      ∃ (u : X → Sym Y K) (v : X → Sym Y L),
        ContinuousOn u (ball x r) ∧ ContinuousOn v (ball x r) ∧
        IsDirMinimizing ⟨ball x r,isOpen_ball⟩ u ∧ IsDirMinimizing ⟨ball x r,isOpen_ball⟩ v ∧
        (∀ y ∈ ball x r, (u y).val + (v y).val = (f y).val) ∧
        ∀ y ∈ ball x r, ∀ a ∈ u y, ∀ b ∈ v y, a ≠ b := by
  have ht := finite_separation hx hn
  obtain ⟨r,hr,hs,hball⟩ := exists_split_radius hc hx ht
  obtain ⟨K,L,hK,hL,hk,G,H,δ,hδ,hd,he,hsh⟩ := dls_decomposition_maps (f x) ht
  obtain ⟨hG,hH⟩ := dls_short_factors hsh
  let U : Opens X := ⟨ball x r,isOpen_ball⟩
  have hh := hmin.mono_bounded (U:=U) isBounded_ball hs
  obtain ⟨_,hD,_⟩ := id hh
  obtain ⟨_,_,hu,hv,hle⟩ := hD.short_pair (Ω:=U) isBounded_ball hsh
  have he' (y) (hy : y ∈ ball x r) :
      ((G ∘ f) y).val + ((H ∘ f) y).val = (f y).val := he _ (hball y hy)
  refine ⟨r,hr,hs,K,L,hK,hL,hk,G ∘ f,H ∘ f,hG.continuous.comp_continuousOn (hc.mono hs),
    hH.continuous.comp_continuousOn (hc.mono hs),
    local_minimizing_factor hh hk he' hD hu hv hle,
    local_minimizing_factor hh ((add_comm L K).trans hk)
      (fun y hy => (add_comm _ _).trans (he' y hy)) hD hv hu ((add_comm _ _).trans_le hle),
    he',fun _ _ a ha b hb => ?_⟩
  exact dist_pos.mp (hδ.trans (hd _ _ a ha b hb))

end LeanGeometry.QValued
