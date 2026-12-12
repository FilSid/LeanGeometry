module

public import LeanGeometry.GMT.QValued.DLSWeakProbe
public import LeanGeometry.GMT.QValued.DLSL2Energy
public import Mathlib.Topology.Order.LiminfLimsup

/-! # Lower semicontinuity of the intrinsic Dirichlet energy

De Lellis–Spadaro, §2.3.2, (2.21), with the authors' correction.
Choose a sequence approaching the liminf and extract the common coordinate
majorants on that sequence. Only then fix a probe and take a further weak
limit of its derivatives. This preserves the order of quantifiers in
Definition 0.5 without any intersection of uncountably many full sets.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Topology

variable {m Q : ℕ} {E : Type*} [NormedAddCommGroup E] {Ω : Set (Source m)}
attribute [local instance] matchingMetric
local instance lscBorel (Q : ℕ) (E : Type*) [NormedAddCommGroup E] :
    MeasurableSpace (Sym E Q) := borel _

private theorem simultaneous_weak_bounds {B : ℕ → Fin m → Lp ℝ 2 (volume.restrict Ω)}
    {C : ℝ} (h : ∀ n j, ‖B n j‖ ≤ C) :
    ∃ (σ : ℕ → ℕ) (b : Fin m → Lp ℝ 2 (volume.restrict Ω)), StrictMono σ ∧
      ∀ j, Tendsto (fun n => toWeakSpace ℝ _ (B (σ n) j)) atTop (𝓝 (toWeakSpace ℝ _ (b j))) := by
  have aux (s : Finset (Fin m)) : ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ j ∈ s,
      ∃ b : Lp ℝ 2 (volume.restrict Ω),
        Tendsto (fun n => toWeakSpace ℝ _ (B (σ n) j)) atTop (𝓝 (toWeakSpace ℝ _ b)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨id,strictMono_id,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨σ,hσ,hs⟩ := ih
      obtain ⟨τ,b,hτ,hb⟩ := dls_l2_weak_subseq
        (F := fun n => B (σ n) i) ⟨C,fun n => h (σ n) i⟩
      refine ⟨σ ∘ τ,hσ.comp hτ,fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨b,hb⟩
      · obtain ⟨c,hc⟩ := hs j hj
        exact ⟨c,hc.comp hτ.tendsto_atTop⟩
  obtain ⟨σ,hσ,hs⟩ := aux Finset.univ
  choose b hb using fun j => hs j (Finset.mem_univ j)
  exact ⟨σ,b,hσ,hb⟩

/-- Strong convergence in matching distance implies strong convergence of every probe. -/
theorem dls_probe_tendsto {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → X → Sym E Q} {F : X → Sym E Q} {T : Sym E Q}
    (hf : ∀ n, MemLp (fun x => matchingDist (f n x) T) 2 μ)
    (hF : MemLp (fun x => matchingDist (F x) T) 2 μ)
    (hlim : Tendsto (fun n => eLpNorm (fun x => matchingDist (f n x) (F x)) 2 μ)
      atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => matchingDist (f n x) T - matchingDist (F x) T)
      2 μ) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le) fun n => eLpNorm_mono ((hf n).sub hF).aestronglyMeasurable fun x => ?_
  rw [Real.norm_eq_abs,Real.norm_eq_abs]
  exact (abs_dist_sub_le (f n x) (F x) T).trans (le_abs_self _)

/-- Choose increasing indices realizing the liminf of bounded Dirichlet energies. -/
theorem dls_energy_liminf_seq {f : ℕ → Source m → Sym E Q} {d : ℕ → ℝ} {M : ℝ}
    (hf : ∀ n, HasDirichletEnergy Ω (f n) (d n)) (hd : ∀ n, d n ≤ M) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (d ∘ σ) atTop (𝓝 (liminf d atTop)) := by
  have hup : IsBoundedUnder (· ≤ ·) atTop d := ⟨M,eventually_map.mpr (Eventually.of_forall hd)⟩
  have hlo : IsBoundedUnder (· ≥ ·) atTop d :=
    ⟨0,eventually_map.mpr (Eventually.of_forall fun n => (hf n).nonneg)⟩
  obtain ⟨ψ,hψd,hψ⟩ := exists_seq_tendsto_liminf hup.isCoboundedUnder_ge hlo
  obtain ⟨σ,hσ,hm⟩ := strictMono_subseq_of_tendsto_atTop hψ
  exact ⟨ψ ∘ σ,hm,hψd.comp hσ.tendsto_atTop⟩

/-- Strong L² closure and lower semicontinuity, with no prescribed boundary data.
The strong limit is only assumed to be a measurable L² map. -/
theorem dls_energy_lsc (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    {f : ℕ → Source m → Sym E Q} {F : Source m → Sym E Q} {d : ℕ → ℝ} {M : ℝ}
    (hf : ∀ n, HasDirichletEnergy Ω (f n) (d n)) (hd : ∀ n, d n ≤ M)
    (hm : AEMeasurable F (volume.restrict Ω))
    (hl : ∀ T, MemLp (fun x => matchingDist (F x) T) 2 (volume.restrict Ω))
    (hlim : Tendsto (fun n => eLpNorm (fun x => matchingDist (f n x) (F x)) 2
      (volume.restrict Ω)) atTop (𝓝 0)) :
    ∃ D, HasDirichletEnergy Ω F D ∧ D ≤ liminf d atTop := by
  obtain ⟨ψ,hmono,hψd⟩ := dls_energy_liminf_seq hf hd
  have hψ := hmono.tendsto_atTop
  choose B hB he using fun n => (hf (ψ n)).lp_bounds
  have hnorm (n j) : ‖B n j‖ ≤ Real.sqrt M := by
    apply Real.le_sqrt_of_sq_le
    refine le_trans (Finset.single_le_sum (f := fun i => ‖B n i‖^2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ j)) ?_
    exact (he n).symm.trans_le (hd (ψ n))
  obtain ⟨σ,b,hσ,hw⟩ := simultaneous_weak_bounds hnorm
  have hprobe (T : Sym E Q) (j : Fin m) : ∃ g : Source m → ℝ,
      MemLp g 2 (volume.restrict Ω) ∧ IsWeakPartial Ω (fun x => matchingDist (F x) T) g j ∧
      ∀ᵐ x ∂volume.restrict Ω, |g x| ≤ b j x := by
    have hu (k : ℕ) := ((hB (σ k)).2 T).1
    exact dls_weak_probe_closed (j := j) hΩ hbd hu (hl T)
      (dls_probe_tendsto hu (hl T) (hlim.comp (hψ.comp hσ.tendsto_atTop)))
      (hw j) ⟨_,fun k => hnorm (σ k) j⟩ (fun k => ((hB (σ k)).2 T).2 j)
  have hb : IsSobolevBound Ω 2 F (fun j x => b j x) := by
    refine ⟨fun j => ⟨Lp.memLp _,?_⟩,fun T => ⟨hl T,hprobe T⟩⟩
    obtain ⟨g,_,_,hg⟩ := hprobe (Sym.replicate Q 0) j
    filter_upwards [hg] with x hx using (abs_nonneg (g x)).trans hx
  have hs : MemMetricSobolev Ω 2 F := ⟨by norm_num,hm,_,hb⟩
  obtain ⟨D,hD,_⟩ := hs.existsUnique_dirichletEnergy hΩ hbd
  exact ⟨D,hD,(hD.le_lp_bounds b hb).trans
    (dls_weak_sum_sq_le (B := fun n => B (σ n)) hw
      (fun n => (he (σ n)).ge) (hψd.comp hσ.tendsto_atTop))⟩

end LeanGeometry.QValued
