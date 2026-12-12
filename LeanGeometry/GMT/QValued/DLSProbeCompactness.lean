module

public import LeanGeometry.GMT.QValued.DLSProbeGradient
public import LeanGeometry.GMT.QValued.DLSProbeRellich

/-! # Strong compactness and persistence of the scalar distance traces

De Lellis–Spadaro, *Q-valued functions revisited*, arXiv:0803.0060v4,
§2.3, Theorem 0.8. For one fixed test configuration, the scalar probes of
an energy-bounded family with prescribed trace lie in a compact translate
of a zero-trace ball image in L². This also retains the variational trace
for any given strong limit. The extracted subsequence here may depend on
the configuration.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TauCeti TopologicalSpace MeasureTheory Filter Bornology Set Topology
attribute [local instance] W1p0.instNormedAddCommGroup

variable {m : ℕ} [NeZero m] {Ω : Opens (Source m)} {E : Type*} [NormedAddCommGroup E]
  {Q : ℕ} {f : ℕ → Source m → Sym E Q} {g : Source m → Sym E Q} {d : ℕ → ℝ} {M : ℝ}

private theorem compact_probe_set (hΩ : IsBounded (Ω : Set (Source m)))
    (hg : MemMetricSobolev Ω 2 g) (M : ℝ) (T : Sym E Q) :
    ∃ C : Set (Lp ℝ 2 (volume.restrict (Ω : Set (Source m)))), IsCompact C ∧
      (∀ (F : Source m → Sym E Q) (D : ℝ), HasDirichletEnergy Ω F D → D ≤ M →
        HasZeroProbeTrace Ω (fun x => matchingDist (F x) T - matchingDist (g x) T) →
        ∀ hF : MemLp (fun x => matchingDist (F x) T) 2 (volume.restrict (Ω : Set (Source m))),
          hF.toLp _ ∈ C) ∧
      ∀ (u : Source m → ℝ) (hu : MemLp u 2 (volume.restrict (Ω : Set (Source m)))),
        hu.toLp u ∈ C → HasZeroProbeTrace Ω (fun x => u x - matchingDist (g x) T) := by
  obtain ⟨R, hR⟩ := dls_probe_norm_bound hΩ hg M
  obtain ⟨_, _, c, hc⟩ := hg
  let G := (hc.2 T).1.toLp _
  have hG : (G : Source m → ℝ) =ᵐ[volume.restrict (Ω : Set (Source m))]
      fun x => matchingDist (g x) T := (hc.2 T).1.coeFn_toLp
  have hcompact := dls_zero_trace_ball_compact hΩ R
  refine ⟨_, hcompact.image (continuous_id.add (continuous_const (y := G))), ?_, ?_⟩
  · intro F D hD hM ht hF
    obtain ⟨w, hw⟩ := ht
    have hnorm := hR F D hD hM T w hw
    refine ⟨W1p0.valueL w, ⟨w, mem_closedBall_zero_iff.mpr hnorm, rfl⟩, ?_⟩
    change W1p0.valueL w + G = _
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (W1p0.valueL w) G, hw, hG, hF.coeFn_toLp] with x ha hb h₁ h₂
    simp only [ha, Pi.add_apply, hb, h₁, h₂, sub_add_cancel]
  · rintro u hu ⟨_, ⟨w, _, rfl⟩, he⟩
    change W1p0.valueL w + G = hu.toLp u at he
    have hu' : ((W1p0.valueL w + G : Lp ℝ 2 (volume.restrict (Ω : Set (Source m)))) :
        Source m → ℝ) =ᵐ[volume.restrict (Ω : Set (Source m))] u := by
      rw [he]
      exact hu.coeFn_toLp
    refine ⟨w, ?_⟩
    filter_upwards [Lp.coeFn_add (W1p0.valueL w) G, hu', hG] with x ha hb h₁
    exact eq_sub_iff_add_eq.mpr (by rw [← h₁]; exact ha.symm.trans hb)

omit [NeZero m] in
private theorem energy_probe_memLp {F : Source m → Sym E Q} {D : ℝ}
    (h : HasDirichletEnergy Ω F D) (T : Sym E Q) :
    MemLp (fun x => matchingDist (F x) T) 2 (volume.restrict (Ω : Set (Source m))) := by
  obtain ⟨_, _, hb, _⟩ := h
  exact (hb.1.2 T).1

/-- Strong L² subsequential compactness of any single probe.
The test configuration is chosen before the subsequence. -/
theorem dls_probe_compactness (hΩ : IsBounded (Ω : Set (Source m)))
    (hg : MemMetricSobolev Ω 2 g) (hf : ∀ n, HasDirichletEnergy Ω (f n) (d n))
    (hd : ∀ n, d n ≤ M) (ht : ∀ n, SameSobolevTrace Ω (f n) g) (T : Sym E Q) :
    ∃ (φ : ℕ → ℕ) (u : Source m → ℝ), StrictMono φ ∧
      MemLp u 2 (volume.restrict (Ω : Set (Source m))) ∧
      Tendsto (fun k => eLpNorm (fun x => matchingDist (f (φ k) x) T - u x) 2
        (volume.restrict (Ω : Set (Source m)))) atTop (𝓝 0) := by
  obtain ⟨C, hC, hmem, _⟩ := compact_probe_set hΩ hg M T
  let F (n : ℕ) (x : Source m) := matchingDist (f n x) T
  have hF (n : ℕ) : MemLp (F n) 2 (volume.restrict (Ω : Set (Source m))) :=
    energy_probe_memLp (hf n) T
  obtain ⟨v, _, φ, hφ, hv⟩ := hC.tendsto_subseq (x := fun n => (hF n).toLp (F n))
    (fun n => hmem (f n) (d n) (hf n) (hd n) (ht n T) (hF n))
  refine ⟨φ, v, hφ, Lp.memLp _, ?_⟩
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun k => F (φ k)) (fun k => hF (φ k))
    v (Lp.memLp v)).mp
  rw [Lp.toLp_coeFn]
  exact hv

/-- Every given strong L² limit of the probes inherits the prescribed
trace, without requiring convergence of the gradient norms. -/
theorem dls_probe_trace_closed (hΩ : IsBounded (Ω : Set (Source m)))
    (hg : MemMetricSobolev Ω 2 g) (hf : ∀ n, HasDirichletEnergy Ω (f n) (d n))
    (hd : ∀ n, d n ≤ M) (ht : ∀ n, SameSobolevTrace Ω (f n) g) (T : Sym E Q)
    {u : Source m → ℝ} (hu : MemLp u 2 (volume.restrict (Ω : Set (Source m))))
    (hlim : Tendsto (fun k => eLpNorm (fun x => matchingDist (f k x) T - u x) 2
      (volume.restrict (Ω : Set (Source m)))) atTop (𝓝 0)) :
    HasZeroProbeTrace Ω (fun x => u x - matchingDist (g x) T) := by
  obtain ⟨C, hC, hmem, htrace⟩ := compact_probe_set hΩ hg M T
  let F (n : ℕ) (x : Source m) := matchingDist (f n x) T
  have hF (n : ℕ) : MemLp (F n) 2 (volume.restrict (Ω : Set (Source m))) :=
    energy_probe_memLp (hf n) T
  have htend := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' F hF u hu (fi := atTop)).mpr hlim
  exact htrace u hu (hC.isClosed.mem_of_tendsto htend
    (.of_forall fun n => hmem (f n) (d n) (hf n) (hd n) (ht n T) (hF n)))

end LeanGeometry.QValued
