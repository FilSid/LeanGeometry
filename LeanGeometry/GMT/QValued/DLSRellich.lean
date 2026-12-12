module

public import LeanGeometry.GMT.QValued.DLSDirichlet
public import LeanGeometry.GMT.QValued.DLSTraceChartGeometry
import LeanGeometry.GMT.QValued.DLSTraceRellich
import LeanGeometry.GMT.QValued.DLSProbeSobolev

/-! # Rellich compactness in matching distance without prescribed traces

De Lellis–Spadaro, *Q-valued functions revisited*, arXiv:0803.0060v4,
Proposition 2.11(i)–(ii), p. 25, at p = q = 2. The L² compactness
statement also holds in dimension one. Each distance probe has gradient
energy bounded by the intrinsic energy. A single fixed configuration
controls the L² norms of all probes, with constants depending on the
probe. We select a sequence realizing the liminf before diagonalizing.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Bornology Set TauCeti
open scoped Topology
attribute [local instance] matchingMetric

variable {n Q : ℕ} {E : Type*} [NormedAddCommGroup E]
local notation "X" => Source (n+1)
variable {Ω : Opens (Source (n+1))}

/-- A scalar probe admits a Sobolev representative with its gradient
energy bounded by the total energy of the Q-valued function. -/
private theorem probe_with_gradient_bound {f : X → Sym E Q} {d : ℝ}
    (hf : HasDirichletEnergy Ω f d) (T : Sym E Q) :
    ∃ w : W1p volume Ω 2,
      (W1p.valueL w : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)] (fun x => matchingDist (f x) T) ∧
      ‖W1p.gradient w‖ ^ 2 ≤ d := by
  obtain ⟨b,hb,rfl⟩ := hf.lp_bounds
  obtain ⟨hval,hder⟩ := hb.2 T
  choose g hg hd hg' using hder
  obtain ⟨w,hw,hw'⟩ := dls_w1p_of_weak_partials (Ω := Ω) hval hg hd
  refine ⟨w,hw,?_⟩
  rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,← dls_integral_sum_sq b]
  apply integral_mono_ae ((MeasureTheory.Lp.memLp (TauCeti.W1p.gradient w)).norm.integrable_sq)
    (integrable_finsetSum Finset.univ (fun j _ => (Lp.memLp (b j)).integrable_sq))
  filter_upwards [ae_all_iff.mpr hw',ae_all_iff.mpr hg'] with x hx hx'
  simp only [PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs]
  apply Finset.sum_le_sum
  intro j _
  rw [show W1p.gradient w x j = g j x from hx j]
  exact sq_le_sq.mpr ((hx' j).trans (le_abs_self _))

variable {f : ℕ → Source (n+1) → Sym E Q} {d : ℕ → ℝ} {M R : ℝ}

private theorem probe_rellich (h : IsDLSLipschitzDomain Ω) (hb : IsBounded (Ω : Set X))
    (hf : ∀ k, HasDirichletEnergy Ω (f k) (d k)) (hd : ∀ k, d k ≤ M)
    (P : Sym E Q) (hl : ∀ k, (eLpNorm (fun x => matchingDist (f k x) P) 2
      (volume.restrict (Ω : Set X))).toReal ≤ R)
    (T : Sym E Q) :
    ∃ (φ : ℕ → ℕ) (u : X → ℝ), StrictMono φ ∧ MemLp u 2 (volume.restrict (Ω : Set X)) ∧
      Tendsto (fun k => eLpNorm (fun x => matchingDist (f (φ k) x) T - u x) 2
        (volume.restrict (Ω : Set X))) atTop (𝓝 0) := by
  let : IsFiniteMeasure (volume.restrict (Ω : Set X)) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hc : MemLp (fun _ : X => matchingDist P T) 2 (volume.restrict (Ω : Set X)) := memLp_const _
  let C := hc.toLp _
  choose w hw hg using fun k => probe_with_gradient_bound (hf k) T
  have hnorm (k : ℕ) : ‖w k‖ ≤ R + ‖C‖ + Real.sqrt M := by
    refine (W1p.norm_le_norm_value_add_norm_gradient (w k)).trans
      (add_le_add ?_ (Real.le_sqrt_of_sq_le ((hg k).trans (hd k))))
    have hp := (hf k).1.probe_memLp P
    let p := hp.toLp _
    have hp' : ‖p‖ ≤ R := by
      rw [Lp.norm_toLp]
      exact hl k
    rw [← W1p.valueL_apply]
    apply le_trans _ ((norm_add_le p C).trans (add_le_add hp' le_rfl))
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hw k,Lp.coeFn_add p C,hp.coeFn_toLp,hc.coeFn_toLp] with x hx ha h₁ h₂
    have hnn : 0 ≤ matchingDist (f k x) T := dist_nonneg (x := f k x) (y := T)
    rw [hx,ha,Pi.add_apply,h₁,h₂,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hnn]
    exact (matchingDist_triangle _ P _).trans (le_abs_self _)
  have hK := (dls_isCompactOperator_valueL hb h.charts).isCompact_closure_image_closedBall
    (R + ‖C‖ + Real.sqrt M)
  obtain ⟨v,_,φ,hφ,hv⟩ := hK.tendsto_subseq (x := fun k => W1p.valueL (w k))
    (fun k => subset_closure ⟨w k,mem_closedBall_zero_iff.mpr (hnorm k),rfl⟩)
  refine ⟨φ,v,hφ,Lp.memLp _,?_⟩
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun k x => matchingDist (f (φ k) x) T)
    (fun k => (hf (φ k)).1.probe_memLp T) v (Lp.memLp v)).mp
  rw [Lp.toLp_coeFn]
  apply hv.congr'
  exact Eventually.of_forall fun k =>
    Lp.ext ((hw (φ k)).trans ((hf (φ k)).1.probe_memLp T).coeFn_toLp.symm)

/-- Strong L² compactness of bounded sequences in W¹,² with values in
the space of unordered Q-tuples. It suffices to control the L² distance
to one fixed tuple. Finiteness of these norms follows from `hf`.
The limit has energy at most the liminf along the original sequence. -/
theorem IsDLSLipschitzDomain.rellich [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (h : IsDLSLipschitzDomain Ω) (hb : IsBounded (Ω : Set X))
    (hf : ∀ k, HasDirichletEnergy Ω (f k) (d k)) (hd : ∀ k, d k ≤ M)
    (P : Sym E Q) (hl : ∀ k, (eLpNorm (fun x => matchingDist (f k x) P) 2
      (volume.restrict (Ω : Set X))).toReal ≤ R) :
    ∃ (φ : ℕ → ℕ) (F : X → Sym E Q) (D : ℝ), StrictMono φ ∧
      Tendsto (fun k => eLpNorm (fun x => matchingDist (f (φ k) x) (F x)) 2
        (volume.restrict (Ω : Set X))) atTop (𝓝 0) ∧ HasDirichletEnergy Ω F D ∧ D ≤ liminf d atTop := by
  let : IsFiniteMeasure (volume.restrict (Ω : Set X)) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨σ,hσ,hσd⟩ := dls_energy_liminf_seq hf hd
  obtain ⟨τ,F,hτ,hm,hL,hlim⟩ := dls_metric_compactness
    (μ := volume.restrict (Ω : Set X)) (f ∘ σ)
    (fun k => (hf (σ k)).1.2.1) (fun k => (hf (σ k)).1.probe_memLp)
    (fun ψ => probe_rellich (f := f ∘ σ ∘ ψ) (d := d ∘ σ ∘ ψ) h hb
      (fun k => hf _) (fun k => hd _) P (fun k => hl _))
  let φ := σ ∘ τ
  have he (k : ℕ) : HasDirichletEnergy Ω ((f ∘ φ) k) ((d ∘ φ) k) := hf (φ k)
  obtain ⟨D,hD,hD'⟩ := dls_energy_lsc Ω.isOpen hb he (fun k => hd (φ k)) hm hL hlim
  exact ⟨φ,F,D,hσ.comp hτ,hlim,hD,hD'.trans_eq (hσd.comp hτ.tendsto_atTop).liminf_eq⟩

end LeanGeometry.QValued
