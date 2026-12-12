module

public import LeanGeometry.GMT.QValued.DLSFixedTraceClass
public import LeanGeometry.GMT.QValued.DLSLowerSemicontinuity
public import LeanGeometry.GMT.QValued.DLSMetricCompactness
public import LeanGeometry.GMT.QValued.DLSProbeCompactness
import Mathlib.Topology.Order.IsLUB

/-! # De Lellis–Spadaro, Theorem 0.8 in a variational trace class

For arbitrary bounded open sets of positive dimension we prove sequential
closure of the prescribed trace class, strong L² compactness of its energy
sublevels, and existence of a minimizer. We use the intrinsic energy and
the scalar W¹,²₀ formulation of equal traces. No extension operator or
compactness of the full W¹,² inclusion on such sets is presumed.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Bornology Topology

variable {m Q : ℕ} {E : Type*} [NormedAddCommGroup E]
  {Ω : Opens (Source m)} {g F : Source m → Sym E Q}
  {f : ℕ → Source m → Sym E Q} {d : ℕ → ℝ} {M : ℝ}

theorem MemMetricSobolev.probe_memLp {U : Set (Source m)}
    (h : MemMetricSobolev U 2 F) (T : Sym E Q) :
    MemLp (fun x => matchingDist (F x) T) 2 (volume.restrict U) := by
  obtain ⟨_,_,_,hb⟩ := h
  exact (hb.2 T).1

/-- Dir-minimality against all Sobolev competitors of the same variational trace.
Existence of the intrinsic energy for every such competitor on a bounded open
set is supplied by `MemMetricSobolev.existsUnique_dirichletEnergy`. -/
@[expose] def IsDirMinimizing (Ω : Opens (Source m)) (F : Source m → Sym E Q) : Prop :=
  ∃ D, HasDirichletEnergy Ω F D ∧ ∀ (v : Source m → Sym E Q) (e : ℝ),
    HasDirichletEnergy Ω v e → SameSobolevTrace Ω v F → D ≤ e

/-- The energy inequality (2.21) for a given Sobolev limit. -/
theorem HasDirichletEnergy.le_liminf {D : ℝ} (hD : HasDirichletEnergy Ω F D)
    (hΩ : IsBounded (Ω : Set (Source m)))
    (hf : ∀ n, HasDirichletEnergy Ω (f n) (d n)) (hd : ∀ n, d n ≤ M)
    (hlim : Tendsto (fun n => eLpNorm (fun x => matchingDist (f n x) (F x)) 2
      (volume.restrict (Ω : Set (Source m)))) atTop (𝓝 0)) : D ≤ liminf d atTop := by
  obtain ⟨_,hE,hE'⟩ := dls_energy_lsc Ω.isOpen hΩ hf hd hD.1.2.1 hD.1.probe_memLp hlim
  exact (hD.unique hE).trans_le hE'

variable [NeZero m]

/-- Proposition 2.10, sequential closedness for the variational class, p = 2.
The two convergence hypotheses are exactly the bounds in Definition 2.9. -/
theorem dls_fixed_trace_closed (hΩ : IsBounded (Ω : Set (Source m)))
    (hg : MemMetricSobolev Ω 2 g) (hf : ∀ n, HasDirichletEnergy Ω (f n) (d n))
    (hd : ∀ n, d n ≤ M) (ht : ∀ n, SameSobolevTrace Ω (f n) g)
    (hF : MemMetricSobolev Ω 2 F)
    (hlim : Tendsto (fun n => eLpNorm (fun x => matchingDist (f n x) (F x)) 2
      (volume.restrict (Ω : Set (Source m)))) atTop (𝓝 0)) :
    SameSobolevTrace Ω F g := by
  intro T
  exact dls_probe_trace_closed hΩ hg hf hd ht T (hF.probe_memLp T)
    (dls_probe_tendsto (fun n => (hf n).1.probe_memLp T) (hF.probe_memLp T) hlim)

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- In a prescribed trace class, an energy bound alone suffices for strong
L² subsequential compactness. The limit stays in the class, and its energy
is bounded above by the liminf along the original sequence. -/
theorem dls_fixed_trace_compactness (hΩ : IsBounded (Ω : Set (Source m)))
    (hg : MemMetricSobolev Ω 2 g) (hf : ∀ n, HasDirichletEnergy Ω (f n) (d n))
    (hd : ∀ n, d n ≤ M) (ht : ∀ n, SameSobolevTrace Ω (f n) g) :
    ∃ (φ : ℕ → ℕ) (F : Source m → Sym E Q) (D : ℝ), StrictMono φ ∧
      Tendsto (fun k => eLpNorm (fun x => matchingDist (f (φ k) x) (F x)) 2
        (volume.restrict (Ω : Set (Source m)))) atTop (𝓝 0) ∧
      HasDirichletEnergy Ω F D ∧ SameSobolevTrace Ω F g ∧ D ≤ liminf d atTop := by
  let : IsFiniteMeasure (volume.restrict (Ω : Set (Source m))) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  obtain ⟨σ,hσ,hσd⟩ := dls_energy_liminf_seq hf hd
  obtain ⟨τ,F,hτ,hm,hl,hlim⟩ := dls_metric_compactness
    (μ := volume.restrict (Ω : Set (Source m))) (f ∘ σ)
    (fun k => (hf (σ k)).1.2.1) (fun k => (hf (σ k)).1.probe_memLp)
    (fun ψ => dls_probe_compactness (f := f ∘ σ ∘ ψ) (d := d ∘ σ ∘ ψ) hΩ hg
      (fun k => hf _) (fun k => hd _) (fun k => ht _))
  let φ := σ ∘ τ
  have he (k : ℕ) : HasDirichletEnergy Ω ((f ∘ φ) k) ((d ∘ φ) k) := hf (φ k)
  obtain ⟨D,hD,hD'⟩ := dls_energy_lsc Ω.isOpen hΩ he (fun k => hd (φ k)) hm hl hlim
  refine ⟨φ,F,D,hσ.comp hτ,hlim,hD,
    dls_fixed_trace_closed hΩ hg he (fun k => hd (φ k)) (fun k => ht (φ k)) hD.1 hlim,?_⟩
  exact hD'.trans_eq (hσd.comp hτ.tendsto_atTop).liminf_eq

/-- Theorem 0.8 for the variational definition of equal trace, for every
bounded open set in positive dimension and every Sobolev datum. -/
theorem dls_dirichlet_exists (hΩ : IsBounded (Ω : Set (Source m)))
    (hg : MemMetricSobolev Ω 2 g) :
    ∃ F : Source m → Sym E Q, MemMetricSobolev Ω 2 F ∧
      SameSobolevTrace Ω F g ∧ IsDirMinimizing Ω F := by
  let S : Set ℝ := {e | ∃ v, HasDirichletEnergy Ω v e ∧ SameSobolevTrace Ω v g}
  obtain ⟨e,he,_⟩ := hg.existsUnique_dirichletEnergy Ω.isOpen hΩ
  have hne : S.Nonempty := ⟨e,g,he,SameSobolevTrace.refl Ω g⟩
  have hbb : BddBelow S := by
    refine ⟨0,?_⟩
    rintro _ ⟨_,hv,_⟩
    exact hv.nonneg
  obtain ⟨d,hanti,hlim,hd⟩ := exists_seq_tendsto_sInf hne hbb
  choose f hf ht using hd
  obtain ⟨_,F,D,_,_,hD,hT,hmin⟩ :=
    dls_fixed_trace_compactness hΩ hg hf (fun n => hanti (Nat.zero_le n)) ht
  refine ⟨F,hD.1,hT,D,hD,fun v a hv ht' => ?_⟩
  exact (hmin.trans_eq hlim.liminf_eq).trans (csInf_le hbb ⟨v,hv,ht'.trans hT⟩)

end LeanGeometry.QValued
