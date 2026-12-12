module

public import LeanGeometry.GMT.QValued.DLSTraceOperator
public import LeanGeometry.GMT.QValued.DLSBoundaryCompactness
public import LeanGeometry.GMT.QValued.DLSMetricMeanTrace
import LeanGeometry.GMT.QValued.DLSTraceBall

/-! # De Lellis–Spadaro, Theorem 0.8

Existence for the Dirichlet problem on a bounded Lipschitz open set in
any positive Euclidean dimension. Boundary equality is taken almost
everywhere for codimension-one Hausdorff measure. The comparison below
allows an arbitrary representative of each competitor's boundary value.
The proof uses the common majorants from §1 of the authors' errata.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory TopologicalSpace Filter Bornology Set
open scoped Topology
attribute [local instance] matchingMetric

variable {n Q : ℕ} {Ω : Opens (Source (n+1))}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local notation "X" => Source (n+1)
variable {f g a b : Source (n+1) → Sym E Q}

/-- The existence and uniqueness part of Proposition 2.10 for p = 2,
including convergence in mean matching distance. -/
theorem IsDLSLipschitzDomain.trace_exists (h : IsDLSLipschitzDomain Ω)
    (hb : IsBounded (Ω : Set X)) (hf : MemMetricSobolev Ω 2 f) :
    ∃ a, HasSobolevTrace Ω f a ∧
      (∀ b, HasSobolevTrace Ω f b → b =ᵐ[dlsBoundaryMeasure Ω] a) ∧
      ∀ᵐ y ∂dlsBoundaryMeasure Ω, Tendsto (fun r : ℝ =>
        ⨍ x in Metric.ball y r ∩ (Ω : Set X), matchingDist (f x) (a y))
          (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨a,ha,_⟩ := dls_sobolev_trace_exists hb (h.scalarTraceExists hb) hf
  exact ⟨a,ha,fun _ hb' => hb'.unique ha,ha.metric_mean hb (h.scalarTraceExists hb) hf⟩

/-- The fixed variational class coincides with the boundary class in (2.10). -/
theorem IsDLSLipschitzDomain.sameTrace_iff (h : IsDLSLipschitzDomain Ω)
    (hb : IsBounded (Ω : Set X)) (hf : MemMetricSobolev Ω 2 f) (hg : MemMetricSobolev Ω 2 g)
    (ha : HasSobolevTrace Ω f a) (hb' : HasSobolevTrace Ω g b) :
    SameSobolevTrace Ω f g ↔ a =ᵐ[dlsBoundaryMeasure Ω] b :=
  sameSobolevTrace_iff_boundary hb (h.scalarTraceExists hb) (h.scalarTraceKernel hb) hf hg ha hb'

/-- Proposition 2.10, sequential closedness of the fixed boundary class at p = 2. -/
theorem IsDLSLipschitzDomain.trace_closed (h : IsDLSLipschitzDomain Ω)
    (hb : IsBounded (Ω : Set X)) {u : ℕ → X → Sym E Q} {d : ℕ → ℝ} {M : ℝ}
    (hu : ∀ k, HasDirichletEnergy Ω (u k) (d k)) (hd : ∀ k, d k ≤ M)
    (ht : ∀ k, HasSobolevTrace Ω (u k) a) (hf : MemMetricSobolev Ω 2 f)
    (hlim : Tendsto (fun k => eLpNorm (fun x => matchingDist (u k x) (f x)) 2
      (volume.restrict (Ω : Set X))) atTop (𝓝 0)) :
    HasSobolevTrace Ω f a :=
  dls_boundary_trace_closed hb (h.scalarTraceExists hb) (h.charts.zero_mem hb) hu hd ht hf hlim

/-- Compactness and lower semicontinuity with the boundary value fixed.
Only a uniform bound for the energies is needed. -/
theorem IsDLSLipschitzDomain.trace_compactness (h : IsDLSLipschitzDomain Ω)
    (hb : IsBounded (Ω : Set X)) {u : ℕ → X → Sym E Q} {d : ℕ → ℝ} {M : ℝ}
    (hu : ∀ k, HasDirichletEnergy Ω (u k) (d k)) (hd : ∀ k, d k ≤ M)
    (ht : ∀ k, HasSobolevTrace Ω (u k) a) :
    ∃ (σ : ℕ → ℕ) (f : X → Sym E Q) (D : ℝ), StrictMono σ ∧
      Tendsto (fun k => eLpNorm (fun x => matchingDist (u (σ k) x) (f x)) 2
        (volume.restrict (Ω : Set X))) atTop (𝓝 0) ∧
      HasDirichletEnergy Ω f D ∧ HasSobolevTrace Ω f a ∧ D ≤ liminf d atTop :=
  dls_boundary_compactness hb (h.scalarTraceExists hb) (h.charts.zero_mem hb) hu hd ht

/-- Dir-minimality as comparison against every Sobolev competitor with
the same boundary value a.e., as in the introduction on page 4. -/
theorem IsDLSLipschitzDomain.minimizing_iff (h : IsDLSLipschitzDomain Ω)
    (hb : IsBounded (Ω : Set X)) {D : ℝ} (hf : HasDirichletEnergy Ω f D)
    (ha : HasSobolevTrace Ω f a) :
    IsDirMinimizing Ω f ↔ ∀ (v b : X → Sym E Q) (e : ℝ), HasDirichletEnergy Ω v e →
      HasSobolevTrace Ω v b → b =ᵐ[dlsBoundaryMeasure Ω] a → D ≤ e := by
  constructor
  · rintro ⟨_,hD,hmin⟩ v b e hv htrace heq
    exact (hf.unique hD).trans_le
      (hmin v e hv ((h.sameTrace_iff hb hv.1 hf.1 htrace ha).mpr heq))
  · intro hm
    exact (isDirMinimizing_iff_trace_comparison hb (h.scalarTraceExists hb)
      (h.charts.zero_mem hb) hf ha).mpr (fun v e hv ht => hm v a e hv ht EventuallyEq.rfl)

/-- **DLS Theorem 0.8** (arXiv:0803.0060v4, p. 4). For every Sobolev datum
on a bounded Lipschitz open set there is a Dir-minimizer with its actual
boundary value. The energy comparison is included explicitly. -/
theorem dls_theorem_0_8 (h : IsDLSLipschitzDomain Ω)
    (hb : IsBounded (Ω : Set X)) (hg : MemMetricSobolev Ω 2 g) :
    ∃ (f a : X → Sym E Q) (D : ℝ), MemMetricSobolev Ω 2 f ∧
      HasSobolevTrace Ω g a ∧ HasSobolevTrace Ω f a ∧ IsDirMinimizing Ω f ∧
      HasDirichletEnergy Ω f D ∧ ∀ (v b : X → Sym E Q) (e : ℝ), HasDirichletEnergy Ω v e →
        HasSobolevTrace Ω v b → b =ᵐ[dlsBoundaryMeasure Ω] a → D ≤ e := by
  obtain ⟨f,a,_,_,hg',hf',hm⟩ := dls_dirichlet_attains_trace hb (h.scalarTraceExists hb) hg
  obtain ⟨D,hD,hcomp⟩ := hm
  have hm : IsDirMinimizing Ω f := ⟨D,hD,hcomp⟩
  exact ⟨f,a,D,hD.1,hg',hf',hm,hD,(h.minimizing_iff hb hD hf').mp hm⟩

/-- The prescribed-boundary formulation. A choice of Sobolev extension
of the datum suffices. For each competitor, the existence of its energy
and the comparison are both conclusions. -/
theorem dls_dirichlet_of_trace (h : IsDLSLipschitzDomain Ω)
    (hb : IsBounded (Ω : Set X)) (hg : MemMetricSobolev Ω 2 g) (ha : HasSobolevTrace Ω g a) :
    ∃ (f : X → Sym E Q) (D : ℝ), HasSobolevTrace Ω f a ∧ IsDirMinimizing Ω f ∧
      HasDirichletEnergy Ω f D ∧ ∀ (v : X → Sym E Q), MemMetricSobolev Ω 2 v →
        HasSobolevTrace Ω v a → ∃ e, HasDirichletEnergy Ω v e ∧ D ≤ e := by
  obtain ⟨f,b,D,hf,hg',hf',hm,hD,hcmp⟩ := dls_theorem_0_8 h hb hg
  have hfg := (h.sameTrace_iff hb hf hg hf' hg').mpr EventuallyEq.rfl
  refine ⟨f,D,hfg.hasSobolevTrace hb (h.scalarTraceExists hb) hf hg ha,hm,hD,?_⟩
  intro v hv ht
  obtain ⟨e,he,_⟩ := hv.existsUnique_dirichletEnergy Ω.isOpen hb
  exact ⟨e,he,hcmp v a e he ht (ha.unique hg')⟩

/-- On a ball the boundary regularity and boundedness follow from the geometry. -/
theorem dls_dirichlet_ball (z : X) (r : ℝ) (hg : MemMetricSobolev (Metric.ball z r) 2 g) :
    let B : Opens X := ⟨Metric.ball z r,Metric.isOpen_ball⟩
    ∃ f a : X → Sym E Q, MemMetricSobolev B 2 f ∧ HasSobolevTrace B g a ∧
      HasSobolevTrace B f a ∧ IsDirMinimizing B f := by
  obtain ⟨f,a,_,hf,ht,ht',hm,_⟩ :=
    dls_theorem_0_8 (IsDLSLipschitzDomain.ball z r) Metric.isBounded_ball hg
  exact ⟨f,a,hf,ht,ht',hm⟩

end LeanGeometry.QValued
