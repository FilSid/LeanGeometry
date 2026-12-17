module

import LeanGeometry.GMT.QValued.Dirichlet
import LeanGeometry.GMT.QValued.Compactness
import LeanGeometry.GMT.QValued.DLSEndpointCounterexample
import LeanGeometry.GMT.QValued.LipschitzSobolev
import Mathlib.Util.AssertNoSorry

/-! Variational Dirichlet problems, compactness and the critical Hölder counterexample. -/

noncomputable section
namespace LeanGeometryTests.QValuedDirichlet
open LeanGeometry.QValued TopologicalSpace MeasureTheory Filter Set TauCeti
open scoped Topology
attribute [local instance] matchingMetric

variable {m n Q : ℕ} [NeZero m] {Ω : Opens (Source m)}
  {g : Source m → Sym (EuclideanSpace ℝ (Fin n)) Q}

-- The competitors range over all Sobolev representatives of the same trace class.
example (hΩ : Bornology.IsBounded (Ω : Set (Source m))) (hg : MemMetricSobolev Ω 2 g) :
    ∃ (F : Source m → Sym (EuclideanSpace ℝ (Fin n)) Q) (D : ℝ),
      SameSobolevTrace Ω F g ∧ HasDirichletEnergy Ω F D ∧
      ∀ (v : Source m → Sym (EuclideanSpace ℝ (Fin n)) Q) (e : ℝ),
        MemMetricSobolev Ω 2 v → SameSobolevTrace Ω v g → HasDirichletEnergy Ω v e → D ≤ e := by
  obtain ⟨F,_,ht,D,hD,hm⟩ := dls_dirichlet_exists hΩ hg
  exact ⟨F,D,ht,hD,fun v e _ hv he => hm v e he (hv.trans ht.symm)⟩

-- Derive the competitor's energy from membership for any finite-dimensional
-- real normed target, without requiring an inner product or a supplied energy.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {u : Source m → Sym E Q} (hb : Bornology.IsBounded (Ω : Set (Source m)))
    (hu : MemMetricSobolev Ω 2 u) :
    ∃ (F : Source m → Sym E Q) (d : ℝ), HasDirichletEnergy Ω F d ∧
      SameSobolevTrace Ω F u ∧ ∀ v : Source m → Sym E Q,
      MemMetricSobolev Ω 2 v → SameSobolevTrace Ω v u →
      ∃ e : ℝ, HasDirichletEnergy Ω v e ∧ d ≤ e := by
  obtain ⟨F, _, ht, d, hd, hcmp⟩ := dls_dirichlet_exists hb hu
  refine ⟨F, d, hd, ht, ?_⟩
  intro v hv htrace
  obtain ⟨e, he, _⟩ := hv.existsUnique_dirichletEnergy Ω.isOpen hb
  exact ⟨e, he, hcmp v e he (htrace.trans ht.symm)⟩

-- Neither an L² bound on the maps nor a Sobolev limit is an input.
example (hΩ : Bornology.IsBounded (Ω : Set (Source m))) (hg : MemMetricSobolev Ω 2 g)
    {u : ℕ → Source m → Sym (EuclideanSpace ℝ (Fin n)) Q} {d : ℕ → ℝ} {M : ℝ}
    (hu : ∀ k, HasDirichletEnergy Ω (u k) (d k)) (hd : ∀ k, d k ≤ M)
    (ht : ∀ k, SameSobolevTrace Ω (u k) g) :
    ∃ (φ : ℕ → ℕ) (F : Source m → Sym (EuclideanSpace ℝ (Fin n)) Q) (D : ℝ), StrictMono φ ∧
      Tendsto (fun k => eLpNorm (fun x => matchingDist (u (φ k) x) (F x)) 2
        (volume.restrict (Ω : Set (Source m)))) atTop (𝓝 0) ∧
      HasDirichletEnergy Ω F D ∧ SameSobolevTrace Ω F g ∧ D ≤ liminf d atTop :=
  dls_fixed_trace_compactness hΩ hg hu hd ht

-- An actual two-sheeted datum on the planar disk, x ↦ ⟦x₁⟧ + ⟦x₂⟧.
private def disk : Opens (Source 2) := ⟨Metric.ball 0 1,Metric.isOpen_ball⟩

example : ∃ F : Source 2 → Sym ℝ 2, MemMetricSobolev disk 2 F ∧
    SameSobolevTrace disk F forgetLabels ∧ IsDirMinimizing disk F := by
  have hb : Bornology.IsBounded (disk : Set (Source 2)) := Metric.isBounded_ball
  have hu : MemMetricSobolev disk 2 (forgetLabels (E := ℝ) (Q := 2)) :=
    (memMetricSobolev_of_lipschitz (m := 2) (Q := 2) (E := ℝ) (u := forgetLabels)
      (disk : Set (Source 2)) disk.isOpen hb (K := 1)
      (fun x y => (forgetLabels_lipschitz (E := ℝ) (Q := 2)).dist_le_mul x y) 2 (by norm_num)).1
  exact dls_dirichlet_exists hb hu

-- With scalar existence alone the minimizer attains the datum in mean.
example (hΩ : Bornology.IsBounded (Ω : Set (Source m))) (hex : ScalarTraceExists Ω)
    (hg : MemMetricSobolev Ω 2 g) :
    ∃ F a, HasSobolevTrace Ω g a ∧ IsDirMinimizing Ω F ∧
      ∀ᵐ y ∂dlsBoundaryMeasure Ω, Tendsto (fun r : ℝ => ⨍ x in
        Metric.ball y r ∩ (Ω : Set (Source m)), matchingDist (F x) (a y))
          (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨F,a,hF,_,ha,hFa,hmin⟩ := dls_dirichlet_attains_trace hΩ hex hg
  exact ⟨F,a,ha,hmin,hFa.metric_mean hΩ hex hF⟩

-- Unfold both scalar obligations. No Q-valued trace hypothesis is passed in.
example (hΩ : Bornology.IsBounded (Ω : Set (Source m)))
    (hex : ∀ w : W1p volume Ω 2, ∃ a : Source m → ℝ,
      MemLp a 2 (dlsBoundaryMeasure Ω) ∧ HasMeanTrace Ω (dlsBoundaryMeasure Ω) (W1p.valueL w) a)
    (hz : ∀ w : W1p volume Ω 2, HasMeanTrace Ω (dlsBoundaryMeasure Ω) (W1p.valueL w) 0 →
      w ∈ w1p0Submodule volume Ω 2)
    (hg : MemMetricSobolev Ω 2 g) :
    ∃ (F a : Source m → Sym (EuclideanSpace ℝ (Fin n)) Q) (D : ℝ),
      HasSobolevTrace Ω g a ∧ HasSobolevTrace Ω F a ∧ HasDirichletEnergy Ω F D ∧
      ∀ (v : Source m → Sym (EuclideanSpace ℝ (Fin n)) Q) (e : ℝ),
        HasDirichletEnergy Ω v e → HasSobolevTrace Ω v a → D ≤ e :=
  dls_dirichlet_of_zero_approximation hΩ hex hz hg

-- The counterexample stays in a bounded Sobolev family.
example (k : ℕ) :
    let f := dlsEndpointRamp k
    IsIntervalSobolevBound 0 1 2 (fun x => Sym.replicate 1 (f x)) (deriv f) ∧
      (∫ x in Icc (0 : ℝ) 1, (f x)^2) ≤ 1 ∧
      (∫ x in Icc (0 : ℝ) 1, (deriv f x)^2) = 1 := by
  obtain ⟨_, _, hv, _, hp, hd⟩ := dls_endpoint_ramp_sobolev k
  exact ⟨hp, hv, hd⟩

-- Uniform convergence alone leaves the critical seminorm unchanged.
example : TendstoUniformlyOn dlsEndpointRamp (fun _ => 0) atTop (Icc (0 : ℝ) 1) ∧
    ∀ n, eHolderNorm (1 / 2) (fun x : Icc (0 : ℝ) 1 => dlsEndpointRamp n x) = 1 :=
  ⟨dls_endpoint_ramp_uniform,dls_endpoint_ramp_holder⟩

example (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    ¬ ∃ g : ℝ → ℝ, TendstoUniformlyOn (dlsEndpointRamp ∘ σ) g atTop (Ioo (0 : ℝ) 1) ∧
      Tendsto (fun k => eHolderNorm (1 / 2)
        (fun x : Ioo (0 : ℝ) 1 => dlsEndpointRamp (σ k) x - g x)) atTop (𝓝 0) :=
  dls_endpoint_no_subsequence_open σ hσ

-- A single subsequence works for every smaller exponent.
example {f B : ℕ → ℝ → ℝ} (hc : ∀ k, ContinuousOn (f k) (Icc 0 1))
    (hs : ∀ k, IsIntervalSobolevBound 0 1 2 (fun x => Sym.replicate 1 (f k x)) (B k))
    (hb : ∃ C : ℝ, ∀ k, (eLpNorm (f k) 2 (volume.restrict (Icc (0 : ℝ) 1))).toReal +
      (eLpNorm (B k) 2 (volume.restrict (Icc (0 : ℝ) 1))).toReal ≤ C) :
    ∃ (σ : ℕ → ℕ) (u : ℝ → ℝ), StrictMono σ ∧ ContinuousOn u (Icc 0 1) ∧
      TendstoUniformlyOn (f ∘ σ) u atTop (Icc 0 1) ∧
      ∀ β : ℝ, 0 < β → β < 1/2 → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ k in atTop, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
          |(f (σ k) x - u x) - (f (σ k) y - u y)| ≤ ε * |x-y|^β :=
  dls_interval_subcritical_compact hc hs hb

end LeanGeometryTests.QValuedDirichlet

assert_no_sorry LeanGeometry.QValued.SameSobolevTrace.hasSobolevTrace
assert_no_sorry LeanGeometry.QValued.isDirMinimizing_iff_trace_comparison
assert_no_sorry LeanGeometry.QValued.dls_boundary_trace_closed
assert_no_sorry LeanGeometry.QValued.dls_dirichlet_attains_trace
assert_no_sorry LeanGeometry.QValued.dls_boundary_compactness
assert_no_sorry LeanGeometry.QValued.dls_dirichlet_of_zero_approximation
assert_no_sorry LeanGeometry.QValued.dlsBoundaryMeasure
assert_no_sorry LeanGeometry.QValued.dls_ae_frontier
assert_no_sorry LeanGeometry.QValued.ScalarTraceExists
assert_no_sorry LeanGeometry.QValued.ScalarTraceKernel
assert_no_sorry LeanGeometry.QValued.HasSobolevTrace
assert_no_sorry LeanGeometry.QValued.HasSobolevTrace.unique
assert_no_sorry LeanGeometry.QValued.dls_sobolev_trace_exists
assert_no_sorry LeanGeometry.QValued.HasSobolevTrace.probe_mean_trace
assert_no_sorry LeanGeometry.QValued.sameSobolevTrace_iff_boundary
assert_no_sorry LeanGeometry.QValued.dls_dirichlet_boundary_of_scalar_trace
assert_no_sorry LeanGeometry.QValued.dls_boundary_reconstruction
assert_no_sorry LeanGeometry.QValued.HasBoundaryTrace
assert_no_sorry LeanGeometry.QValued.boundary_ae_eq_iff_probes
assert_no_sorry LeanGeometry.QValued.HasBoundaryTrace.unique
assert_no_sorry LeanGeometry.QValued.sameSobolevTrace_iff_boundary_ae_eq
assert_no_sorry LeanGeometry.QValued.HasBallAverageTrace
assert_no_sorry LeanGeometry.QValued.HasBallAverageTrace.unique
assert_no_sorry LeanGeometry.QValued.HasBallAverageTrace.congr
assert_no_sorry LeanGeometry.QValued.hasBallAverageTrace_of_continuousOn
assert_no_sorry LeanGeometry.QValued.HasBoundaryTrace.ballAverage_unique
assert_no_sorry LeanGeometry.QValued.hasBoundaryTrace_ballAverage_iff
assert_no_sorry LeanGeometry.QValued.sameSobolevTrace_of_continuousOn_closure
assert_no_sorry LeanGeometry.QValued.IsDirMinimizing.le_of_continuous_boundary
assert_no_sorry LeanGeometry.QValued.dls_dirichlet_exists_continuous_boundary
assert_no_sorry LeanGeometry.QValued.MemMetricSobolev.probe_memLp
assert_no_sorry LeanGeometry.QValued.IsDirMinimizing
assert_no_sorry LeanGeometry.QValued.HasDirichletEnergy.le_liminf
assert_no_sorry LeanGeometry.QValued.dls_fixed_trace_closed
assert_no_sorry LeanGeometry.QValued.dls_fixed_trace_compactness
assert_no_sorry LeanGeometry.QValued.dls_dirichlet_exists
assert_no_sorry LeanGeometry.QValued.dlsEndpointRamp
assert_no_sorry LeanGeometry.QValued.dls_endpoint_ramp_sobolev
assert_no_sorry LeanGeometry.QValued.dls_endpoint_ramp_uniform
assert_no_sorry LeanGeometry.QValued.dls_endpoint_ramp_holder
assert_no_sorry LeanGeometry.QValued.dls_endpoint_ramp_holder_open
assert_no_sorry LeanGeometry.QValued.dls_endpoint_no_subsequence
assert_no_sorry LeanGeometry.QValued.dls_endpoint_no_subsequence_open
assert_no_sorry LeanGeometry.QValued.HasZeroProbeTrace
assert_no_sorry LeanGeometry.QValued.SameSobolevTrace
assert_no_sorry LeanGeometry.QValued.SameSobolevTrace.of_ae_eq
assert_no_sorry LeanGeometry.QValued.SameSobolevTrace.refl
assert_no_sorry LeanGeometry.QValued.SameSobolevTrace.symm
assert_no_sorry LeanGeometry.QValued.SameSobolevTrace.trans
assert_no_sorry LeanGeometry.QValued.dlsInteriorDensity
assert_no_sorry LeanGeometry.QValued.dlsInteriorDensity_neBot
assert_no_sorry LeanGeometry.QValued.dlsInteriorDensity_tendsto_local
assert_no_sorry LeanGeometry.QValued.dlsInteriorDensity_tendsto
assert_no_sorry LeanGeometry.QValued.dls_integral_sum_sq
assert_no_sorry LeanGeometry.QValued.HasDirichletEnergy.lp_bounds
assert_no_sorry LeanGeometry.QValued.HasDirichletEnergy.le_lp_bounds
assert_no_sorry LeanGeometry.QValued.dls_weak_sum_sq_le
assert_no_sorry LeanGeometry.QValued.dls_probe_tendsto
assert_no_sorry LeanGeometry.QValued.dls_energy_liminf_seq
assert_no_sorry LeanGeometry.QValued.dls_energy_lsc
assert_no_sorry LeanGeometry.QValued.HasMeanTrace
assert_no_sorry LeanGeometry.QValued.HasMeanTrace.congr
assert_no_sorry LeanGeometry.QValued.HasMeanTrace.sub
assert_no_sorry LeanGeometry.QValued.HasMeanTrace.ballAverage
assert_no_sorry LeanGeometry.QValued.dls_metric_compactness
assert_no_sorry LeanGeometry.QValued.HasBoundaryTrace.metric_mean
assert_no_sorry LeanGeometry.QValued.HasBoundaryTrace.lipschitz_mean
assert_no_sorry LeanGeometry.QValued.HasBoundaryTrace.lipschitz_ballAverage
assert_no_sorry LeanGeometry.QValued.HasSobolevTrace.metric_mean
assert_no_sorry LeanGeometry.QValued.HasSobolevTrace.lipschitz_trace
assert_no_sorry LeanGeometry.QValued.dls_probe_compactness
assert_no_sorry LeanGeometry.QValued.dls_probe_trace_closed
assert_no_sorry LeanGeometry.QValued.dls_weakPartial_of_w1p
assert_no_sorry LeanGeometry.QValued.dls_probe_gradient_sq_le
assert_no_sorry LeanGeometry.QValued.dls_probe_norm_bound
assert_no_sorry LeanGeometry.QValued.dls_zero_trace_ball_compact
assert_no_sorry LeanGeometry.QValued.IsWeakPartial.hasWeakLineDerivOn
assert_no_sorry LeanGeometry.QValued.dls_w1p_of_weak_partials
assert_no_sorry LeanGeometry.QValued.dls_probe_w1p
assert_no_sorry LeanGeometry.QValued.hasZeroProbeTrace_iff_mem
assert_no_sorry LeanGeometry.QValued.hasZeroProbeTrace_sub_iff
assert_no_sorry LeanGeometry.QValued.dlsProbeW1p
assert_no_sorry LeanGeometry.QValued.dlsProbeW1p_value
assert_no_sorry LeanGeometry.QValued.sameSobolevTrace_iff_probe_sub_mem
assert_no_sorry LeanGeometry.QValued.sameSobolevTrace_iff_probe_trace_eq
assert_no_sorry LeanGeometry.QValued.dls_subcritical_interpolation
assert_no_sorry LeanGeometry.QValued.dls_half_holder_compact
assert_no_sorry LeanGeometry.QValued.dls_scalar_interval_half_holder
assert_no_sorry LeanGeometry.QValued.dls_interval_subcritical_compact
assert_no_sorry LeanGeometry.QValued.dls_weak_subseq
assert_no_sorry LeanGeometry.QValued.dls_l2_weak_subseq
assert_no_sorry LeanGeometry.QValued.dls_weak_integral_mul
assert_no_sorry LeanGeometry.QValued.dls_weak_probe_closed
assert_no_sorry LeanGeometry.QValued.dls_zero_mean_trace
assert_no_sorry LeanGeometry.QValued.scalarTraceKernel_of_zero_mem
