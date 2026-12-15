module

public import LeanGeometry.Ilmanen1995.DenseShrinkerGraphs
public import LeanGeometry.Ilmanen1995.SlicewiseIntegralBlowup
import Mathlib.Tactic.Linarith

/-! # Density strata of the parabolic reference slice -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {m ν : ℝ → Measure E} {y : E} {T : ℝ}
    {W : Measure (SurfaceVarifoldPoint E)} {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E}
    {P : ℝ → E → SurfacePlane E} {d : ℝ}

/-- The reference slice of the original parabolic limit has a relatively
open, dense set of graphs of locally constant positive multiplicity.
Its complement consists exactly of points approached by lower densities. -/
public theorem HasIntegralGaussianBlowup.dense_weak_graphs
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d) :
    ∃ O : Set E, IsOpen O ∧ (ν (-1)).support ⊆ closure ((ν (-1)).support ∩ O) ∧
      ∀ x ∈ (ν (-1)).support, (θ x = 1 → x ∈ O) ∧
        (x ∈ O ↔ HasWeakShrinkerGraphAt W θ x) ∧
        (x ∉ O ↔ ∀ r > 0, ∃ z ∈ Metric.ball x r ∩ (ν (-1)).support, θ z < θ x) := by
  obtain ⟨_,_,hw,he,hg,_,hθ,_⟩ := h
  rw [← he]
  obtain ⟨O,ho,hc,hh⟩ := hw.dense_weak_graphs hg hθ
  refine ⟨O,ho,hc,?_⟩
  intro x hx
  obtain ⟨h1,h2,h3⟩ := hh x hx
  refine ⟨h1,h3,?_⟩
  rw [h2,Metric.eventually_nhds_iff]
  push Not
  constructor
  · intro h r hr
    obtain ⟨z,hz,hs,hlt⟩ := h r hr
    exact ⟨z,⟨hz,hs⟩,hlt⟩
  · intro h r hr
    obtain ⟨z,⟨hz,hs⟩,hlt⟩ := h r hr
    exact ⟨z,hz,hs,hlt⟩

/-- If the common Gaussian mass is below two, every point on the
reference support has density one and lies on such a graph. -/
public theorem HasIntegralGaussianBlowup.weak_graphs_of_mass_lt_two
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d) (hd : d < 2)
    {x : E} (hx : x ∈ (ν (-1)).support) : θ x = 1 ∧ HasWeakShrinkerGraphAt W θ x := by
  obtain ⟨O,_,_,hh⟩ := h.dense_weak_graphs
  obtain ⟨_,_,_,he,_,_,hθ,_,_,_,ht⟩ := h
  obtain ⟨n,hn,he'⟩ := (hθ x (he.symm ▸ hx)).1
  have hb := ((ht (-1) (by norm_num)).2.2.2.2.2 x hx).2
  have hlt : (n:ℝ) < 2 := by simpa [he'] using hb.trans_lt hd
  have hn2 : n < 2 := by exact_mod_cast hlt
  have h1 : θ x = 1 := by rw [he',show n = 1 by omega,Nat.cast_one]
  exact ⟨h1,(hh x hx).2.1.mp ((hh x hx).1 h1)⟩

end LeanGeometry.Ilmanen1995
