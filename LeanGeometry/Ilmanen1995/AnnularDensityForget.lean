module

public import LeanGeometry.Ilmanen1995.AnnularDensityAt
public import LeanGeometry.Ilmanen1995.Theorem1Parametrization

/-! # The annular mass and the total index -/

namespace LeanGeometry.Ilmanen1995

open MeasureTheory Metric Set Topology Filter

variable {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {f : X → E} {q : E} {r : ℝ}

/-- Retaining the same annuli and only forgetting the limiting indices. -/
public theorem HasAnnularDensityAt.mass (h : HasAnnularDensityAt μ f q r) :
    HasAnnularMassAt μ f q r := by
  obtain ⟨n,ψ,hn,he,hr,hp,hc,hK,hm,hs,_⟩ := h
  exact ⟨n,ψ,hn,he,hr,hp,hc,hK,hm,hs⟩

/-- In particular the geometric density is an integer at least as
large as the number of material ends. -/
public theorem HasAnnularDensityAt.integral_density (h : HasAnnularDensityAt μ f q r) :
    ∃ k : ℕ, 0 < k ∧ Tendsto (fun s ↦ μ.real (ball q s) / (Real.pi * s^2))
      (𝓝[>] 0) (𝓝 (k : ℝ)) := by
  obtain ⟨n,_,hn,_,_,_,_,_,_,_,κ,hκ,_,hd⟩ := h
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  exact ⟨∑ i, κ i,Finset.sum_pos (fun i _ ↦ hκ i) Finset.univ_nonempty,hd⟩

end LeanGeometry.Ilmanen1995
