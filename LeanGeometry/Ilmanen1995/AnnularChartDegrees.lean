module

public import LeanGeometry.Ilmanen1995.AnnularDegrees
public import LeanGeometry.Ilmanen1995.Theorem1Parametrization
import LeanGeometry.Ilmanen1995.BranchPointOrder
import LeanGeometry.Ilmanen1995.AnnularChartFibers

/-! # The degree of a filled chart from the density of its end

The punctured coordinate matches the entire material fibre for small
target radii. Thus the counted area limit fixes the chart degree. The
denominator-free shrinker equation gives a nonzero homogeneous first
term even at a branch point.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set Topology TauCeti
open scoped ContDiff ENNReal Manifold

local notation "IC" => 𝓘(ℝ, ℂ)
local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})

variable {X E : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ν : ℝ → Measure E} {Q : Set E}
    {f : X → E} {q : E} {r : ℝ}

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The parametrization has finite fibres also over the exceptional set. -/
public theorem IsBranchedShrinkerParametrization.finite_fiber
    (hf : IsBranchedShrinkerParametrization ν Q f) (y : E) : (f ⁻¹' {y}).Finite :=
  finite_fibers_of_proper_of_discrete hf.proper hf.isDiscrete_preimage
    (fun z hz ↦ (hf.regular_fiber z ⟨hf.range_eq ▸ hz.1,hz.2⟩).1) y

/-- The measured index of an annular end is the degree at its filled centre. -/
public theorem IsBranchedShrinkerParametrization.chart_index_of_annulus
    (hf : IsBranchedShrinkerParametrization ν Q f) (hq : q ∈ Q) (hr : 0 < r)
    {n : ℕ} {ψ : Fin n → 𝔻* → X}
    (he : ∀ j, IsOpenEmbedding (ψ j))
    (hrad : ∀ j z, ‖f (ψ j z)-q‖ = r*‖(z:ℂ)‖)
    (hd : Pairwise (fun i j ↦ Disjoint (range (ψ i)) (range (ψ j))))
    (hcov : f ⁻¹' (ball q r \ {q}) = ⋃ j, range (ψ j))
    (i : Fin n) {x : X} (hxq : f x = q) (hcl : x ∈ closure (range (ψ i)))
    {κ : ℕ} (hκ : Tendsto (fun s ↦
      ((μHE[2] : Measure E).withDensity (fun z ↦ (Nat.card ↥((f ∘ ψ i) ⁻¹' {z}) : ℝ≥0∞))).real
        (ball q s) / (Real.pi * s^2)) (𝓝[>] 0) (𝓝 (κ : ℝ))) :
    HasChartIndex f x κ := by
  have : T2Space X := hf.t2
  have : IsManifold IC ∞ X := hf.isManifold_complex
  have hdeg (e : OpenPartialHomeomorph X ℂ) (hx : x ∈ e.source) (m : ℕ) (c : ℝ)
      (h : HasRadialFirstTerm (fun z : ℂ ↦ f (e.symm (z + e x)) - f x) m c) : m + 1 = κ :=
    h.degree_eq_of_counted_density
      (annular_chart_fibers hf.proper hf.finite_fiber hr he hrad hd hcov i hxq hcl e hx) hκ
  obtain ⟨e,he',hx,hs,hc⟩ := hf.conformal x
  obtain ⟨m,c,hm⟩ := hasRadialFirstTerm_of_conformal_chart
    (show f x ∈ Q by rwa [hxq]) hf.isDiscrete_preimage e hx hs hc
  have hk := hdeg e hx m c hm
  refine ⟨⟨e,he',hx,m,c,hk,hm⟩,hdeg,?_⟩
  rw [← hk]
  exact (hm.isBranchPoint_iff (hf.smooth_complex.mdifferentiableAt (by simp)) he' hx).trans
    Nat.succ_lt_succ_iff.symm

end LeanGeometry.Ilmanen1995
