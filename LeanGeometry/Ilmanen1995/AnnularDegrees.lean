module

public import LeanGeometry.Ilmanen1995.CountedBranchIndex
public import LeanGeometry.Ilmanen1995.AnnularDensityAt

/-! # Geometric indices and first terms at the actual filled points

The same punctured charts give the counted measures and their limiting
indices. A filled point is a branch point precisely when its index is
greater than one. The homogeneous leading term has degree equal to that
index, independently of the chosen conformal coordinate.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set Topology TauCeti
open scoped ContDiff ENNReal Manifold

local notation "IC" => 𝓘(ℝ, ℂ)
local notation "Plane" => ℝ × ℝ
local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})

variable {X E : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {f : X → E} {q : E} {r : ℝ}

/-- A geometric index at one point with an actual conformal leading
term and the same degree in every chart with such a term. -/
@[expose] public def HasChartIndex (f : X → E) (x : X) (k : ℕ) : Prop :=
  (∃ e ∈ IsManifold.maximalAtlas IC ∞ X, x ∈ e.source ∧
    ∃ (n : ℕ) (c : ℝ), n + 1 = k ∧
      HasRadialFirstTerm (fun z : ℂ ↦ f (e.symm (z + e x)) - f x) n c) ∧
  (∀ (e : OpenPartialHomeomorph X ℂ), x ∈ e.source → ∀ (n : ℕ) (c : ℝ),
    HasRadialFirstTerm (fun z : ℂ ↦ f (e.symm (z + e x)) - f x) n c → n + 1 = k) ∧
  (letI : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
   IsBranchPoint f x ↔ 1 < k)

omit [MeasurableSpace E] [BorelSpace E] in
/-- The geometric index at a point is uniquely determined. -/
public theorem HasChartIndex.unique {x : X} {j k : ℕ}
    (hj : HasChartIndex f x j) (hk : HasChartIndex f x k) : j = k := by
  obtain ⟨e,_,hx,n,c,rfl,h⟩ := hj.1
  exact hk.2.1 e hx n c h

/-- Each annulus belongs to exactly one point of the filled fibre, and
its contribution to the density is its chart degree. -/
@[expose] public def HasAnnularDegreesAt
    (μ : Measure E) (f : X → E) (q : E) (r : ℝ) : Prop :=
  ∃ (n : ℕ) (ψ : Fin n → 𝔻* → X), 0 < n ∧
    (∀ i, IsOpenEmbedding (ψ i)) ∧
    (∀ i z, ‖f (ψ i z) - q‖ = r * ‖(z : ℂ)‖) ∧
    Pairwise (fun i j ↦ Disjoint (range (ψ i)) (range (ψ j))) ∧
    f ⁻¹' (ball q r \ {q}) = ⋃ i, range (ψ i) ∧
    (∀ i, ∀ K : Set E, IsCompact K → K ⊆ ball q r \ {q} →
      IsCompact ((f ∘ ψ i) ⁻¹' K)) ∧
    (∀ i, Measurable (fun z ↦
      (Nat.card ↥((f ∘ ψ i) ⁻¹' {z}) : ℝ≥0∞))) ∧
    μ.restrict (ball q r \ {q}) =
      ∑ i, (μHE[2] : Measure E).withDensity
        (fun z ↦ (Nat.card ↥((f ∘ ψ i) ⁻¹' {z}) : ℝ≥0∞)) ∧
    ∃ κ : Fin n → ℕ, (∀ i, 0 < κ i) ∧
      (∀ i, Tendsto (fun s ↦
        ((μHE[2] : Measure E).withDensity
          (fun z ↦ (Nat.card ↥((f ∘ ψ i) ⁻¹' {z}) : ℝ≥0∞))).real (ball q s) /
          (Real.pi * s^2)) (𝓝[>] 0) (𝓝 (κ i : ℝ))) ∧
      Tendsto (fun s ↦ μ.real (ball q s) / (Real.pi * s^2))
        (𝓝[>] 0) (𝓝 ((∑ i, κ i : ℕ) : ℝ)) ∧
      ∃ x : Fin n ≃ ↥(f ⁻¹' {q}), ∀ i, (x i).val ∈ closure (range (ψ i)) ∧
        HasChartIndex f (x i).val (κ i)

/-- Forgetting the first terms retains the same annular density data. -/
public theorem HasAnnularDegreesAt.density (h : HasAnnularDegreesAt μ f q r) :
    HasAnnularDensityAt μ f q r := by
  obtain ⟨n,ψ,hn,he,hr,hp,hc,hK,hm,hs,κ,hκ,hl,hL,_⟩ := h
  exact ⟨n,ψ,hn,he,hr,hp,hc,hK,hm,hs,κ,hκ,hl,hL⟩

/-- At a concentration point count the full finite fibre, weighting
each point by the first nonzero degree of its own conformal chart. -/
public theorem HasAnnularDegreesAt.fiber_density (h : HasAnnularDegreesAt μ f q r) :
    (f ⁻¹' {q}).Finite ∧ ∃ k : ↥(f ⁻¹' {q}) → ℕ,
      (∀ x, HasChartIndex f x.val (k x)) ∧
      Tendsto (fun s ↦ μ.real (ball q s) / (Real.pi * s^2)) (𝓝[>] 0)
        (𝓝 ((∑ᶠ x, k x : ℕ) : ℝ)) := by
  obtain ⟨n,_,_,_,_,_,_,_,_,_,κ,_,_,hd,w,hw⟩ := h
  let _ : Fintype ↥(f ⁻¹' {q}) := Fintype.ofEquiv _ w
  let k := κ ∘ w.symm
  refine ⟨Set.toFinite _,k,fun x ↦ ?_,?_⟩
  · simpa [k] using (hw (w.symm x)).2
  · rw [finsum_eq_sum_of_fintype,← w.sum_comp k]
    simpa [k] using hd

end LeanGeometry.Ilmanen1995
