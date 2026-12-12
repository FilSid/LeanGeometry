module

public import LeanGeometry.GMT.QValued.DLSPlanarCollapseZero

/-! # DLS Proposition 3.22 in dimension one

A full multiplicity point of a noncollapsed minimizer would give a
nonzero centered homogeneous tangent. Even the zero subspace has
codimension one on the line, which rules out such a tangent.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open InnerProductSpace TopologicalSpace Set Filter Topology
attribute [local instance] matchingMetric

variable {n Q : ℕ} [NeZero n] [NeZero Q] {Ω : Opens (Source 1)}
  {f : Source 1 → Sym (Source n) Q}

/-- A centered minimizer which is nontrivial on every subinterval has no zeros. -/
theorem IsDLSCenteredMinimizer.no_line_zero (h : IsDLSCenteredMinimizer Ω f)
    {x : Source 1} (hx : x ∈ (Ω : Set (Source 1))) :
    f x ≠ Sym.replicate Q (0 : Source n) := by
  intro hz
  obtain ⟨α, _, hb⟩ := h.blowup hx hz
  obtain ⟨ρ, hρ⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
  obtain ⟨d, g, _, ht, hg⟩ := hb.2 ρ hρ
  have hc := dls_blowup_centered (ρ := ρ ∘ d) h.centered ht
  have hdim := hg.invariance_dim_lt hc ⊥ (by
    intro y z hz
    rw [show z = 0 from hz, add_zero])
  omega

/-- DLS Proposition 3.22 on an arbitrary connected open subset of the
line. For the continuous representative the full multiplicity set is
empty unless every sheet is the same harmonic function. -/
theorem dls_proposition_3_22_line (hΩ : IsPreconnected (Ω : Set (Source 1)))
    (hmin : IsDirMinimizing Ω f) (hc : ContinuousOn f Ω) :
    (∃ ζ : Source 1 → Source n, HarmonicOnNhd ζ (Ω : Set (Source 1)) ∧
      ∀ y ∈ (Ω : Set (Source 1)), f y = Sym.replicate Q (ζ y)) ∨
    dlsFullMultiplicity Ω f = ∅ := by
  rcases dls_full_multiplicity_reduction hΩ hmin hc with h | ⟨_, he, h⟩
  · exact .inl h
  right
  rw [he]
  exact Set.eq_empty_of_forall_notMem fun _ hy => h.no_line_zero hy.1 hy.2

end LeanGeometry.QValued
