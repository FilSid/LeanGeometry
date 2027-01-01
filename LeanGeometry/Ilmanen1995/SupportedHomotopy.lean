module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Topology.UnitInterval

/-! # Homotopies of level adjustments with prescribed support

For the second deformation in Ilmanen (1995), p. 25, we need to keep
the homotopy inside a union of disjoint bands. The complement is fixed
pointwise, and points in a band stay inside the permitted set.
-/

namespace LeanGeometry.Ilmanen1995

open Set Function
open scoped ContDiff Manifold

variable {N : Type*} [TopologicalSpace N] {f g : N → N} {S T : Set N}

/-- A continuous deformation from the identity to `f` fixing the complement
of `S` and preserving `S` at every time. -/
@[expose] public def HasSupportedHomotopy (f : N → N) (S : Set N) : Prop :=
  ∃ H : unitInterval × N → N, Continuous H ∧ (∀ x, H (0, x) = x) ∧
    (∀ x, H (1, x) = f x) ∧ (∀ t, ∀ x ∉ S, H (t, x) = x) ∧
    ∀ t, ∀ x ∈ S, H (t, x) ∈ S

namespace HasSupportedHomotopy

public theorem id (S : Set N) : HasSupportedHomotopy _root_.id S :=
  ⟨Prod.snd, continuous_snd, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ hx ↦ hx⟩

public theorem mono (hf : HasSupportedHomotopy f S) (hst : S ⊆ T) :
    HasSupportedHomotopy f T := by
  obtain ⟨H, hc, h0, h1, hfix, hm⟩ := hf
  refine ⟨H, hc, h0, h1, fun t x hx ↦ hfix t x (mt (@hst x) hx), ?_⟩
  intro t x hx
  by_cases h : x ∈ S
  · exact hst (hm t x h)
  rwa [hfix _ _ h]

public theorem comp (hg : HasSupportedHomotopy g S) (hf : HasSupportedHomotopy f S) :
    HasSupportedHomotopy (g ∘ f) S := by
  obtain ⟨F, hc, h0, h1, hfix, hm⟩ := hf
  obtain ⟨G, hc', h0', h1', hfix', hm'⟩ := hg
  refine ⟨fun p ↦ G (p.1, F p), hc'.comp (continuous_fst.prodMk hc), ?_, ?_, ?_, ?_⟩
  · intro x
    simp only [h0, h0']
  · intro x
    simp only [h1, h1', comp_apply]
  · intro t x hx
    simp only [hfix _ _ hx, hfix' _ _ hx]
  · exact fun t x hx ↦ hm' _ _ (hm t x hx)

public theorem symm {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [ChartedSpace H N] {I : ModelWithCorners ℝ E H}
    {e : Diffeomorph I I N N ∞} (he : HasSupportedHomotopy e S) :
    HasSupportedHomotopy e.symm S := by
  obtain ⟨F, hc, h0, h1, hfix, hm⟩ := he
  have hfix' (x) (hx : x ∉ S) : e.symm x = x :=
    (congrArg e.symm ((h1 x).symm.trans (hfix 1 x hx))).symm.trans (e.symm_apply_apply x)
  refine ⟨fun p ↦ F (unitInterval.symm p.1, e.symm p.2),
    hc.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
      (e.symm.continuous.comp continuous_snd)), ?_, ?_, ?_, ?_⟩
  · intro x
    simp only [unitInterval.symm_zero, h1, e.apply_symm_apply]
  · intro x
    simp only [unitInterval.symm_one, h0]
  · intro t x hx
    simp only [hfix' x hx, hfix _ _ hx]
  · intro t x hx
    apply hm
    by_contra hn
    have h := (h1 _).symm.trans (hfix 1 _ hn)
    rw [e.apply_symm_apply] at h
    exact hn (h ▸ hx)

end HasSupportedHomotopy

end LeanGeometry.Ilmanen1995
