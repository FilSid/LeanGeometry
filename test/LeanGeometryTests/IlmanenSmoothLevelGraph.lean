module

import LeanGeometry.Ilmanen1995.SmoothLevelGraph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import Mathlib.Util.AssertNoSorry

/-! # Smooth level graphs and exact open-sublevel comparison -/

namespace LeanGeometryTests.IlmanenSmoothLevelGraph

open LeanGeometry.Ilmanen1995 Set Topology TopologicalSpace
open scoped ContDiff Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [BoundarylessManifold I M]
    {w ε : ℝ}

example {g : M × ℝ → ℝ} (hε : 0 < ε) (hle : ε < w)
    (hg : ∀ x, ∀ t ∈ Ioo (-w) w, ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ g (x,t))
    (hd : ∀ x, ∀ t ∈ Ioo (-w) w, 0 < deriv (fun s ↦ g (x,s)) t)
    (herr : ∀ x, ∀ t ∈ Ioo (-w) w, |g (x,t) - t| < ε) :
    ∃ u : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ u ∧ (∀ x, |u x| < ε) ∧ (∀ x, g (x,u x) = 0) ∧
      ∀ x, ∀ t ∈ Ioo (-w) w, g (x,t) < 0 ↔ t < u x :=
  exists_smoothLevelGraph hε hle hg hd herr

example (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [BoundarylessManifold I M]
    (hw : 0 < w) :
    ∃ ε > 0, ∀ g : M × ℝ → ℝ,
      (∀ x, ∀ t ∈ Ioo (-w) w, ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ g (x,t)) →
      (∀ x, ∀ t ∈ Ioo (-w) w, 0 < deriv (fun s ↦ g (x,s)) t) →
      (∀ x, ∀ t ∈ Ioo (-w) w, |g (x,t) - t| < ε) →
      ∃ e : Diffeomorph (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (M × ℝ) (M × ℝ) ∞,
        (∀ x t, w / 2 ≤ |t| → e (x,t) = (x,t) ∧ e.symm (x,t) = (x,t)) ∧
        (∀ x, g (e (x,0)) = 0) ∧
        ∀ x, ∀ t ∈ Ioo (-w) w, ((e (x,t)).2 ∈ Ioo (-w) w) ∧
          (g (e (x,t)) < 0 ↔ t < 0) ∧ ((e.symm (x,t)).2 < 0 ↔ g (x,t) < 0) :=
  exists_smoothLevelAdjustment I hw

variable {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
    [TopologicalSpace N] [ChartedSpace G N] [T2Space N] {J : ModelWithCorners ℝ F G}

-- Restrict the ambient adjustment to the two actual open sublevels. No graph
-- of roots or diffeomorphism is assumed in the input.
example [CompactSpace M] (C : PartialDiffeomorph (I.prod 𝓘(ℝ)) J (M × ℝ) N ∞) (hw : 0 < w)
    (hsource : univ ×ˢ Ioo (-w) w ⊆ C.source) {f : N → ℝ} (hf : Continuous f)
    (hcoord : ∀ x, ∀ t ∈ Ioo (-w) w, f (C (x,t)) = t) :
    ∃ ε > 0, ∀ (g : N → ℝ) (hg : ContMDiff J 𝓘(ℝ) ∞ g),
      (∀ x, ∀ t ∈ Ioo (-w) w, 0 < deriv (fun s ↦ g (C (x,s))) t) →
      (∀ x, ∀ t ∈ Ioo (-w) w, |g (C (x,t)) - t| < ε) →
      (∀ y ∉ C '' (univ ×ˢ Ioo (-w) w), g y < 0 ↔ f y < 0) →
      let U : Opens N := ⟨f ⁻¹' Iio 0,isOpen_Iio.preimage hf⟩
      let V : Opens N := ⟨g ⁻¹' Iio 0,isOpen_Iio.preimage hg.continuous⟩
      ∃ (Φ : Diffeomorph J J N N ∞) (Ψ : Diffeomorph J J U V ∞),
        (∀ x : U, (Ψ x).val = Φ x) ∧ (∀ y : V, (Ψ.symm y).val = Φ.symm y) ∧
        (∀ y ∉ C '' (univ ×ˢ Icc (-(w / 2)) (w / 2)), Φ y = y ∧ Φ.symm y = y) ∧
        (∀ x, g (Φ (C (x,0))) = 0) ∧ (∀ y, f (Φ.symm y) < 0 ↔ g y < 0) := by
  obtain ⟨δ,hδ,h⟩ := exists_diffeomorph_matching_sublevels C hw hsource hcoord
  refine ⟨δ,hδ,?_⟩
  intro g hg hd herr hout U V
  have hp (x : M) (t : ℝ) (ht : t ∈ Ioo (-w) w) :
      ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (g ∘ C) (x,t) := by
    have hs := hsource (show (x,t) ∈ univ ×ˢ Ioo (-w) w from ⟨mem_univ _,ht⟩)
    exact (hg _).comp _ ((C.contMDiffOn _ hs).contMDiffAt (C.open_source.mem_nhds hs))
  obtain ⟨Φ,hfix,hzero,hforward,hback⟩ := h g hp hd herr hout
  have hmatch (x : N) : x ∈ U ↔ Φ x ∈ V := (hforward x).symm
  exact ⟨Φ,Φ.subtype hmatch,Φ.subtype_apply_coe hmatch,Φ.subtype_symm_apply_coe hmatch,
    hfix,hzero,hback⟩

assert_no_sorry exists_smoothLevelGraph
assert_no_sorry exists_smoothLevelAdjustment
assert_no_sorry exists_diffeomorph_matching_sublevels

end LeanGeometryTests.IlmanenSmoothLevelGraph
