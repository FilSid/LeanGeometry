module

import LeanGeometry.Ilmanen1995.RegularZeroGraph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import Mathlib.Util.AssertNoSorry
import Mathlib.Tactic.Linarith

/-! # Exact open cuts with replacement disks avoiding the level -/

namespace LeanGeometryTests.IlmanenRegularZeroGraph

open LeanGeometry.Ilmanen1995 Set Topology TopologicalSpace
open scoped ContDiff Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [BoundarylessManifold I M]
    {w ε : ℝ}

example {g : M × ℝ → ℝ} (hε : 0 < ε) (hle : ε < w)
    (hg : ∀ x, ∀ t ∈ Ioo (-w) w, ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ g (x,t))
    (hd : ∀ x, ∀ t ∈ Ioo (-w) w, g (x,t) = 0 → 0 < deriv (fun s ↦ g (x,s)) t)
    (hends : ∀ x, g (x,-ε) < 0 ∧ 0 < g (x,ε)) :
    ∃ u : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ u ∧ (∀ x, |u x| < ε) ∧ (∀ x, g (x,u x) = 0) ∧
      ∀ x, ∀ t ∈ Ioo (-w) w, g (x,t) < 0 ↔ t < u x :=
  exists_smoothLevelGraph_of_deriv_pos_at_zero hε hle hg hd hends

variable {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
    [TopologicalSpace N] [ChartedSpace G N] [T2Space N] {J : ModelWithCorners ℝ F G}

-- A smooth map A sends the filled disks off the chosen zero level of ρ.
-- Derivative estimates are supplied only outside those disks. The error
-- estimate is used only at the two reference heights.
example [CompactSpace M] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (C : PartialDiffeomorph (I.prod 𝓘(ℝ)) J (M × ℝ) N ∞) (hw : 0 < w)
    (hsource : univ ×ˢ Ioo (-w) w ⊆ C.source) {f : N → ℝ} (hf : Continuous f)
    (hcoord : ∀ x, ∀ t ∈ Ioo (-w) w, f (C (x,t)) = t) :
    ∃ ε > 0, ε < w ∧ ∀ (ρ : P → ℝ) (hρ : ContMDiff 𝓘(ℝ,P) 𝓘(ℝ) ∞ ρ)
      (A : N → P) (hA : ContMDiff J 𝓘(ℝ,P) ∞ A) (disks : Set N),
      Disjoint (A '' disks) (ρ ⁻¹' {0}) →
      (∀ x, ∀ t ∈ Ioo (-w) w, C (x,t) ∉ disks →
        0 < deriv (fun s ↦ ρ (A (C (x,s)))) t) →
      (∀ x, ∀ t ∈ ({-ε,ε} : Set ℝ), |ρ (A (C (x,t))) - t| < ε) →
      (∀ y ∉ C '' (univ ×ˢ Ioo (-w) w), ρ (A y) < 0 ↔ f y < 0) →
      let U : Opens N := ⟨f ⁻¹' Iio 0,isOpen_Iio.preimage hf⟩
      let V : Opens N := ⟨(ρ ∘ A) ⁻¹' Iio 0,isOpen_Iio.preimage (hρ.comp hA).continuous⟩
      ∃ (Φ : Diffeomorph J J N N ∞) (Ψ : Diffeomorph J J U V ∞),
        (∀ x : U, (Ψ x).val = Φ x) ∧ (∀ y : V, (Ψ.symm y).val = Φ.symm y) ∧
        HasSupportedHomotopy Φ (C '' (univ ×ˢ Icc (-(w / 2)) (w / 2))) ∧
        (∀ y ∉ C '' (univ ×ˢ Icc (-(w / 2)) (w / 2)), Φ y = y ∧ Φ.symm y = y) ∧
        (∀ x, ρ (A (Φ (C (x,0)))) = 0) ∧
        (∀ y, ρ (A (Φ y)) < 0 ↔ f y < 0) ∧ (∀ y, f (Φ.symm y) < 0 ↔ ρ (A y) < 0) := by
  obtain ⟨δ,hδ,hle,h⟩ :=
    exists_supported_adjustment_of_deriv_pos_at_zero C hw hsource hcoord
  refine ⟨δ,hδ,hle,?_⟩
  intro ρ hρ A hA disks havoid hd herr hout U V
  have hp (x : M) (t : ℝ) (ht : t ∈ Ioo (-w) w) :
      ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ ((ρ ∘ A) ∘ C) (x,t) := by
    have hs := hsource (show (x,t) ∈ univ ×ˢ Ioo (-w) w from ⟨mem_univ _,ht⟩)
    exact ((hρ.comp hA) _).comp _ ((C.contMDiffOn _ hs).contMDiffAt (C.open_source.mem_nhds hs))
  have hends (x : M) : ρ (A (C (x,-δ))) < 0 ∧ 0 < ρ (A (C (x,δ))) := by
    constructor
    · linarith only [(abs_lt.mp (herr x (-δ) (by simp))).2]
    · linarith only [(abs_lt.mp (herr x δ (by simp))).1]
  obtain ⟨Φ,hhom,hfix,hzero,hforward,hback⟩ := h (ρ ∘ A) hp
    (fun x t ht hz ↦ hd x t ht (fun hy ↦ disjoint_left.mp havoid ⟨_,hy,rfl⟩ hz)) hends hout
  have hmatch (x : N) : x ∈ U ↔ Φ x ∈ V := (hforward x).symm
  exact ⟨Φ,Φ.subtype hmatch,Φ.subtype_apply_coe hmatch,Φ.subtype_symm_apply_coe hmatch,
    hhom,hfix,hzero,hforward,hback⟩

assert_no_sorry exists_smoothLevelGraph_of_deriv_pos_at_zero
assert_no_sorry exists_supported_adjustment_of_deriv_pos_at_zero
assert_no_sorry exists_diffeomorph_matching_sublevels_of_deriv_pos_at_zero

end LeanGeometryTests.IlmanenRegularZeroGraph
