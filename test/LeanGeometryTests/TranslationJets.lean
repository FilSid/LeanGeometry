module

import LeanGeometry.Analysis.PDE.TranslationJets
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry
open Set Filter
open scoped ContDiff Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ}
local notation "J" => Icc (0 : ℝ) T

assert_no_sorry LeanGeometry.spatial_jets_of_translations

example [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {U : Set E} {u : E × ℝ → F}
    (h : ∀ x ∈ U, ∃ G : E → C(↥J, F), ContDiffAt ℝ ∞ G 0 ∧
      ∀ᶠ a in 𝓝 0, ∀ t : ↥J, G a t = u (x + a, t.val)) :
    (∀ p ∈ U ×ˢ J, ContDiffAt ℝ ∞ (fun y ↦ u (y, p.2)) p.1) ∧
      ∀ k, ContinuousOn (fun p : E × ℝ ↦ iteratedFDeriv ℝ k (fun y ↦ u (y, p.2)) p.1)
        (U ×ˢ J) :=
  spatial_jets_of_translations h

-- A Banach-space lift giving actual shifts on compact subcylinders.
example [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {U : Set E} {u : E × ℝ → F}
    (h : ∀ x ∈ U, ∃ (K : Set E) (_ : IsCompact K), x ∈ K ∧
      ∃ (G : E → Z) (L : Z →L[ℝ] C(↥K × ↥J, F)), ContDiffAt ℝ ∞ G 0 ∧
        ∀ᶠ a in 𝓝 0, ∀ p : ↥K × ↥J, L (G a) p = u (p.1.val + a, p.2.val)) :
    (∀ p ∈ U ×ˢ J, ContDiffAt ℝ ∞ (fun y ↦ u (y, p.2)) p.1) ∧
      ∀ k, ContinuousOn (fun p : E × ℝ ↦ iteratedFDeriv ℝ k (fun y ↦ u (y, p.2)) p.1)
        (U ×ˢ J) := by
  apply spatial_jets_of_translations
  intro x hx
  obtain ⟨K, hk, hxk, G, L, hg, he⟩ := h x hx
  let : CompactSpace ↥K := isCompact_iff_compactSpace.mp hk
  let b : C(↥J, ↥K × ↥J) := ⟨fun t ↦ (⟨x, hxk⟩, t), continuous_const.prodMk continuous_id⟩
  let A := ContinuousMap.compCLM ℝ (M := F) b
  refine ⟨A ∘ (L ∘ G), A.contDiff.contDiffAt.comp 0 (L.contDiff.contDiffAt.comp 0 hg), ?_⟩
  exact he.mono fun _ ha t ↦ ha (b t)

variable {Z Y : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

open scoped NNReal

assert_no_sorry LeanGeometry.spatial_jets_of_implicit_translations

example [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {U : Set E} {u : E × ℝ → F} (D : Z ≃L[ℝ] Y)
    (h : ∀ x ∈ U, ∃ (g : E → Z) (Φ : E × Z → Y) (L : Z →L[ℝ] C(↥J, F)) (ρ : ℝ≥0),
      ContinuousAt g 0 ∧ ContDiffAt ℝ ∞ Φ (0, g 0) ∧ ρ < 1 ∧
      (∀ z, ‖D.symm (fderiv ℝ Φ (0, g 0) (0, z)) - z‖ ≤ ρ * ‖z‖) ∧
      ∀ᶠ a in 𝓝 0, Φ (a, g a) = Φ (0, g 0) ∧ ∀ t : ↥J, L (g a) t = u (x + a, t.val)) :
    (∀ p ∈ U ×ˢ J, ContDiffAt ℝ ∞ (fun y ↦ u (y, p.2)) p.1) ∧
      ∀ k, ContinuousOn (fun p : E × ℝ ↦ iteratedFDeriv ℝ k (fun y ↦ u (y, p.2)) p.1)
        (U ×ˢ J) :=
  spatial_jets_of_implicit_translations D h

end LeanGeometry
