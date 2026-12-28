module

public import LeanGeometry.Geometry.Kahler.RicciContraction
import LeanGeometry.Geometry.Kahler.Stokes
import LeanGeometry.Geometry.Kahler.Pluriharmonic

/-! # Constant scalar curvature on the compact shrinking factor

The trace of the soliton equation forces the complex Laplacian to be
constant. Its values at extrema give zero. Stokes then annihilates the
exact primitive form, including in complex dimension zero.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Set Filter
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯} {a c : ℝ}

/-- On a compact Kähler manifold the soliton form equation with constant
scalar curvature implies the Einstein equation at the same scale and a
constant potential on each component. No Ricci sign is needed. -/
theorem einstein_of_constant_scalar (hw : IsKahler w)
    (he : ricciForm w hw + ddC n X f = a • w) (hc : ∀ x, scalarCurvature w hw x = c) :
    ricciForm w hw = a • w ∧ ∀ x, ∃ b : ℝ, ∀ y ∈ connectedComponent x, f y = b := by
  have ht (x : X) : complexLaplacian hw f x = a * n - c := by
    have h := congrArg (metricTrace hw) he
    rw [map_add, map_smul] at h
    have hx : scalarCurvature w hw x + complexLaplacian hw f x = a * metricTrace hw w x :=
      congrArg (fun u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯ ↦ u x) h
    rw [hc x, metricTrace_self hw x] at hx
    exact eq_sub_of_add_eq' hx
  have hzero : metricTrace hw (ddC n X f) = 0 := by
    refine ContMDiffMap.ext fun x ↦ ?_
    obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMaxOn ⟨x, mem_univ x⟩
      f.contMDiff.continuous.continuousOn
    obtain ⟨q, _, hq⟩ := isCompact_univ.exists_isMinOn ⟨x, mem_univ x⟩
      f.contMDiff.continuous.continuousOn
    have hu := (complexLaplacian_maximum hw f (hp.isLocalMax univ_mem)).2
    have hl := complexLaplacian_minimum hw f (hq.isLocalMin univ_mem)
    rw [ht] at hu hl
    exact (ht x).trans (le_antisymm hu hl)
  have hd := exact_primitive_eq_zero hw (isExactForm_ddC f) hzero
  rw [hd, add_zero] at he
  exact ⟨he, constant_on_component_of_ddC_zero f hd⟩

end LeanGeometry.Kahler
