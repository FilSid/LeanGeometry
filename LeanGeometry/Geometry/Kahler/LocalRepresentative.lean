module

public import LeanGeometry.Geometry.Kahler.MixedSupport
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Smooth localization of a potential

A representative is smooth only on the open set of the test.
Localize it near the support before using global mixed Stokes.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Set Filter
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- Extend a function smooth in each chart over U to a smooth function
on the whole manifold with the same germ along a given compact subset. -/
theorem exists_smooth_localization {U K : Set X} (hU : IsOpen U) (hK : IsCompact K)
    (hs : K ⊆ U) (f : X → ℝ)
    (hf : ∀ (e : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ U →
      ContDiffAt ℝ ∞ (f ∘ e.val.symm) z) :
    ∃ g : FunR, HasCompactSupport g ∧ ∀ x ∈ K, (g : X → ℝ) =ᶠ[𝓝 x] f := by
  let : IsManifold 𝓘(ℝ, V) ∞ X := real_smooth_manifold
  have := ChartedSpace.locallyCompactSpace V X
  obtain ⟨L,hL,hKL,hLU⟩ := exists_compact_between hK hU hs
  obtain ⟨D,hD,hLD,hDU⟩ := exists_compact_between hL hU hLU
  obtain ⟨ρ,hzero,hone,_⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, V)
    (n := ⊤) isOpen_interior.isClosed_compl hL.isClosed
    (show Disjoint (interior D)ᶜ L from disjoint_compl_left.mono_right hLD)
  let g (x : X) := ρ x * f x
  have hz (x : X) (hx : x ∉ D) : g x = 0 := by
    unfold g
    rw [show ρ x = 0 from hzero (fun h ↦ hx (interior_subset h)),zero_mul]
  have hg : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ g := by
    intro x
    by_cases hx : x ∈ D
    · have hc : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ f x := by
        rw [contMDiffAt_iff_source, ModelWithCorners.range_eq_univ,
          contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt]
        let e := achart V x
        have he : x ∈ e.val.source := mem_chart_source _ _
        exact hf e (e.val x) (e.val.map_source he) (by
          rw [e.val.left_inv he]
          exact hDU hx)
      exact (ρ.contMDiff x).mul hc
    apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hD.isClosed.isOpen_compl.eventually_mem hx] with y hy using hz y hy
  refine ⟨⟨g,hg⟩,HasCompactSupport.intro' hD hD.isClosed hz,fun x hx ↦ ?_⟩
  filter_upwards [isOpen_interior.mem_nhds (hKL hx)] with y hy
  change ρ y * f y = f y
  rw [show ρ y = 1 from hone (interior_subset hy),one_mul]

end LeanGeometry.Kahler
