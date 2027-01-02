module

import LeanGeometry.Ilmanen1995.RegularSphereComparison
import LeanGeometry.Ilmanen1995.NormalLiftVelocity
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import Mathlib.Util.AssertNoSorry

/-! # Comparing a regular sphere with a material lift defined only on an open set -/

namespace LeanGeometryTests.IlmanenRegularSphereComparison

open LeanGeometry.Ilmanen1995 Filter Function Set TopologicalSpace Topology
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

variable {N E : Type*} [TopologicalSpace N] [ChartedSpace Plane N] [T2Space N]
    [IsManifold IP ∞ N] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : N → E} {y : E} {a b u v : ℝ}

example
    (H : IsRegularRadiusWindow G y a b u v) (hG : ContMDiff IP 𝓘(ℝ, E) ∞ G)
    (hu : 0 ≤ u) :
    ∃ l h ζ ρ : ℝ, u < l ∧ l < h ∧ h < v ∧ 0 < ζ ∧ 0 < ρ ∧ ρ ≤ 1 / 2 ∧
      ∀ V : Opens N, G ⁻¹' {z | dist z y ∈ Icc u v} ⊆ (V : Set N) →
      ∀ F : N → E, ContMDiffOn IP 𝓘(ℝ, E) ∞ F V → (∀ z ∈ V, dist (F z) (G z) < ζ) →
      ∀ s ∈ Ioo l h,
        (∀ (γ : ℝ → N) (t : ℝ), ContMDiffAt IR IP ∞ γ t → γ t ∈ V →
          dist (F (γ t)) y = s →
          ‖deriv (F ∘ γ) t - deriv (G ∘ γ) t‖ ≤ (2 * ρ) * ‖deriv (G ∘ γ) t‖) →
        ∃ e : Diffeomorph IP IP N N ∞,
          HasSupportedHomotopy e {z | dist (G z) y ∈ Ioo u v} ∧
          (∀ z, dist (G z) y ∉ Ioo u v → e z = z ∧ e.symm z = z) ∧
          MapsTo e V V ∧ MapsTo e.symm V V ∧
          (∀ z ∈ V, dist (F (e z)) y < s ↔ dist (G z) y < s) ∧
          (∀ z ∈ V, dist (G (e.symm z)) y < s ↔ dist (F z) y < s) ∧
          (∀ z ∈ V, dist (F (e z)) y = s ↔ dist (G z) y = s) ∧
          (∀ z ∈ V, dist (G (e.symm z)) y = s ↔ dist (F z) y = s) :=
  H.exists_supported_sphere_comparison hG hu

example {τ : ℝ} (hτ : 0 < τ)
    (H : IsRegularRadiusWindow G y a b u v) (hG : ContMDiff IP 𝓘(ℝ, E) ∞ G)
    (hu : 0 ≤ u) :
    ∃ l h ζ ρ : ℝ, u < l ∧ l < h ∧ h < v ∧ 0 < ζ ∧ 0 < ρ ∧ ρ ≤ 1 / 2 ∧
      ∀ V : Opens N, G ⁻¹' {z | dist z y ∈ Icc u v} ⊆ (V : Set N) →
      ∀ F : N → E, ContMDiffOn IP 𝓘(ℝ, E) ∞ F V → (∀ z ∈ V, dist (F z) (G z) < ζ) →
      ∀ s ∈ Ioo l h,
        (∀ (γ : ℝ → N) (t : ℝ), ContMDiffAt IR IP ∞ γ t → γ t ∈ V →
          dist (F (γ t)) y = s →
          ‖deriv (F ∘ γ) t - deriv (G ∘ γ) t‖ ≤ (2 * ρ) * ‖deriv (G ∘ γ) t‖) →
        ∃ e : Diffeomorph IP IP N N ∞,
          HasSmallSupportedHomotopy e {z | dist (G z) y ∈ Ioo u v} G τ ∧
          (∀ z, dist (G z) y ∉ Ioo u v → e z = z ∧ e.symm z = z) ∧
          MapsTo e V V ∧ MapsTo e.symm V V ∧
          (∀ z ∈ V, dist (F (e z)) y < s ↔ dist (G z) y < s) ∧
          (∀ z ∈ V, dist (G (e.symm z)) y < s ↔ dist (F z) y < s) ∧
          (∀ z ∈ V, dist (F (e z)) y = s ↔ dist (G z) y = s) ∧
          (∀ z ∈ V, dist (G (e.symm z)) y = s ↔ dist (F z) y = s) :=
  H.exists_small_supported_sphere_comparison hG hu hτ

variable {M ι : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [FiniteDimensional ℝ E]

-- No extension of the material lift and no estimate on the replacement disk
-- velocities are needed. Restrict the adjustment back to the original open set.
example (H : IsRegularRadiusWindow G y a b u v) (hG : ContMDiff IP 𝓘(ℝ, E) ∞ G)
    (hu : 0 ≤ u) :
    ∃ l h ζ ρ : ℝ, u < l ∧ l < h ∧ h < v ∧ 0 < ζ ∧ 0 < ρ ∧
      ∀ V : Opens N, G ⁻¹' {z | dist z y ∈ Icc u v} ⊆ (V : Set N) →
      ∀ X : ProperImmersedSurfaceSlice M E, ContMDiff IP 𝓘(ℝ, E) ∞ X.position →
      ∀ Φ : V → M, ContMDiff IP IP ∞ Φ → (∀ z : V, dist (X.position (Φ z)) (G z) < ζ) →
      ∀ s ∈ Ioo l h, ∀ D : ι → Set V,
        (∀ i, ∀ z ∈ D i, dist (X.position (Φ z)) y ≠ s) →
        (∀ z ∉ ⋃ i, D i, ∃ A : E → E, DifferentiableAt ℝ A (X.position (Φ z)) ∧
          A ∘ X.position ∘ Φ =ᶠ[𝓝 z] G ∘ Subtype.val ∧
          ‖fderiv ℝ A (X.position (Φ z)) - (X.tangentPlane (Φ z)).val‖ ≤ ρ) →
        ∃ e : Diffeomorph IP IP V V ∞,
          (∀ z : V, dist (G z) y ∉ Ioo u v → e z = z ∧ e.symm z = z) ∧
          (∀ z : V, dist (X.position (Φ (e z))) y < s ↔ dist (G z) y < s) ∧
          (∀ z : V, dist (X.position (Φ (e z))) y = s ↔ dist (G z) y = s) := by
  classical
  obtain ⟨l, h, ζ, ρ, hl, hlh, hh, hζ, hρ, hhalf, hmatch⟩ :=
    H.exists_regular_sphere_comparison hG hu
  refine ⟨l, h, ζ, ρ, hl, hlh, hh, hζ, hρ, ?_⟩
  intro V hV X hX Φ hΦ hclose s hs D hD hlift
  let F := (Subtype.val : V → N).extend (X.position ∘ Φ) G
  have he : F ∘ (Subtype.val : V → N) = X.position ∘ Φ :=
    Function.extend_comp Subtype.val_injective _ _
  have hF (x : V) : F x = X.position (Φ x) := congrFun he x
  have hsm : ContMDiffOn IP 𝓘(ℝ, E) ∞ F V := by
    intro z hz
    apply ContMDiffAt.contMDiffWithinAt
    apply (contMDiffAt_subtype_iff (U := V) (x := ⟨z, hz⟩) (f := F)).mp
    change ContMDiffAt IP 𝓘(ℝ, E) ∞ (F ∘ (Subtype.val : V → N)) _
    rw [he]
    exact (hX.comp hΦ) _
  have hc (z) (hz : z ∈ V) : dist (F z) (G z) < ζ := by
    rw [show F z = X.position (Φ ⟨z, hz⟩) from hF ⟨z, hz⟩]
    exact hclose ⟨z, hz⟩
  obtain ⟨e, hfix, hm, hm', hlt, _, heq, _⟩ := hmatch V hV F hsm hc s hs (by
    intro γ t hγ ht hlevel
    let c : ℝ → V := fun q ↦ if hq : γ q ∈ V then ⟨γ q, hq⟩ else ⟨γ t, ht⟩
    have hcγ : Subtype.val ∘ c =ᶠ[𝓝 t] γ := by
      filter_upwards [hγ.continuousAt.preimage_mem_nhds (V.isOpen.mem_nhds ht)] with q hq
      change γ q ∈ V at hq
      simp [c, hq]
    have hcs : ContMDiffAt IR IP ∞ c t :=
      (ContMDiffAt.subtypeVal_comp_iff V c t).mp (hγ.congr_of_eventuallyEq hcγ)
    have hFc : X.position ∘ Φ ∘ c =ᶠ[𝓝 t] F ∘ γ :=
      (hcγ.mono fun q hq ↦ (hF (c q)).symm.trans (congrArg F hq))
    have hoff : c t ∉ ⋃ i, D i := by
      intro h
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact hD i _ hi (by rw [show X.position (Φ (c t)) = F (γ t) from hFc.eq_of_nhds, hlevel])
    obtain ⟨A, hA, hlocal, hder⟩ := hlift _ hoff
    have hproj : A ∘ X.position ∘ Φ ∘ c =ᶠ[𝓝 t] G ∘ γ :=
      (hlocal.comp_tendsto hcs.continuousAt).trans (hcγ.mono fun _ hq ↦ congrArg G hq)
    rw [← hFc.deriv_eq]
    exact (velocity_error_of_retraction X hX ((hΦ _).comp t hcs) hA hproj hder hρ.le hhalf).2)
  have hiff (z) : z ∈ V ↔ e z ∈ V := ⟨fun hz ↦ hm hz, fun hz ↦ by
    simpa using hm' hz⟩
  refine ⟨e.subtype hiff, ?_, ?_, ?_⟩
  · intro z hz
    simp only [Subtype.ext_iff, Diffeomorph.subtype_apply_coe, Diffeomorph.subtype_symm_apply_coe]
    exact hfix z hz
  · intro z
    rw [← hF, Diffeomorph.subtype_apply_coe]
    exact hlt z z.property
  · intro z
    rw [← hF, Diffeomorph.subtype_apply_coe]
    exact heq z z.property

assert_no_sorry IsRegularRadiusWindow.exists_small_supported_sphere_comparison
assert_no_sorry IsRegularRadiusWindow.exists_supported_sphere_comparison
assert_no_sorry IsRegularRadiusWindow.exists_regular_sphere_comparison

end LeanGeometryTests.IlmanenRegularSphereComparison
