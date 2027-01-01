module

public import LeanGeometry.Ilmanen1995.SmoothOneManifoldCircles
import TauCeti.Geometry.Manifold.RegularValue.Level
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-! # Periodic traversals on compact regular surface levels

For Ilmanen (1995), Lemma 12. Keep the component in the original surface,
so the intended ray count can distinguish coincident immersed sheets.
-/

namespace LeanGeometry.Ilmanen1995

open Function Set
open scoped ContDiff Manifold
local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "IL" => 𝓘(ℝ, Fin 1 → ℝ)
local notation "J" => Ioc (0 : ℝ) (2 * Real.pi)

/-- The material set corresponding to one connected component of the level. -/
@[expose] public def levelComponent {M : Type*} [TopologicalSpace M] {f : M → ℝ} {s : ℝ}
    (c : ConnectedComponents {y // f y = s}) : Set M :=
  Subtype.val '' (ConnectedComponents.mk ⁻¹' {c})

/-- Any compact regular level on a smooth surface has finitely many components,
each traversed exactly once by a regular periodic curve. -/
public theorem exists_regular_level_traversal {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace Plane M] [IsManifold IP ∞ M] {f : M → ℝ} {s : ℝ}
    (hf : ContMDiff IP IR ∞ f) (hK : IsCompact {y | f y = s})
    (hreg : ∀ y, f y = s → mfderiv IP IR f y ≠ 0) :
    Finite (ConnectedComponents {y // f y = s}) ∧
      ∀ c : ConnectedComponents {y // f y = s}, ∃ γ : ℝ → M, ContMDiff IR IP ∞ γ ∧
        Periodic γ (2 * Real.pi) ∧ (∀ t, Injective (mfderiv IR IP γ t)) ∧
        BijOn γ J (levelComponent c) ∧ ∀ t, γ t ∈ levelComponent c := by
  have hv : TauCeti.IsRegularValue IP IR f s :=
    TauCeti.isRegularValue_iff.mpr fun x hx ↦
      TauCeti.isRegularPoint_iff_mvfderiv_ne_zero.mpr
        (TauCeti.mvfderiv_eq_zero_iff.not.mpr (hreg x hx))
  have hd : Module.finrank ℝ Plane - Module.finrank ℝ ℝ = 1 := by simp [Module.finrank_prod]
  have hs : ∀ x : M, f x = s → ContMDiffAt IP IR ∞ f x := fun x _ ↦ hf x
  let L := {x : M // f x = s}
  let _ : ChartedSpace (Fin 1 → ℝ) L :=
    TauCeti.regularLevelChartedSpace (fun x hx ↦ (hs x hx).of_le (by simp)) hv hd
  have : IsManifold IL ∞ L := TauCeti.isManifold_regularLevel (by simp) hs hv hd
  have : CompactSpace L := isCompact_iff_compactSpace.mp hK
  obtain ⟨hfin, g, hg⟩ := exists_smooth_periodic_immersions_of_compact_1d (L₀ := L)
  have he := TauCeti.isSmoothEmbedding_coe_regularLevel (by simp) hs hv hd
  refine ⟨hfin, fun c ↦ ?_⟩
  obtain ⟨hgs, hper, hdg, hinj, him⟩ := hg c
  let γ : ℝ → M := Subtype.val ∘ g c
  have him' : γ '' J = levelComponent c := by
    rw [levelComponent, ← him, image_image]
    rfl
  refine ⟨γ, he.contMDiff.comp hgs, fun t ↦ congrArg Subtype.val (hper t), ?_, ?_, ?_⟩
  · intro t
    unfold γ
    rw [mfderiv_comp t (he.contMDiff.mdifferentiableAt (by simp))
      (hgs.mdifferentiableAt (by simp))]
    have hg' : Injective (mfderiv IR IL (g c) t) := by
      let F : ℝ →L[ℝ] (Fin 1 → ℝ) := mfderiv IR IL (g c) t
      have hn : F.toLinearMap ≠ 0 := fun h0 ↦ hdg t (ContinuousLinearMap.ext (fun x ↦
        DFunLike.congr_fun h0 x))
      have hin := LinearMap.injective_of_ne_zero hn
      exact hin
    exact (he.isImmersion.mfderiv_injective (by simp) _).comp hg'
  · exact ⟨image_subset_iff.mp him'.le, fun _ ha _ hb h ↦ hinj ha hb (Subtype.ext h), him'.ge⟩
  · intro t
    rw [← him']
    obtain ⟨n, hn⟩ := existsUnique_sub_zsmul_mem_Ioc Real.two_pi_pos t 0
    rw [zero_add] at hn
    exact ⟨_, hn.1, congrArg Subtype.val ((hper.zsmul n).sub_eq t)⟩

end LeanGeometry.Ilmanen1995
