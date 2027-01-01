module

public import LeanGeometry.Ilmanen1995.SmoothAnnularBand
public import LeanGeometry.Ilmanen1995.UnitSheetWinding
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Radial coordinates and the actual atlas tangent planes

Ilmanen (1995), Lemma 12, pp. 26–27.
-/

namespace LeanGeometry.Ilmanen1995.EmbeddedShrinkerChartAtlas

open Filter Function Set Topology TopologicalSpace
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "J" => Ioc (0 : ℝ) (2 * Real.pi)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : EmbeddedShrinkerChartAtlas E) {q : E} {R : ℝ}

/-- A connected open material band with compact interior bands and
strict radial transversality has a single smooth periodic chart. -/
public theorem exists_polar_coordinates {b₀ : ℝ} (U : Opens A.manifold)
    (hconn : IsConnected (U : Set A.manifold))
    (hr : ∀ x : U, ‖A.immersion x - q‖ ∈ Ioo b₀ R)
    (hc : ∀ c d : ℝ, b₀ < c → d < R → IsCompact {x : U | ‖A.immersion x - q‖ ∈ Icc c d})
    (hn : ∀ x : U, A.annularNormalHeight q x < ‖A.immersion x - q‖) :
    ∃ g : Plane → U, ContMDiffOn IP IP ∞ (Subtype.val ∘ g) (Ioo b₀ R ×ˢ univ) ∧
      (∀ p ∈ Ioo b₀ R ×ˢ univ, Injective (mfderiv IP IP (Subtype.val ∘ g) p)) ∧
      (∀ p ∈ Ioo b₀ R ×ˢ univ, ‖A.immersion (g p) - q‖ = p.1) ∧
      (∀ s, Periodic (fun t ↦ g (s,t)) (2 * Real.pi)) ∧
      BijOn g (Ioo b₀ R ×ˢ J) univ := by
  let f (x : U) := ‖A.immersion x - q‖
  have hU : ContMDiff IP IP ∞ (Subtype.val : U → A.manifold) := contMDiff_subtype_val
  have hf : ContMDiff IP IR ∞ f := by
    intro x
    have h0 : A.immersion x - q ≠ 0 := norm_pos_iff.mp
      ((norm_nonneg _).trans_lt (hn x))
    exact (contDiffAt_norm ℝ h0).contMDiffAt.comp x
      (((A.contMDiff_immersion.comp hU).sub contMDiff_const) x)
  have hreg (x : U) : mfderiv IP IR f x ≠ 0 := by
    intro hz
    let F : ℝ → ℝ := fun s ↦ s^2 / 2
    have hF : ContDiff ℝ ∞ F := (contDiff_id.pow 2).div_const 2
    have hsq : ContMDiff IP IR ∞ (atlasRadialSq A q) :=
      ((contDiff_norm_sq ℝ).div_const 2).contMDiff.comp
        (A.contMDiff_immersion.sub contMDiff_const)
    have hh := mfderiv_comp x (hF.contMDiff.mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp))
    rw [hz, ContinuousLinearMap.comp_zero] at hh
    change mfderiv IP IR (atlasRadialSq A q ∘ Subtype.val) x = 0 at hh
    rw [mfderiv_comp x (hsq.mdifferentiableAt (by simp)) (hU.mdifferentiableAt (by simp)),
      TauCeti.Manifold.mfderiv_subtype_val] at hh
    apply A.radialSq_regular_of_normal_height x (hn x)
    ext v
    obtain ⟨w,rfl⟩ := (TauCeti.Manifold.tangentSpaceOpenEquiv (I := IP) x).surjective v
    exact DFunLike.congr_fun hh w
  let : ConnectedSpace U := isConnected_iff_connectedSpace.mp hconn
  obtain ⟨g,hg,hi,hlev,hper,hbij⟩ := exists_smooth_annular_band hf hreg hr hc
  refine ⟨g, hU.comp_contMDiffOn hg, ?_, hlev, hper, hbij⟩
  intro p hp
  have hd := hg.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp)
  rw [mfderiv_comp p (hU.mdifferentiableAt (by simp)) (hd.mdifferentiableAt (by simp))]
  exact (TauCeti.Manifold.mfderiv_subtype_val_injective (I := IP) (g p)).comp (hi p hp)

/-- The tangent plane of a full-rank parametrization into the material
surface is exactly that sheet's ambient tangent plane. -/
public theorem polar_tangent {g : Plane → A.manifold} {p : Plane}
    (hg : ContMDiffAt IP IP ∞ g p) (hi : Injective (mfderiv IP IP g p)) :
    Injective (fderiv ℝ (A.immersion ∘ g) p) ∧
      (fderiv ℝ (A.immersion ∘ g) p).rangeᗮ = TauCeti.normalSubspace IP A.immersion (g p) := by
  have he := mfderiv_comp p (A.contMDiff_immersion.mdifferentiableAt (by simp))
    (hg.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at he
  let L : Plane →L[ℝ] Plane := mfderiv IP IP g p
  let H : Plane →L[ℝ] E := mfderiv IP 𝓘(ℝ, E) A.immersion (g p)
  change fderiv ℝ (A.immersion ∘ g) p = H.comp L at he
  rw [he]
  refine ⟨(A.injective_mfderiv_immersion _).comp hi, ?_⟩
  have hs : Surjective L := LinearMap.injective_iff_surjective.mp
    (show Injective L.toLinearMap from hi)
  have hr : (H.comp L).range = H.range := by
    ext x
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨L v, rfl⟩
    · rintro ⟨v,rfl⟩
      obtain ⟨w,rfl⟩ := hs v
      exact ⟨w,rfl⟩
  exact congrArg (fun P : Submodule ℝ E ↦ Pᗮ) hr

end LeanGeometry.Ilmanen1995.EmbeddedShrinkerChartAtlas
