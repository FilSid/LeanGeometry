module

public import LeanGeometry.Ilmanen1995.AnnularSliceRay
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Euclidean
import Mathlib.Tactic.Linarith

/-! # Winding of a regular level on an immersed surface

Ilmanen (1995), Lemma 12, pp. 26–27. Use the tilt of the whole tangent plane
and the radial normal component to estimate any regular spherical level.
Ray multiplicity is counted on the preimage surface, even at self-intersections.
-/

namespace LeanGeometry.Ilmanen1995

open Function Set
open scoped InnerProductSpace Manifold ContDiff
local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Projection onto an oriented plane in isometric complex coordinates. -/
@[expose] public noncomputable def sliceProjection {P : Submodule ℝ E} (e : P ≃ₗᵢ[ℝ] ℂ) :
    E →L[ℝ] ℂ :=
  e.toLinearIsometry.toContinuousLinearMap.comp P.orthogonalProjectionOnto

/-- A regular traversal of the material slice with integer degree and
a relative error bound on the speed integral. -/
public structure HasSliceWinding (F : M → E) (U : Set M) (q : E) (Z : E →L[ℝ] ℂ)
    (s T δ : ℝ) (γ : ℝ → M) (k : ℤ) : Prop where
  periodic : Periodic γ T
  bijective : BijOn γ (Ioc 0 T) U
  level : ∀ t, ‖F (γ t) - q‖ = s
  regular : ∀ t, deriv (F ∘ γ) t ≠ 0
  positive : 0 < k.natAbs
  argument : ∃ θ, IsSliceArgument (fun t ↦ Z (F (γ t) - q)) T θ k ∧
    (StrictMono θ ∨ StrictAnti θ)
  count : ∀ α : ℝ, {y ∈ U | let z := Z (F y - q)
    (‖z‖ : ℂ) * Complex.exp ((α : ℂ) * Complex.I) = z}.ncard = k.natAbs
  length : |(∫ t in (0 : ℝ)..T, ‖deriv (F ∘ γ) t‖) - s * (k.natAbs * (2 * Real.pi))| ≤
    δ * (s * (k.natAbs * (2 * Real.pi)))

variable [TopologicalSpace M] [ChartedSpace Plane M] {F : M → E}
    {P : Submodule ℝ E} {q : E} {s T a b : ℝ} {γ : ℝ → M} {U : Set M}

/-- Small tilt to a fixed plane and small moving-normal height imply
a nonzero integer winding, exact ray counts and a length estimate. -/
public theorem exists_hasSliceWinding_of_normal_height (e : P ≃ₗᵢ[ℝ] ℂ)
    (hF : ContMDiff IP 𝓘(ℝ, E) ∞ F)
    (hi : ∀ y, Injective (mfderiv IP 𝓘(ℝ, E) F y))
    (hγ : ContMDiff IR IP ∞ γ) (hper : Periodic γ T) (hT : 0 < T)
    (hinj : ∀ t, Injective (mfderiv IR IP γ t)) (hbij : BijOn γ (Ioc 0 T) U)
    (hs : 0 < s) (hr : ∀ t, ‖F (γ t) - q‖ = s)
    (hsmall : (a + b)^2 + b^2 ≤ 1 / 2)
    (hn : ∀ t, ‖(TauCeti.normalSubspace IP F (γ t)).starProjection (F (γ t) - q)‖ ≤ a * s)
    (htilt : ∀ t, ‖Pᗮ.starProjection - (TauCeti.normalSubspace IP F (γ t)).starProjection‖ ≤ b) :
    ∃ k, HasSliceWinding F U q (sliceProjection e) s T (2 * ((a + b)^2 + b^2)) γ k := by
  let x := fun t ↦ F (γ t) - q
  have hx : ContDiff ℝ 1 x :=
    (((contMDiff_iff_contDiff.mp (hF.comp hγ)).of_le (by simp)).sub contDiff_const)
  have hdx (t : ℝ) : deriv x t = deriv (F ∘ γ) t := deriv_sub_const _
  have hv (t : ℝ) : deriv (F ∘ γ) t ≠ 0 ∧
      (TauCeti.normalSubspace IP F (γ t)).starProjection (deriv (F ∘ γ) t) = 0 := by
    let L : Plane →L[ℝ] E := mfderiv IP 𝓘(ℝ, E) F (γ t)
    let H : ℝ →L[ℝ] Plane := mfderiv IR IP γ t
    let u := H 1
    have he : deriv (F ∘ γ) t = L u := by
      have hc := mfderiv_comp t (hF.mdifferentiableAt (by simp)) (hγ.mdifferentiableAt (by simp))
      rw [mfderiv_eq_fderiv] at hc
      exact DFunLike.congr_fun hc (1 : ℝ)
    rw [he]
    constructor
    · intro h
      have hu : u = 0 := hi (γ t) (show L u = L 0 from h.trans (map_zero L).symm)
      have heq : (1 : ℝ) = 0 := hinj t (show H 1 = H 0 from hu.trans (map_zero H).symm)
      exact one_ne_zero heq
    · change L.rangeᗮ.starProjection (L u) = 0
      rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_eq_self_iff.mpr
        (show L u ∈ L.range from ⟨u, rfl⟩), sub_self]
  have hb (t : ℝ) (w : E) : ‖Pᗮ.starProjection w‖ -
      ‖(TauCeti.normalSubspace IP F (γ t)).starProjection w‖ ≤ b * ‖w‖ :=
    (norm_sub_norm_le _ _).trans
      (((Pᗮ.starProjection - (TauCeti.normalSubspace IP F (γ t)).starProjection).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right (htilt t) (norm_nonneg _)))
  have ha' (t : ℝ) : ‖Pᗮ.starProjection (x t)‖ ≤ (a + b) * s := by
    have h := hb t (F (γ t) - q)
    rw [hr] at h
    dsimp [x]
    linarith only [h, hn t]
  have hb' (t : ℝ) : ‖Pᗮ.starProjection (deriv x t)‖ ≤ b * ‖deriv x t‖ := by
    have h := hb t (deriv (F ∘ γ) t)
    rw [(hv t).2, norm_zero, sub_zero] at h
    rwa [hdx]
  have hsplit (y : E) : ‖sliceProjection e y‖ ^ 2 + ‖Pᗮ.starProjection y‖ ^ 2 = ‖y‖ ^ 2 := by
    change ‖e (P.orthogonalProjectionOnto y)‖ ^ 2 + ‖Pᗮ.orthogonalProjectionOnto y‖ ^ 2 = _
    rw [e.norm_map]
    exact (Submodule.norm_sq_eq_add_norm_sq_projection y P).symm
  obtain ⟨θ, k, h, hm, hk, _, _, hl⟩ := exists_sphericalSlice_winding_length (sliceProjection e)
    Pᗮ.starProjection hsplit hx (fun t ↦ by simp only [x, hper t]) hT hs hr
      (fun t ↦ by rw [hdx]; exact (hv t).1) hsmall ha' hb'
  refine ⟨k, hper, hbij, hr, fun t ↦ (hv t).1, hk, ⟨θ, h, hm⟩, ?_, ?_⟩
  · intro α
    let R := fun y : M ↦ let z := sliceProjection e (F y - q)
      (‖z‖ : ℂ) * Complex.exp ((α : ℂ) * Complex.I) = z
    have he : {y ∈ U | R y} = γ '' {t ∈ Ioc 0 T | R (γ t)} := by
      ext y
      constructor
      · rintro ⟨hy, hy'⟩
        obtain ⟨t, ht, rfl⟩ := hbij.surjOn hy
        exact ⟨t, ⟨ht, hy'⟩, rfl⟩
      · rintro ⟨t, ⟨ht, ht'⟩, rfl⟩
        exact ⟨hbij.mapsTo ht, ht'⟩
    change {y ∈ U | R y}.ncard = _
    rw [he, (hbij.injOn.mono (sep_subset _ _)).ncard_image]
    exact h.ncard_ray hT hm α
  · simpa only [hdx] using hl

end LeanGeometry.Ilmanen1995
