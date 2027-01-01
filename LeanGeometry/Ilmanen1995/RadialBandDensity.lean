module

public import LeanGeometry.Ilmanen1995.CoareaDensity
public import LeanGeometry.Ilmanen1995.InwardConormal
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The area density of a radial band

Ilmanen (1995), Lemma 12, p. 27. Compare the Gram area factor against
the speed in the angular coordinate. The discrepancy is controlled by the
square of the relative normal height in the actual tangent plane.
-/

namespace LeanGeometry.Ilmanen1995

open Function Filter Set Topology
open LeanGeometry.Huisken1990 (surfaceDensity)
open scoped ContDiff Matrix

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : Plane → E} {p : Plane} {q : E} {a R : ℝ}

/-- The angular speed of a product parametrization is the norm of the
second column of the ambient differential. -/
public theorem deriv_prod_fixed_radius (hd : DifferentiableAt ℝ G p) :
    deriv (fun t ↦ G (p.1, t)) p.2 = fderiv ℝ G p (0, 1) := by
  have h : HasDerivAt (fun t ↦ (p.1, t)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact (hd.hasFDerivAt.comp_hasDerivAt p.2 h).deriv

/-- Joint continuity of the speed on a radial family of immersed slices. -/
public theorem continuous_angular_speed {b₀ : ℝ}
    (hG : ContDiffOn ℝ 1 G (Ioo b₀ R ×ˢ univ)) :
    Continuous (fun z : (Ioo b₀ R) × ℝ ↦ ‖deriv (fun t ↦ G (z.1, t)) z.2‖) := by
  have ho : IsOpen (Ioo b₀ R ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hh : ContinuousOn (fun p ↦ ‖fderiv ℝ G p (0, 1)‖) (Ioo b₀ R ×ˢ univ) :=
    ((hG.continuousOn_fderiv_of_isOpen ho le_rfl).clm_apply continuousOn_const).norm
  have he : (fun z : (Ioo b₀ R) × ℝ ↦ ‖deriv (fun t ↦ G (z.1, t)) z.2‖) =
      (fun p ↦ ‖fderiv ℝ G p (0, 1)‖) ∘ fun z ↦ ((z.1 : ℝ), z.2) := by
    funext z
    exact congrArg norm (deriv_prod_fixed_radius (p := (z.1, z.2))
      (hG.contDiffAt (ho.mem_nhds ⟨z.1.property, mem_univ _⟩)).differentiableAt_one)
  rw [he]
  exact hh.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    (fun z ↦ ⟨z.1.property, mem_univ _⟩)

variable [FiniteDimensional ℝ E]

/-- Pointwise comparison. No orthogonality of the two parameter
directions is assumed. -/
public theorem radial_band_density_bounds (hd : DifferentiableAt ℝ G p)
    (hi : Injective (fderiv ℝ G p)) (hs : 0 < p.1)
    (hr : ∀ᶠ z in 𝓝 p, ‖G z - q‖ = z.1)
    (hn : ‖(fderiv ℝ G p).rangeᗮ.starProjection (G p - q)‖ ≤ a * p.1) :
    (1 - a^2) * surfaceDensity G frame p ≤ ‖deriv (fun t ↦ G (p.1, t)) p.2‖ ∧
      ‖deriv (fun t ↦ G (p.1, t)) p.2‖ ≤ surfaceDensity G frame p := by
  let X := fun z ↦ G z - q
  let T := (fderiv ℝ G p).range
  let b := Module.Basis.finTwoProd ℝ
  have hb : ⇑b = frame := by funext i; fin_cases i <;> simp [b]
  have hX : fderiv ℝ X p = fderiv ℝ G p := (hd.hasFDerivAt.sub_const q).fderiv
  have hiX : Injective (fderiv ℝ X p) := by rwa [hX]
  have hli : LinearIndependent ℝ (fun i ↦ fderiv ℝ X p (b i)) :=
    b.linearIndependent.map' (fderiv ℝ X p).toLinearMap (LinearMap.ker_eq_bot.mpr hiX)
  have hh : ‖X p‖ = p.1 := hr.self_of_nhds
  have hx : X p ≠ 0 := norm_ne_zero_iff.mp (hh.trans_ne hs.ne')
  have hr' : fderiv ℝ (fun z ↦ ‖X z‖) p = fderiv ℝ Prod.fst p := Filter.EventuallyEq.fderiv_eq hr
  have hco := norm_chartGradient_mul_sqrt_gram_det X (fun z ↦ ‖X z‖) b p hli
    (by rw [hr', fderiv_fst, hb]; rfl) (by rw [hr', fderiv_fst, hb]; rfl)
  rw [chartGradient_norm_eq_starProjection b (hd.sub_const q) hx hiX, hh, hX, hb] at hco
  let w := p.1⁻¹ • X p
  have hunit : ‖w‖ = 1 := by
    unfold w
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), hh, inv_mul_cancel₀ hs.ne']
  have hm : ‖Tᗮ.starProjection w‖ ≤ a := by
    unfold w
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs),
      inv_mul_le_iff₀ hs, mul_comm p.1]
    exact hn
  have hhi : ‖T.starProjection w‖ ≤ 1 :=
    (T.norm_starProjection_apply_le w).trans_eq hunit
  have hsum : ‖w‖^2 = ‖T.starProjection w‖^2 + ‖Tᗮ.starProjection w‖^2 :=
    Submodule.norm_sq_eq_add_norm_sq_projection _ _
  have hlo : 1 - a^2 ≤ ‖T.starProjection w‖ := by
    rw [hunit] at hsum
    nlinarith only [hsum, pow_le_pow_left₀ (norm_nonneg _) hm 2,
      mul_le_mul_of_nonneg_left hhi (norm_nonneg (T.starProjection w))]
  have hJ : 0 ≤ surfaceDensity G frame p := Real.sqrt_nonneg _
  have he : ‖T.starProjection w‖ * surfaceDensity G frame p = ‖fderiv ℝ G p (0, 1)‖ := hco
  rw [deriv_prod_fixed_radius hd, ← he]
  exact ⟨mul_le_mul_of_nonneg_right hlo hJ, mul_le_of_le_one_left hJ hhi⟩

end LeanGeometry.Ilmanen1995
