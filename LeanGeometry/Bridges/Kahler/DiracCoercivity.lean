module

public import LeanGeometry.Bridges.Kahler.DiracAdjointEnergy
public import LeanGeometry.Geometry.Kahler.DiracDegreeBounds
import LeanGeometry.Bridges.Kahler.DiracScalarCoercivity

/-! # Coercivity of the weighted Dirac operator

On a compact shrinker the degree term controls all sections with vanishing
scalar component, in particular all odd sections. For a connected manifold,
the scalar variance estimate then controls every section modulo constants.
The resulting constant is the reciprocal of the square root of the soliton scale.
-/

public section
namespace LeanGeometry.Kahler.PolySection
open KAWA MeasureTheory
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- The squared Dirac norm controls the full antiholomorphic energy. -/
theorem integral_barPair_le_norm_sq_dirac (hs : IsKahlerRicciShrinker w f a)
    (u : PolySection hs.positive f) :
    (∫ x, (u.barPair u x).re ∂hs.positive.weightedVolume f) ≤ ‖dirac hs.positive f u‖ ^ 2 := by
  rw [norm_sq_dirac hs]
  exact le_add_of_nonneg_right (mul_nonneg hs.scale_pos.le (integral_nonneg u.degreePair_nonneg))

private theorem le_inv_sqrt_mul {x y : ℝ} (ha : 0 < a) (hy : 0 ≤ y)
    (h : a * x ^ 2 ≤ y ^ 2) : x ≤ (Real.sqrt a)⁻¹ * y := by
  apply (le_inv_mul_iff₀ (Real.sqrt_pos.mpr ha)).mpr
  exact le_of_sq_le_sq (by rwa [mul_pow, Real.sq_sqrt ha.le]) hy

/-- The spectral gap on the complement of the degree zero summand requires
no connectedness. -/
theorem norm_le_of_scalar_eq_zero (hs : IsKahlerRicciShrinker w f a)
    (u : PolySection hs.positive f) (hu : ∀ x, u.scalar x = 0) :
    ‖u‖ ≤ (Real.sqrt a)⁻¹ * ‖dirac hs.positive f u‖ := by
  have h : ‖u‖ ^ 2 ≤ ∫ x, (u.degreePair u x).re ∂hs.positive.weightedVolume f := by
    rw [norm_sq_eq_integral]
    refine integral_mono (u.pair_integrable u).re (u.degreePair_integrable u).re fun x ↦ ?_
    have he := u.pair_le_scalar_add_degreePair x
    rwa [hu x, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add] at he
  refine le_inv_sqrt_mul hs.scale_pos (norm_nonneg _) ?_
  rw [norm_sq_dirac hs]
  exact (mul_le_mul_of_nonneg_left h hs.scale_pos.le).trans
    (le_add_of_nonneg_left (integral_nonneg u.barPair_nonneg))

/-- A uniform lower bound for the odd-to-even operator. -/
theorem odd_coercivity (hs : IsKahlerRicciShrinker w f a) (u : ↥(grade hs.positive f 1)) :
    ‖u‖ ≤ (Real.sqrt a)⁻¹ * ‖gradeDirac hs.positive f 1 u‖ :=
  norm_le_of_scalar_eq_zero hs u.val (scalar_eq_zero_of_mem_grade_one u.property)

variable [PreconnectedSpace X]

/-- The full operator controls distance to the constant scalar sections. -/
theorem exists_norm_sub_vacuum_le (hs : IsKahlerRicciShrinker w f a)
    (u : PolySection hs.positive f) :
    ∃ c : ℂ, ‖u - c • vacuum hs.positive f‖ ≤ (Real.sqrt a)⁻¹ * ‖dirac hs.positive f u‖ := by
  let μ := hs.positive.weightedVolume f
  let : IsFiniteMeasureOnCompacts μ := hs.positive.weightedVolume_isFiniteMeasureOnCompacts f
  obtain ⟨c, hc⟩ := hs.exists_scalar_coercivity u
  let t := u - c • vacuum hs.positive f
  have hscl : Integrable (fun x ↦ ‖u.scalar x - c‖ ^ 2) μ :=
    ((u.scalar.contMDiff.continuous.sub continuous_const).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hbar : Integrable (hs.positive.barEnergy u.scalar) μ :=
    (hs.positive.barEnergy_continuous u.scalar).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h : ‖t‖ ^ 2 ≤ (∫ x, ‖u.scalar x - c‖ ^ 2 ∂μ) + ∫ x, (u.degreePair u x).re ∂μ := by
    have hd : Integrable (fun x ↦ (u.degreePair u x).re) μ := (u.degreePair_integrable u).re
    rw [norm_sq_eq_integral, ← integral_add hscl hd]
    exact integral_mono (t.pair_integrable t).re (hscl.add hd) (u.pair_sub_vacuum_le c)
  refine ⟨c, le_inv_sqrt_mul hs.scale_pos (norm_nonneg _) ?_⟩
  rw [norm_sq_dirac hs]
  refine (mul_le_mul_of_nonneg_left h hs.scale_pos.le).trans ?_
  rw [mul_add, mul_comm a (∫ x, ‖u.scalar x - c‖ ^ 2 ∂μ)]
  exact add_le_add ((le_div_iff₀ hs.scale_pos).mp hc |>.trans
    (integral_mono hbar (u.barPair_integrable u).re u.barEnergy_scalar_le_barPair)) le_rfl

/-- Uniform coercivity modulo the scalar unit on the even domain. -/
theorem exists_even_coercivity (hs : IsKahlerRicciShrinker w f a) :
    ∃ C : ℝ, ∀ u, ∃ c : ℂ,
      ‖u - c • (⟨vacuum hs.positive f, vacuum_mem_grade hs.positive f⟩ :
        ↥(grade hs.positive f 0))‖ ≤ C * ‖gradeDirac hs.positive f 0 u‖ :=
  ⟨(Real.sqrt a)⁻¹, fun u ↦ exists_norm_sub_vacuum_le hs u.val⟩

end LeanGeometry.Kahler.PolySection
