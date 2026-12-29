module

public import LeanGeometry.Bridges.Kahler.DiracAdjoint
public import LeanGeometry.Geometry.Kahler.DiracDegreePairing
public import LeanGeometry.Geometry.Kahler.DiracBarPairing
import LeanGeometry.Geometry.Kahler.DiracPartition
import LeanGeometry.Geometry.Kahler.DiracLocalAdjoint
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-! # Weighted Dirac energy on a compact Kähler manifold

The bilinear identity permits a partition in the first argument alone. Its diagonal
specialization controls the full antiholomorphic derivative and the positive degrees.
The weighted Ricci scale is the coefficient of the exterior number operator.
-/

public section
namespace LeanGeometry.Kahler.PolySection

open KAWA Matrix Exterior Filter MeasureTheory
open scoped ContDiff Manifold Topology InnerProductSpace

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
    {w : ↥(closedForms n X)} {hw : IsPositiveForm w} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "V" => (Fin n → ℂ)
local notation "W" => (Finset (Fin n) → ℂ)
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯

variable {a : ℝ}

theorem barPair_integrable (u v : PolySection hw f) :
    Integrable (u.barPair v) (hw.weightedVolume f) := by
  have := hw.weightedVolume_isFiniteMeasureOnCompacts f
  exact (u.barPair_continuous v).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem degreePair_integrable (u v : PolySection hw f) :
    Integrable (u.degreePair v) (hw.weightedVolume f) :=
  u.pair_integrable _

omit [T2Space X] [CompactSpace X] in
private theorem barPair_multiplier_zero (h : FunC) (u v : PolySection hw f)
    {x : X} (hx : x ∉ tsupport (h : X → ℂ)) :
    (multiplier hw f h u).barPair v x = 0 := by
  let q := achart V x
  have hq : x ∈ q.val.source := mem_chart_source _ _
  have hz := q.val.map_source hq
  have ht := multiplier_coeff_notMem_tsupport h u q hz (by rwa [q.val.left_inv hq])
  have he := barPair_chart (multiplier hw f h u) v q hz
  rw [q.val.left_inv hq] at he
  rw [he]
  simp only [wirtingerBar, fderiv_of_notMem_tsupport ℝ ht, _root_.zero_apply,
    smul_zero, add_zero, star_zero, zero_dotProduct, Finset.sum_const_zero]

private theorem localized_energy (hw : IsPositiveForm w)
    (hRic : hw.ricci + ddC n X f = a • w) (h : FunC)
    (u v : PolySection hw f) (e : Chart n X)
    (hh : tsupport (h : X → ℂ) ⊆ e.val.source) :
    let t := multiplier hw f h u
    ⟪dirac hw f t, dirac hw f v⟫_ℂ =
      (∫ x, t.barPair v x ∂hw.weightedVolume f) +
      (a : ℂ) * ∫ x, t.degreePair v x ∂hw.weightedVolume f := by
  intro t
  let G := metricMatrix w e
  let L := chartLogWeight w f e
  let D := polyDirac G L
  let Q (y : V) := diagonal (fun I : Finset (Fin n) ↦ (I.card : ℂ)) *ᵥ v.coeff e y
  let μ := hw.weightedVolume f
  obtain ⟨hc, ht⟩ := multiplier_chart_support h u e hh
  obtain ⟨c, _, he⟩ := exists_integral_chart hw f e
  have hD : ⟪dirac hw f t, dirac hw f v⟫_ℂ =
      (c : ℂ) * ∫ z, polyPair G L (D (t.coeff e)) (D (v.coeff e)) z := by
    refine he _ _ ((dirac hw f t).pair_continuous _)
      (fun _ hx ↦ pair_dirac_multiplier_zero h u _ (mt (@hh _) hx)) ?_ ?_
    · intro z hz
      unfold D
      rw [polyPair, polyDirac_eq_zero_of_notMem_tsupport G L (mt (@ht _) hz),
        star_zero, zero_dotProduct, mul_zero]
    · intro z hz
      rw [pair_chart _ _ e hz, dirac_coeff _ e hz, dirac_coeff _ e hz]
      rfl
  have hB : (∫ x, t.barPair v x ∂μ) =
      (c : ℂ) * ∫ z, polyBarPair G L (t.coeff e) (v.coeff e) z := by
    refine he _ _ (t.barPair_continuous v)
      (fun _ hx ↦ barPair_multiplier_zero h u v (mt (@hh _) hx)) ?_ ?_
    · intro z hz
      have hz' : z ∉ tsupport (t.coeff e) := mt (@ht _) hz
      simp only [polyBarPair, wirtingerBar, fderiv_of_notMem_tsupport ℝ hz', _root_.zero_apply,
        smul_zero, add_zero, star_zero, zero_dotProduct, Finset.sum_const_zero, mul_zero]
    · intro z hz
      rw [barPair_chart _ _ e hz]
      rfl
  have hQ : (∫ x, t.degreePair v x ∂μ) =
      (c : ℂ) * ∫ z, polyPair G L (t.coeff e) Q z := by
    refine he _ _ (t.degreePair_continuous v)
      (fun _ hx ↦ pair_multiplier_zero h u _ (mt (@hh _) hx)) ?_ ?_
    · intro z hz
      rw [polyPair, t.coeff_mem.1 e z hz, star_zero, zero_dotProduct, mul_zero]
    · intro z hz
      rw [degreePair_chart _ _ e hz]
      rfl
  have hlocal : (∫ z, polyPair G L (D (t.coeff e)) (D (v.coeff e)) z) =
      (∫ z, polyBarPair G L (t.coeff e) (v.coeff e) z) +
      (a : ℂ) * ∫ z, polyPair G L (t.coeff e) Q z :=
    hw.integral_polyDirac_pair_of_ricci_add_ddC_eq volume hRic e (fun _ hz ↦ t.smooth e hz)
      (fun _ hz ↦ v.smooth e hz) hc ht
  rw [hD, hB, hQ, hlocal]
  ring

private theorem sum_integral_pair {ι : Type*} [Fintype ι]
    (P : PolySection hw f → PolySection hw f → X → ℂ)
    (hP : ∀ u v, Integrable (P u v) (hw.weightedVolume f))
    (ha : ∀ u v t x, P (u + v) t x = P u t x + P v t x)
    (u : ι → PolySection hw f) (v : PolySection hw f) :
    (∫ x, P (∑ i, u i) v x ∂hw.weightedVolume f) =
      ∑ i, ∫ x, P (u i) v x ∂hw.weightedVolume f := by
  let F (p : PolySection hw f) := ∫ x, P p v x ∂hw.weightedVolume f
  have h (p q : PolySection hw f) : F (p + q) = F p + F q := by
    unfold F
    simp only [ha]
    exact integral_add (hP p v) (hP q v)
  let A : PolySection hw f →+ ℂ :=
    { toFun := F
      map_zero' := by
        have h₀ := h 0 0
        rw [zero_add] at h₀
        exact (add_left_cancel (show F 0 + 0 = F 0 + F 0 by rw [add_zero]; exact h₀)).symm
      map_add' := h }
  exact map_sum A _ _

/-- Polarized weighted energy formula for all exterior degrees. -/
theorem inner_dirac_dirac_of_ricci_add_ddC_eq (hw : IsPositiveForm w)
    (hRic : hw.ricci + ddC n X f = a • w)
    (u v : PolySection hw f) :
    ⟪dirac hw f u, dirac hw f v⟫_ℂ =
      (∫ x, u.barPair v x ∂hw.weightedVolume f) +
      (a : ℂ) * ∫ x, u.degreePair v x ∂hw.weightedVolume f := by
  obtain ⟨k, e, h, hh, hsum⟩ := exists_multiplier_partition n X
  rw [← sum_multiplier hw f h hsum u, map_sum, sum_inner,
    sum_integral_pair barPair barPair_integrable barPair_add_left,
    sum_integral_pair degreePair degreePair_integrable degreePair_add_left,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ localized_energy hw hRic (h i) u v (e i) (hh i)

/-- The Kähler–Ricci shrinker specialization of `inner_dirac_dirac_of_ricci_add_ddC_eq`. -/
theorem inner_dirac_dirac (hs : IsKahlerRicciShrinker w f a) (u v : PolySection hs.positive f) :
    ⟪dirac hs.positive f u, dirac hs.positive f v⟫_ℂ =
      (∫ x, u.barPair v x ∂hs.positive.weightedVolume f) +
      (a : ℂ) * ∫ x, u.degreePair v x ∂hs.positive.weightedVolume f :=
  inner_dirac_dirac_of_ricci_add_ddC_eq hs.positive hs.equation u v

/-- Weighted Dirac norm square as the sum of the antiholomorphic energy and
the weighted Ricci scale times the degree energy. -/
theorem norm_sq_dirac_of_ricci_add_ddC_eq (hw : IsPositiveForm w)
    (hRic : hw.ricci + ddC n X f = a • w) (u : PolySection hw f) :
    ‖dirac hw f u‖ ^ 2 =
      (∫ x, (u.barPair u x).re ∂hw.weightedVolume f) +
      a * ∫ x, (u.degreePair u x).re ∂hw.weightedVolume f := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
    inner_dirac_dirac_of_ricci_add_ddC_eq hw hRic u u,
    RCLike.re_eq_complex_re, Complex.add_re, Complex.re_ofReal_mul,
    ← RCLike.re_eq_complex_re, integral_re (barPair_integrable u u),
    integral_re (degreePair_integrable u u)]

/-- The Kähler–Ricci shrinker specialization of `norm_sq_dirac_of_ricci_add_ddC_eq`. -/
theorem norm_sq_dirac (hs : IsKahlerRicciShrinker w f a) (u : PolySection hs.positive f) :
    ‖dirac hs.positive f u‖ ^ 2 =
      (∫ x, (u.barPair u x).re ∂hs.positive.weightedVolume f) +
      a * ∫ x, (u.degreePair u x).re ∂hs.positive.weightedVolume f :=
  norm_sq_dirac_of_ricci_add_ddC_eq hs.positive hs.equation u

end LeanGeometry.Kahler.PolySection
