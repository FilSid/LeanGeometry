module

public import LeanGeometry.Bridges.Kahler.DiracNorm
public import LeanGeometry.Geometry.Kahler.DiracOperator
public import LeanGeometry.Geometry.Kahler.DiracMultiplier
import LeanGeometry.Geometry.Kahler.DiracLocalAdjoint
import LeanGeometry.Bridges.Kahler.DiracVolume
import LeanGeometry.Geometry.Kahler.DiracPartition

/-! # Symmetry of the weighted Dirac operator on smooth sections

A partition of unity localizes the first input. Derivatives of the individual
cutoffs need not vanish. The sum of the localized sections is the original
section, so linearity of the global operator accounts for all cutoff terms.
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

/-- A common normalization for integrating complex-valued functions supported in one
chart. The local representative already includes the density and vanishes off the target. -/
theorem exists_integral_chart (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, V), X; ℝ⟯)
    (e : Chart n X) :
    ∃ c > (0 : ℝ), ∀ (g : X → ℂ) (b : V → ℂ), Continuous g →
      (∀ x ∉ e.val.source, g x = 0) → (∀ z ∉ e.val.target, b z = 0) →
      (∀ z ∈ e.val.target, (Real.exp (chartLogWeight w f e z) : ℂ) * g (e.val.symm z) = b z) →
      (∫ x, g x ∂hw.weightedVolume f) = (c : ℂ) * ∫ z, b z := by
  obtain ⟨c, hc, hchart⟩ := hw.exists_setIntegral_weightedVolume_chart_model f
    (volume : Measure V)
  refine ⟨c, hc, fun g b hg h₁ h₂ he ↦ ?_⟩
  have hi := (hchart e e.val.open_target.measurableSet (Set.Subset.refl _)
    hg.stronglyMeasurable).1
  have hp : e.val ⁻¹' e.val.target ∩ e.val.source = e.val.source :=
    Set.inter_eq_self_of_subset_right fun _ hx ↦ e.val.map_source hx
  rw [hp, setIntegral_eq_integral_of_forall_compl_eq_zero h₁,
    Complex.real_smul] at hi
  rw [hi, ← setIntegral_eq_integral_of_forall_compl_eq_zero h₂]
  refine congrArg ((c : ℂ) * ·) (setIntegral_congr_fun e.val.open_target.measurableSet ?_)
  intro z hz
  exact Complex.real_smul.trans (he z hz)

omit [T2Space X] [CompactSpace X] in
/-- A localized section vanishes throughout a neighborhood off the scalar support. -/
theorem multiplier_coeff_notMem_tsupport (h : FunC) (u : PolySection hw f)
    (q : Chart n X) {z : V} (hz : z ∈ q.val.target)
    (hh : q.val.symm z ∉ tsupport (h : X → ℂ)) :
    z ∉ tsupport ((multiplier hw f h u).coeff q) := by
  refine notMem_tsupport_iff_eventuallyEq.mpr ?_
  filter_upwards [(q.val.continuousAt_symm hz).eventually
    (notMem_tsupport_iff_eventuallyEq.mp hh)] with y hy
  rw [multiplier_coeff, show h (q.val.symm y) = 0 from hy, zero_smul]
  rfl

omit [T2Space X] [CompactSpace X] in
theorem pair_multiplier_zero (h : FunC) (u v : PolySection hw f)
    {x : X} (hx : x ∉ tsupport (h : X → ℂ)) :
    (multiplier hw f h u).pair v x = 0 := by
  let q := achart V x
  have hq : x ∈ q.val.source := mem_chart_source _ _
  have he := pair_chart (multiplier hw f h u) v q (q.val.map_source hq)
  rw [q.val.left_inv hq, multiplier_coeff, q.val.left_inv hq, image_eq_zero_of_notMem_tsupport hx,
    zero_smul, star_zero, zero_dotProduct] at he
  exact he

omit [T2Space X] [CompactSpace X] in
theorem pair_dirac_multiplier_zero (h : FunC) (u v : PolySection hw f)
    {x : X} (hx : x ∉ tsupport (h : X → ℂ)) :
    (dirac hw f (multiplier hw f h u)).pair v x = 0 := by
  let q := achart V x
  have hq : x ∈ q.val.source := mem_chart_source _ _
  have hz := q.val.map_source hq
  have ht := multiplier_coeff_notMem_tsupport h u q hz (by rwa [q.val.left_inv hq])
  have he := pair_chart (dirac hw f (multiplier hw f h u)) v q hz
  rw [q.val.left_inv hq, dirac_coeff _ q hz, polyDirac_eq_zero_of_notMem_tsupport _ _ ht,
    star_zero, zero_dotProduct] at he
  exact he

private theorem localized_dirac_symmetric (h : FunC) (u v : PolySection hw f)
    (e : Chart n X) (hh : tsupport (h : X → ℂ) ⊆ e.val.source) :
    ⟪dirac hw f (multiplier hw f h u), v⟫_ℂ = ⟪multiplier hw f h u, dirac hw f v⟫_ℂ := by
  let t := multiplier hw f h u
  let G := metricMatrix w e
  let L := chartLogWeight w f e
  let P := polyDirac G L
  have hL (z : V) (hz : z ∈ e.val.target) : ContDiffAt ℝ ∞ L z :=
    hw.chartLogWeight_smooth f e hz
  obtain ⟨hc, hs⟩ := multiplier_chart_support h u e hh
  obtain ⟨c, _, he⟩ := exists_integral_chart hw f e
  have ha : ⟪dirac hw f t, v⟫_ℂ = (c : ℂ) * ∫ z, polyPair G L (P (t.coeff e)) (v.coeff e) z := by
    refine he _ _ ((dirac hw f t).pair_continuous v)
      (fun _ hx ↦ pair_dirac_multiplier_zero h u v (mt (@hh _) hx)) ?_ ?_
    · intro z hz
      unfold P
      rw [polyPair, polyDirac_eq_zero_of_notMem_tsupport G L (mt (@hs _) hz),
        star_zero, zero_dotProduct, mul_zero]
    · intro z hz
      rw [pair_chart _ _ e hz, dirac_coeff _ e hz]
      rfl
  have hb : ⟪t, dirac hw f v⟫_ℂ = (c : ℂ) * ∫ z, polyPair G L (t.coeff e) (P (v.coeff e)) z := by
    refine he _ _ (t.pair_continuous (dirac hw f v))
      (fun _ hx ↦ pair_multiplier_zero h u _ (mt (@hh _) hx)) ?_ ?_
    · intro z hz
      rw [polyPair, t.coeff_mem.1 e z hz, star_zero, zero_dotProduct, mul_zero]
    · intro z hz
      rw [pair_chart _ _ e hz, dirac_coeff _ e hz]
      rfl
  change ⟪dirac hw f t, v⟫_ℂ = ⟪t, dirac hw f v⟫_ℂ
  rw [ha, hb]
  exact congrArg ((c : ℂ) * ·) (hw.integral_polyDirac volume e hL
    (fun _ hz ↦ t.smooth e hz) (fun _ hz ↦ v.smooth e hz) hc hs)

/-- Formal symmetry on smooth sections over a compact manifold. -/
theorem dirac_symmetric (u v : PolySection hw f) :
    ⟪dirac hw f u, v⟫_ℂ = ⟪u, dirac hw f v⟫_ℂ := by
  obtain ⟨k, e, h, hh, hsum⟩ := exists_multiplier_partition n X
  rw [← sum_multiplier hw f h hsum u, map_sum, sum_inner, sum_inner]
  exact Finset.sum_congr rfl fun i _ ↦ localized_dirac_symmetric (h i) u v (e i) (hh i)

end LeanGeometry.Kahler.PolySection
