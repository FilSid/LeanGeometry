module

public import LeanGeometry.Bridges.Kahler.DiracCoercivity
import LeanGeometry.Analysis.DiracRellich
import LeanGeometry.Analysis.DiracRellichGlobal
import LeanGeometry.Bridges.Kahler.DiracAdjoint
import LeanGeometry.Bridges.Kahler.DiracMultiplierNorm
import LeanGeometry.Bridges.Kahler.DiracRellichDerivative
import LeanGeometry.Geometry.Kahler.DiracPartition
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.MeasureTheory.Function.Lp.Norm

/-! # Compactness of the weighted Dirac graph ball

Smooth localization preserves bounds in the Dirac graph norm by the
bounded commutator with multiplication. The antiholomorphic derivative
energy and the chart norm comparisons reduce each localized family to
scalar Rellich compactness. The finite partition then recovers total
boundedness in the original weighted norm.
-/

public section

noncomputable section

namespace LeanGeometry.Kahler.PolySection

open KAWA LeanGeometry MeasureTheory Set
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w : ↥(closedForms n X)} {hw : IsPositiveForm w} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}

local notation "V" => (Fin n → ℂ)
local notation "W" => (Finset (Fin n) → ℂ)
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯

private local instance : MeasurableSpace X := borel X

private theorem totallyBounded_image_multiplier_of_graph_bound
    (henergy : ∀ u : PolySection hw f,
      (∫ x, (u.barPair u x).re ∂(hw.weightedVolume f)) ≤ ‖dirac hw f u‖ ^ 2)
    (μ : Measure V) [μ.IsAddHaarMeasure] (e : Chart n X) (h : FunC)
    (hh : tsupport (h : X → ℂ) ⊆ e.val.source) {s : Set (PolySection hw f)}
    (hU : ∀ u ∈ s, ‖u‖ ≤ 1 ∧ ‖dirac hw f u‖ ≤ 1) :
    TotallyBounded (multiplier hw f h '' s) := by
  let K := e.val '' tsupport (h : X → ℂ)
  have hK : IsCompact K := (isClosed_tsupport (h : X → ℂ)).isCompact.image_of_continuousOn
    (e.val.continuousOn.mono hh)
  have hKt : K ⊆ e.val.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.val.map_source (hh hx)
  let T := multiplier hw f h
  let uI (I : Finset (Fin n)) (u : PolySection hw f) (z : V) : ℂ := (T u).coeff e z I
  have hsupp (I) (u) : tsupport (uI I u) ⊆ K := by
    refine closure_minimal (fun z hz ↦ ?_) hK.isClosed
    have hn := Function.mem_support.1 hz
    change (T u).coeff e z I ≠ 0 at hn
    rw [show T = multiplier hw f h from rfl, multiplier_coeff, Pi.smul_apply] at hn
    by_cases ht : z ∈ e.val.target
    · exact ⟨e.val.symm z, subset_tsupport _ <| Function.mem_support.2 fun he ↦
        hn (by rw [he, zero_smul]), e.val.right_inv ht⟩
    · exact (hn (by rw [u.coeff_mem.1 e z ht, Pi.zero_apply, smul_zero])).elim
  have hSmooth (I) (u) : ContDiff ℝ 2 (uI I u) := by
    refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
    by_cases hz : z ∈ e.val.target
    · have hproj : ContDiff ℝ ∞ (ContinuousLinearMap.proj I : W →L[ℝ] ℂ) :=
        ContinuousLinearMap.contDiff _
      exact (hproj.contDiffAt.comp z ((T u).smooth e hz)).of_le (by simp)
    · have hn : z ∉ tsupport (uI I u) := fun h ↦ hz (hKt (hsupp I u h))
      exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 hn)
  have hLp (I) (u) : MemLp (uI I u) 2 μ :=
    (hSmooth I u).continuous.memLp_of_hasCompactSupport
      (hK.of_isClosed_subset (isClosed_tsupport _) (hsupp I u))
  let L (I) (u) : Lp ℂ 2 μ := (hLp I u).toLp (uI I u)
  obtain ⟨a, hmul⟩ := exists_bound_multiplier hw f h
  obtain ⟨b, hcomm⟩ := exists_bound_dirac_multiplier_sub hw f h
  let R := |a| + |b|
  have hmul' (u) (hu : ‖u‖ ≤ 1) : ‖T u‖ ≤ |a| :=
    (hmul u).trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)).trans
      (mul_le_of_le_one_right (abs_nonneg _) hu))
  have hT (u) (hu : u ∈ s) : ‖T u‖ ≤ R ∧ ‖dirac hw f (T u)‖ ≤ R := by
    refine ⟨(hmul' u (hU u hu).1).trans (le_add_of_nonneg_right (abs_nonneg _)), ?_⟩
    calc
      ‖dirac hw f (T u)‖ =
          ‖(dirac hw f (T u) - T (dirac hw f u)) + T (dirac hw f u)‖ := by
        rw [sub_add_cancel]
      _ ≤ ‖T (dirac hw f u)‖ + ‖dirac hw f (T u) - T (dirac hw f u)‖ := by
        rw [add_comm]
        exact norm_add_le _ _
      _ ≤ R := add_le_add (hmul' _ (hU u hu).2)
        ((hcomm u).trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)).trans
          (mul_le_of_le_one_right (abs_nonneg _) (hU u hu).1)))
  obtain ⟨c, hc, C, hC, hvalue⟩ := exists_norm_chart_bounds (hw := hw) (f := f) μ e hK hKt
  obtain ⟨d, hd, hbar⟩ := exists_barPair_chart_lower_bound (hw := hw) (f := f) μ e hK hKt
  have hvalueI (I) (u) : (∫ z in K, ‖uI I u z‖ ^ 2 ∂μ) =
      ∫ z, ‖uI I u z‖ ^ 2 ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      rw [image_eq_zero_of_notMem_tsupport (fun ht ↦ hz (hsupp I u ht))]
      simp
  have hvalueBound (I) (u) (hu : u ∈ s) : (∫ z, ‖uI I u z‖ ^ 2 ∂μ) ≤ R ^ 2 / c := by
    rw [← hvalueI]
    apply (le_div_iff₀ hc).2
    rw [mul_comm]
    have hsingle : (∫ z in K, ‖uI I u z‖ ^ 2 ∂μ) ≤ ∑ J, ∫ z in K, ‖uI J u z‖ ^ 2 ∂μ :=
      Finset.single_le_sum (f := fun J ↦ ∫ z in K, ‖uI J u z‖ ^ 2 ∂μ)
        (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ I)
    exact (mul_le_mul_of_nonneg_left hsingle hc.le).trans
      ((hvalue (T u)).1.trans (pow_le_pow_left₀ (norm_nonneg _) (hT u hu).1 _))
  have hbarBound (I) (u) (hu : u ∈ s) (i : Fin n) :
      (∫ z, ‖wirtingerBar (uI I u) z (Pi.single i 1)‖ ^ 2 ∂μ) ≤ R ^ 2 / d := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (f := fun z ↦
      ‖wirtingerBar (uI I u) z (Pi.single i 1)‖ ^ 2)
        (fun z hz ↦ by simp [wirtingerBar,
          fderiv_of_notMem_tsupport ℝ (fun ht ↦ hz (hsupp I u ht))])]
    have heq : (∫ z in K, ‖wirtingerBar (uI I u) z (Pi.single i 1)‖ ^ 2 ∂μ) =
        ∫ z in K, ‖wirtingerBar ((T u).coeff e) z (Pi.single i 1) I‖ ^ 2 ∂μ := by
      refine setIntegral_congr_fun hK.measurableSet fun z hz ↦ congrArg (fun v : ℂ ↦ ‖v‖ ^ 2) ?_
      exact wirtingerBar_comp_clm (ContinuousLinearMap.proj I : W →L[ℂ] ℂ)
        (((T u).smooth e (hKt hz)).differentiableAt (by simp)) (Pi.single i 1)
    rw [heq]
    apply (le_div_iff₀ hd).2
    rw [mul_comm]
    let E (p : Fin n × Finset (Fin n)) : ℝ := ∫ z in K,
      ‖wirtingerBar ((T u).coeff e) z (Pi.single p.1 1) p.2‖ ^ 2 ∂μ
    have hsingle : E (i, I) ≤ ∑ p, E p :=
      Finset.single_le_sum (f := E) (fun p _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        (Finset.mem_univ (i, I))
    exact (mul_le_mul_of_nonneg_left hsingle hd.le).trans
      ((hbar (T u)).trans ((henergy (T u)).trans
        (pow_le_pow_left₀ (norm_nonneg _) (hT u hu).2 _)))
  have hL (I) : TotallyBounded (L I '' s) := by
    obtain ⟨_, htb⟩ := totallyBounded_range_toLp_of_wirtingerBar (f := fun u : s ↦ uI I u.val)
      hK (fun u ↦ hSmooth I u.val) (fun u ↦ hsupp I u.val)
      (fun u ↦ hvalueBound I u.val u.property) (fun u ↦ hbarBound I u.val u.property)
    rw [Set.image_eq_range]
    exact htb
  refine totallyBounded_image_of_sq_dist_le_sum hL (C := C) fun u _ v _ ↦ ?_
  have hvanish (x : X) (hx : x ∉ e.val ⁻¹' K ∩ e.val.source) :
      ((T (u - v)).pair (T (u - v)) x).re = 0 := by
    have hn : x ∉ tsupport (h : X → ℂ) := fun hx' ↦ hx ⟨⟨x, hx', rfl⟩, hh hx'⟩
    exact congrArg Complex.re (pair_multiplier_zero h (u - v) (T (u - v)) hn)
  have hdiff (I) : (∫ z in K, ‖uI I (u - v) z‖ ^ 2 ∂μ) = dist (L I u) (L I v) ^ 2 := by
    have he : uI I (u - v) = uI I u - uI I v := by
      funext z
      simp only [uI, map_sub, coeff_sub, Pi.sub_apply]
    rw [hvalueI, he, dist_eq_norm]
    change _ = ‖(hLp I u).toLp (uI I u) - (hLp I v).toLp (uI I v)‖ ^ 2
    rw [← MemLp.toLp_sub (hLp I u) (hLp I v)]
    exact ((hLp I u).sub (hLp I v)).norm_toLp_sq.symm
  rw [dist_eq_norm, ← map_sub]
  simpa only [← hdiff] using (hvalue (T (u - v))).2 hvanish

private theorem totallyBounded_dirac_unit_graph_ball_of_barPair_le
    (henergy : ∀ u : PolySection hw f,
      (∫ x, (u.barPair u x).re ∂(hw.weightedVolume f)) ≤ ‖dirac hw f u‖ ^ 2) :
    TotallyBounded {u : PolySection hw f | ‖u‖ ≤ 1 ∧ ‖dirac hw f u‖ ≤ 1} := by
  obtain ⟨k, e, h, hsupport, hsum⟩ := exists_multiplier_partition n X
  let s := {u : PolySection hw f | ‖u‖ ≤ 1 ∧ ‖dirac hw f u‖ ≤ 1}
  let T (i : Fin k) := multiplier hw f (h i)
  have hT (i : Fin k) : TotallyBounded (T i '' s) :=
    totallyBounded_image_multiplier_of_graph_bound henergy MeasureTheory.volume (e i) (h i)
      (hsupport i) (fun _ hu ↦ hu)
  have htb : TotallyBounded (id '' s) := by
    refine totallyBounded_image_of_dist_le_sum (f := fun i (u : PolySection hw f) ↦ T i u)
      hT (C := 1) fun u _ v _ ↦ ?_
    simp only [id_eq, dist_eq_norm, ← map_sub, one_mul]
    calc
      ‖u - v‖ = ‖∑ i, T i (u - v)‖ :=
        congrArg norm (sum_multiplier hw f h hsum (u - v)).symm
      _ ≤ ∑ i, ‖T i (u - v)‖ := norm_sum_le _ _
  simpa only [Set.image_id] using htb

/-- On a compact Kähler manifold, control of the antiholomorphic energy by
the Dirac energy gives total boundedness of the parity graph ball. -/
theorem totallyBounded_gradeDirac_unit_graph_ball_of_barPair_le
    (henergy : letI : MeasurableSpace X := borel X
      ∀ u : PolySection hw f,
        (∫ x, (u.barPair u x).re ∂(hw.weightedVolume f)) ≤ ‖dirac hw f u‖ ^ 2)
    (b : ℕ) :
    TotallyBounded {u : ↥(grade hw f b) | ‖u‖ ≤ 1 ∧ ‖gradeDirac hw f b u‖ ≤ 1} := by
  refine (totallyBounded_preimage isUniformEmbedding_subtype_val.isUniformInducing
    (totallyBounded_dirac_unit_graph_ball_of_barPair_le henergy)).subset ?_
  exact fun _ hu ↦ hu

/-- Rellich compactness in the weighted norm for either parity of the
smooth Dirac graph ball when `Ric + ddᶜ f = a • ω` and `0 ≤ a`. -/
theorem totallyBounded_gradeDirac_unit_graph_ball_of_ricci_add_ddC_eq {a : ℝ}
    (hw : IsPositiveForm w) (ha : 0 ≤ a)
    (hRic : hw.ricci + ddC n X f = a • w) (b : ℕ) :
    TotallyBounded {u : ↥(grade hw f b) |
      ‖u‖ ≤ 1 ∧ ‖gradeDirac hw f b u‖ ≤ 1} :=
  totallyBounded_gradeDirac_unit_graph_ball_of_barPair_le
    (integral_barPair_le_norm_sq_dirac_of_ricci_add_ddC_eq hw ha hRic) b

/-- The Kähler–Ricci shrinker specialization of
`totallyBounded_gradeDirac_unit_graph_ball_of_ricci_add_ddC_eq`. -/
theorem totallyBounded_gradeDirac_unit_graph_ball {a : ℝ}
    (hs : IsKahlerRicciShrinker w f a) (b : ℕ) :
    TotallyBounded {u : ↥(grade hs.positive f b) |
      ‖u‖ ≤ 1 ∧ ‖gradeDirac hs.positive f b u‖ ≤ 1} :=
  totallyBounded_gradeDirac_unit_graph_ball_of_ricci_add_ddC_eq
    hs.positive hs.scale_pos.le hs.equation b

end LeanGeometry.Kahler.PolySection
