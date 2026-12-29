module

public import LeanGeometry.Geometry.Kahler.DiracBochnerOperators
public import LeanGeometry.Geometry.Kahler.ChernSymmetry
import LeanGeometry.Geometry.Kahler.MetricConjugate
import LeanGeometry.Geometry.Kahler.InverseMetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! # Weighted and raised derivatives in a holomorphic chart

The weighted holomorphic derivatives commute with each other. On a Kähler chart the
antiholomorphic derivatives with raised indices do too. Their mixed commutator involves
the Chern connection and the Levi matrix of the log density.
When `Ric + ddᶜ f = a • ω`, the Levi matrix equals minus the scaled metric.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Complex Filter
open scoped ContDiff Manifold Matrix.Norms.Elementwise ComplexOrder Topology

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] {z : Fin n → ℂ} {u : (Fin n → ℂ) → F} {L : (Fin n → ℂ) → ℝ}
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X] {w : ↥(closedForms n X)}

section Weight

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}

/-- The curvature of the coordinate density `exp (-f) det g` is the Ricci form
plus `ddᶜ f`, with a minus sign for the log-density Hessian. -/
theorem IsPositiveForm.localDDC_chartLogWeight (hw : IsPositiveForm w)
    (f : C^∞⟮𝓘(ℝ, V), X; ℝ⟯) (e : Chart n X) (hz : z ∈ e.val.target) :
    localDDC (chartLogWeight w f e) z = -(hw.ricci + ddC n X f).val e z := by
  let D := fun y ↦ Real.log (metricMatrix w e y).det.re
  have hD : ContDiffAt ℝ ∞ D z :=
    (reCLM.contDiff.contDiffAt.comp z (metricMatrix_det_contDiffAt w e hz)).log
      (hw.det_pos e hz).ne'
  change localDDC (D - (f ∘ e.val.symm)) z =
    -(hw.ricci.val e z + (ddC n X f).val e z)
  rw [localDDC_sub (hD.of_le (by simp)) ((smooth_in_chart f e hz).of_le (by simp)),
    hw.ricci_apply e hz, ddC_apply f e hz]
  unfold D localDDC
  abel

/-- The log-density Levi matrix when the weighted Ricci form is a multiple
of the Kähler form. -/
theorem IsPositiveForm.chartLogWeight_levi_of_ricci_add_ddC_eq {a : ℝ}
    (hw : IsPositiveForm w) (hRic : hw.ricci + ddC n X f = a • w)
    (e : Chart n X) (hz : z ∈ e.val.target) :
    leviMatrix (fderiv ℝ (fderiv ℝ (chartLogWeight w f e)) z) =
      -(a • metricMatrix w e z) := by
  have h : localDDC (chartLogWeight w f e) z = ((-a) • w).val e z := by
    rw [hw.localDDC_chartLogWeight f e hz, hRic]
    change -(a • w.val e z) = (-a) • w.val e z
    exact (neg_smul a (w.val e z)).symm
  rw [← neg_smul, ← metricMatrix_smul]
  symm
  refine metricMatrix_eq_of_eval _ _ fun x y ↦ ?_
  rw [← h, localDDC, extDeriv_dC_eq
    ((hw.chartLogWeight_smooth f e hz).of_le (by simp)), dotProduct_leviMatrix]

/-- The log-density Levi matrix of a Kähler–Ricci shrinker. -/
theorem IsKahlerRicciShrinker.chartLogWeight_levi [T3Space X] {a : ℝ}
    (hs : IsKahlerRicciShrinker w f a) (e : Chart n X) (hz : z ∈ e.val.target) :
    leviMatrix (fderiv ℝ (fderiv ℝ (chartLogWeight w f e)) z) =
      -(a • metricMatrix w e z) :=
  hs.positive.chartLogWeight_levi_of_ricci_add_ddC_eq hs.equation e hz

end Weight

private theorem partial_smul {c : V → ℂ}
    (hc : DifferentiableAt ℝ c z) (hu : DifferentiableAt ℝ u z) (v : V) :
    wirtinger (fun y ↦ c y • u y) z v =
      wirtinger c z v • u z + c z • wirtinger u z v := by
  unfold wirtinger
  rw [fderiv_fun_smul hc hu]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul]
  module

/-- Weighted product rule. The weight appears once, on the vector factor. -/
theorem weightedPartial_smul (L : V → ℝ) (i : Fin n) {c : V → ℂ}
    (hc : DifferentiableAt ℝ c z) (hu : DifferentiableAt ℝ u z) :
    weightedPartial L i (fun y ↦ c y • u y) z =
      wirtinger c z (Pi.single i 1) • u z + c z • weightedPartial L i u z := by
  unfold weightedPartial
  rw [partial_smul hc hu, smul_add, add_assoc, smul_comm (c z)]

private theorem bar_smul {c : V → ℂ}
    (hc : DifferentiableAt ℝ c z) (hu : DifferentiableAt ℝ u z) (v : V) :
    wirtingerBar (fun y ↦ c y • u y) z v =
      wirtingerBar c z v • u z + c z • wirtingerBar u z v := by
  unfold wirtingerBar
  rw [fderiv_fun_smul hc hu]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul]
  module

omit [IsScalarTower ℝ ℂ F] in
private theorem partial_add {v : V → F}
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) (x : V) :
    wirtinger (fun y ↦ u y + v y) z x = wirtinger u z x + wirtinger v z x := by
  unfold wirtinger
  rw [fderiv_fun_add hu hv]
  simp only [_root_.add_apply, smul_add, add_sub_add_comm]

omit [IsScalarTower ℝ ℂ F] in
private theorem bar_add {v : V → F}
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) (x : V) :
    wirtingerBar (fun y ↦ u y + v y) z x = wirtingerBar u z x + wirtingerBar v z x := by
  unfold wirtingerBar
  rw [fderiv_fun_add hu hv]
  simp only [_root_.add_apply, smul_add]
  exact add_add_add_comm _ _ _ _

private theorem partial_comm (hu : ContDiffAt ℝ 2 u z) (x y : V) :
    wirtinger (fun t ↦ wirtinger u t x) z y =
      wirtinger (fun t ↦ wirtinger u t y) z x := by
  have hs := hu.isSymmSndFDerivAt (by simp)
  rw [wirtinger, fderiv_wirtinger_apply hu, fderiv_wirtinger_apply hu]
  conv_rhs => rw [wirtinger, fderiv_wirtinger_apply hu, fderiv_wirtinger_apply hu,
    hs.eq x y, hs.eq x (I • y), hs.eq (I • x) y, hs.eq (I • x) (I • y)]
  module

private theorem bar_comm (hu : ContDiffAt ℝ 2 u z) (x y : V) :
    wirtingerBar (fun t ↦ wirtingerBar u t x) z y =
      wirtingerBar (fun t ↦ wirtingerBar u t y) z x := by
  have hs := hu.isSymmSndFDerivAt (by simp)
  rw [wirtingerBar, fderiv_wirtingerBar_apply hu, fderiv_wirtingerBar_apply hu]
  conv_rhs => rw [wirtingerBar, fderiv_wirtingerBar_apply hu, fderiv_wirtingerBar_apply hu,
    hs.eq x y, hs.eq x (I • y), hs.eq (I • x) y, hs.eq (I • x) (I • y)]
  module

private theorem mixed_comm (hu : ContDiffAt ℝ 2 u z) (x y : V) :
    wirtingerBar (fun t ↦ wirtinger u t x) z y =
      wirtinger (fun t ↦ wirtingerBar u t y) z x := by
  have hs := hu.isSymmSndFDerivAt (by simp)
  rw [wirtingerBar, fderiv_wirtinger_apply hu, fderiv_wirtinger_apply hu,
    wirtinger, fderiv_wirtingerBar_apply hu, fderiv_wirtingerBar_apply hu,
    hs.eq x y, hs.eq x (I • y), hs.eq (I • x) y, hs.eq (I • x) (I • y)]
  module

/-- Conjugating the holomorphic derivative by a density preserves commutation. -/
theorem weightedPartial_comm (hL : ContDiffAt ℝ 2 L z) (hu : ContDiffAt ℝ 2 u z)
    (i k : Fin n) :
    weightedPartial L i (weightedPartial L k u) z =
      weightedPartial L k (weightedPartial L i u) z := by
  have hc : ContDiffAt ℝ 2 (fun y ↦ (L y : ℂ)) z :=
    ofRealCLM.contDiff.contDiffAt.comp z hL
  have hd := hu.differentiableAt (by simp)
  have h (i : Fin n) (v : V) :
      wirtinger (weightedPartial L i u) z v =
        wirtinger (fun y ↦ wirtinger u y (Pi.single i 1)) z v +
        (wirtinger (fun y ↦ wirtinger (fun t ↦ (L t : ℂ)) y (Pi.single i 1)) z v • u z +
          wirtinger (fun t ↦ (L t : ℂ)) z (Pi.single i 1) • wirtinger u z v) := by
    unfold weightedPartial
    rw [partial_add (differentiableAt_wirtinger hu _)
      ((differentiableAt_wirtinger hc _).fun_smul hd),
      partial_smul (differentiableAt_wirtinger hc _) hd]
  conv_lhs => rw [weightedPartial]
  conv_rhs => rw [weightedPartial]
  rw [h, h, partial_comm hu, partial_comm hc]
  unfold weightedPartial
  module

private theorem bar_weightedPartial (hL : ContDiffAt ℝ 2 L z) (hu : ContDiffAt ℝ 2 u z)
    (j k : Fin n) :
    wirtingerBar (weightedPartial L k u) z (Pi.single j 1) =
      weightedPartial L k (fun y ↦ wirtingerBar u y (Pi.single j 1)) z +
      leviMatrix (fderiv ℝ (fderiv ℝ L) z) j k • u z := by
  have hc : ContDiffAt ℝ 2 (fun y ↦ (L y : ℂ)) z :=
    ofRealCLM.contDiff.contDiffAt.comp z hL
  have hd := hu.differentiableAt (by simp)
  unfold weightedPartial
  rw [bar_add (differentiableAt_wirtinger hu _) ((differentiableAt_wirtinger hc _).fun_smul hd),
    bar_smul (differentiableAt_wirtinger hc _) hd, mixed_comm hu,
    leviMatrix_eq_wirtingerBar_wirtinger hL]
  abel

omit [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
private theorem sum_matrix_smul (A B : M) (v : Fin n → F) (i : Fin n) :
    (∑ j, A i j • ∑ k, B j k • v k) = ∑ k, (A * B) i k • v k := by
  simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

omit [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
private theorem sum_inverse (A B : M) (h : A * B = 1) (v : Fin n → F) (i : Fin n) :
    (∑ j, A i j • ∑ k, B j k • v k) = v i := by
  rw [sum_matrix_smul, h]
  simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

omit [IsScalarTower ℝ ℂ F] in
/-- Lowering a raised derivative gives back the original Wirtinger derivative. -/
theorem IsPositiveForm.metric_raisedBar (hw : IsPositiveForm w) (e : Chart n X)
    (hz : z ∈ e.val.target) (u : V → F) (j : Fin n) :
    (∑ i, metricMatrix w e z j i • raisedBar (metricMatrix w e) i u z) =
      wirtingerBar u z (Pi.single j 1) := by
  have hi := isUnit_iff_ne_zero.mpr (hw.posDef e hz).det_pos.ne'
  exact sum_inverse _ _ (Matrix.mul_nonsing_inv _ hi)
    (fun i ↦ wirtingerBar u z (Pi.single i 1)) j

private theorem bar_lower (hw : IsPositiveForm w) (e : Chart n X)
    (hz : z ∈ e.val.target) (hu : ContDiffAt ℝ 2 u z) (j k : Fin n) :
    let G := metricMatrix w e
    wirtingerBar (fun y ↦ wirtingerBar u y (Pi.single j 1)) z (Pi.single k 1) =
      (∑ i, wirtingerBar G z (Pi.single k 1) j i • raisedBar G i u z) +
      ∑ i, G z j i • wirtingerBar (raisedBar G i u) z (Pi.single k 1) := by
  intro G
  let Y (i : Fin n) (y : V) := G y j i • raisedBar G i u y
  have he : (fun y ↦ wirtingerBar u y (Pi.single j 1)) =ᶠ[𝓝 z] fun y ↦ ∑ i, Y i y :=
    (e.val.open_target.eventually_mem hz).mono fun _ hy ↦ (hw.metric_raisedBar e hy u j).symm
  have hG : DifferentiableAt ℝ G z := (metricMatrix_smooth w e hz).differentiableAt (by simp)
  have hY (i : Fin n) : DifferentiableAt ℝ (Y i) z :=
    (differentiableAt_matrix_entry hG j i).smul (hw.raisedBar_differentiableAt e hz hu i)
  have h (v : V) : wirtingerBar (fun y ↦ wirtingerBar u y (Pi.single j 1)) z v =
      ∑ i, wirtingerBar (Y i) z v := by
    rw [wirtingerBar, he.fderiv_eq, fderiv_fun_sum (fun i _ ↦ hY i)]
    simp only [wirtingerBar, _root_.sum_apply, Finset.smul_sum, ← Finset.sum_add_distrib]
  rw [h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  unfold Y
  rw [bar_smul (differentiableAt_matrix_entry hG j i)
    (hw.raisedBar_differentiableAt e hz hu i), wirtingerBar_apply hG]

/-- The raised derivatives commute. The derivative of the lowering matrix
is symmetric in the two antiholomorphic indices by closedness of the form. -/
theorem IsPositiveForm.raisedBar_comm (hw : IsPositiveForm w) (e : Chart n X)
    (hz : z ∈ e.val.target) (hu : ContDiffAt ℝ 2 u z) (i k : Fin n) :
    let G := metricMatrix w e
    raisedBar G i (raisedBar G k u) z = raisedBar G k (raisedBar G i u) z := by
  intro G
  let B (j l : Fin n) := ∑ s, G z j s • wirtingerBar (raisedBar G s u) z (Pi.single l 1)
  have hB (j l : Fin n) : B j l = B l j := by
    have h := bar_comm hu (Pi.single j 1) (Pi.single l 1)
    rw [bar_lower hw e hz hu j l, bar_lower hw e hz hu l j] at h
    simp only [metricMatrix_wirtingerBar w e hz, conjTranspose_apply,
      metricMatrix_wirtinger_symm w e hz l j] at h
    exact add_left_cancel h
  have hi := isUnit_iff_ne_zero.mpr (hw.posDef e hz).det_pos.ne'
  have hr (p q : Fin n) : raisedBar G p (raisedBar G q u) z =
      ∑ l, (G z)⁻¹ p l • ∑ j, (G z)⁻¹ q j • B j l := by
    unfold raisedBar
    refine Finset.sum_congr rfl fun l _ ↦ congrArg (_ • ·) ?_
    exact (sum_inverse _ _ (Matrix.nonsing_inv_mul _ hi)
      (fun s ↦ wirtingerBar (raisedBar G s u) z (Pi.single l 1)) q).symm
  rw [hr, hr]
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hB, smul_comm]

private theorem partial_lower (hw : IsPositiveForm w) (e : Chart n X)
    (hz : z ∈ e.val.target) (hu : ContDiffAt ℝ 2 u z) (L : V → ℝ) (j k : Fin n) :
    let G := metricMatrix w e
    weightedPartial L k (fun y ↦ wirtingerBar u y (Pi.single j 1)) z =
      (∑ i, wirtinger G z (Pi.single k 1) j i • raisedBar G i u z) +
      ∑ i, G z j i • weightedPartial L k (raisedBar G i u) z := by
  intro G
  let Y (i : Fin n) (y : V) := G y j i • raisedBar G i u y
  have he : (fun y ↦ wirtingerBar u y (Pi.single j 1)) =ᶠ[𝓝 z] fun y ↦ ∑ i, Y i y :=
    (e.val.open_target.eventually_mem hz).mono fun _ hy ↦ (hw.metric_raisedBar e hy u j).symm
  have hG : DifferentiableAt ℝ G z := (metricMatrix_smooth w e hz).differentiableAt (by simp)
  have hY (i : Fin n) : DifferentiableAt ℝ (Y i) z :=
    (differentiableAt_matrix_entry hG j i).smul (hw.raisedBar_differentiableAt e hz hu i)
  have h : weightedPartial L k (fun y ↦ wirtingerBar u y (Pi.single j 1)) z =
      ∑ i, weightedPartial L k (Y i) z := by
    unfold weightedPartial wirtinger
    rw [he.fderiv_eq, he.self_of_nhds, fderiv_fun_sum (fun i _ ↦ hY i)]
    simp only [_root_.sum_apply, Finset.smul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
  rw [h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  unfold Y weightedPartial
  rw [partial_smul (differentiableAt_matrix_entry hG j i)
    (hw.raisedBar_differentiableAt e hz hu i), wirtinger_apply hG, smul_add, add_assoc]
  rw [smul_comm (G z j i)]

/-- The commutator of the weighted and raised derivatives for `Ric + ddᶜ f = a • ω`.
Symmetry of the holomorphic metric derivatives places the free index of the
Chern symbol in the position used for the connection on exterior powers. -/
theorem IsPositiveForm.weightedPartial_raisedBar_of_ricci_add_ddC_eq [IsManifold 𝓘(ℂ, V) ω X]
    {f : C^∞⟮𝓘(ℝ, V), X; ℝ⟯} {a : ℝ} (hw : IsPositiveForm w)
    (hRic : hw.ricci + ddC n X f = a • w)
    (e : Chart n X) (hz : z ∈ e.val.target) (hu : ContDiffAt ℝ 2 u z) (i k : Fin n) :
    let G := metricMatrix w e
    let L := chartLogWeight w f e
    weightedPartial L k (raisedBar G i u) z - raisedBar G i (weightedPartial L k u) z =
      (if k = i then (a : ℂ) • u z else 0) -
        ∑ l, chernSymbol w e z l i k • raisedBar G l u z := by
  intro G L
  have hL : ContDiffAt ℝ 2 L z := (hw.chartLogWeight_smooth f e hz).of_le (by simp)
  have hi : IsUnit (G z).det := isUnit_iff_ne_zero.mpr (hw.posDef e hz).det_pos.ne'
  have h (j : Fin n) :
      wirtingerBar (weightedPartial L k u) z (Pi.single j 1) =
        (∑ l, wirtinger G z (Pi.single k 1) j l • raisedBar G l u z) +
        (∑ l, G z j l • weightedPartial L k (raisedBar G l u) z) -
        G z j k • ((a : ℂ) • u z) := by
    rw [bar_weightedPartial hL hu, hw.chartLogWeight_levi_of_ricci_add_ddC_eq hRic e hz,
      partial_lower hw e hz hu, Matrix.neg_apply, Matrix.smul_apply,
      Complex.real_smul, neg_smul, mul_smul, sub_eq_add_neg, smul_comm (a : ℂ)]
  have he : (∑ j, (G z)⁻¹ i j • (G z j k • ((a : ℂ) • u z))) =
      if k = i then (a : ℂ) • u z else 0 := by
    simp only [smul_smul _ _ ((a : ℂ) • u z)]
    rw [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.nonsing_inv_mul _ hi, Matrix.one_apply,
      ite_smul, one_smul, zero_smul]
    exact if_congr eq_comm rfl rfl
  have hΓ (l : Fin n) : ((G z)⁻¹ * wirtinger G z (Pi.single k 1)) i l =
      chernSymbol w e z l i k := by
    simp only [G, chernSymbol, Matrix.mul_apply, metricMatrix_wirtinger_symm w e hz k l]
  have he' : raisedBar G i (weightedPartial L k u) z =
      (∑ l, chernSymbol w e z l i k • raisedBar G l u z) +
        weightedPartial L k (raisedBar G i u) z - (if k = i then (a : ℂ) • u z else 0) := by
    rw [raisedBar]
    simp only [h, smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      he, sum_inverse _ _ (Matrix.nonsing_inv_mul _ hi)
        (fun l ↦ weightedPartial L k (raisedBar G l u) z),
      sum_matrix_smul _ (wirtinger G z (Pi.single k 1)) (fun l ↦ raisedBar G l u z), hΓ]
  rw [he']
  abel

/-- The Kähler–Ricci shrinker specialization of
`IsPositiveForm.weightedPartial_raisedBar_of_ricci_add_ddC_eq`. -/
theorem IsKahlerRicciShrinker.weightedPartial_raisedBar [IsManifold 𝓘(ℂ, V) ω X]
    [T3Space X] {f : C^∞⟮𝓘(ℝ, V), X; ℝ⟯} {a : ℝ} (hs : IsKahlerRicciShrinker w f a)
    (e : Chart n X) (hz : z ∈ e.val.target) (hu : ContDiffAt ℝ 2 u z) (i k : Fin n) :
    let G := metricMatrix w e
    let L := chartLogWeight w f e
    weightedPartial L k (raisedBar G i u) z - raisedBar G i (weightedPartial L k u) z =
      (if k = i then (a : ℂ) • u z else 0) -
        ∑ l, chernSymbol w e z l i k • raisedBar G l u z :=
  IsPositiveForm.weightedPartial_raisedBar_of_ricci_add_ddC_eq hs.positive hs.equation e hz hu i k

end LeanGeometry.Kahler
