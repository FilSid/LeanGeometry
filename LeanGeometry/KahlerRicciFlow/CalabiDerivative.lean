module

public import LeanGeometry.KahlerRicciFlow.CalabiInvariant
import all LeanGeometry.Geometry.Kahler.CurvatureChange
import all LeanGeometry.Geometry.Kahler.TraceDivergence
import LeanGeometry.Geometry.Kahler.ChartNorm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Calabi energy and first spatial derivatives

For Tosatti, KAWA Theorem 3.11, and Sherman–Weinkove, §2, the tensor
$\nabla^b g$ has three inverse-metric weights. Testing against an explicit
dual tensor controls every coordinate without a lower metric bound.
We recover the real derivative of the alternating form and exhibit its
square in the trace heat inequality. A local pointwise bound on the
Calabi energy itself is still needed.
-/

public section
namespace KAWA
open Matrix Complex Set Filter
open scoped Manifold Topology ContDiff ComplexOrder MatrixOrder Matrix.Norms.Elementwise
variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "V" => (Fin n → ℂ)

private noncomputable def pair (G : Mat) (A B : Fin n → Mat) : ℂ :=
  ∑ k, ∑ l, G⁻¹ k l * (G⁻¹ * ((B l)ᴴ * G⁻¹ * A k)).trace

private noncomputable def dual (G : Mat) (r i j : Fin n) (c : ℂ) (l : Fin n) : Mat :=
  G r l • (G * Matrix.single i j c * G)

private theorem pair_dual {G : Mat} (hG : G.PosDef) (A : Fin n → Mat)
    (r i j : Fin n) (c : ℂ) :
    pair G A (dual G r i j c) = star c * A r i j := by
  have hi := isUnit_iff_ne_zero.mpr hG.det_pos.ne'
  have h (k l : Fin n) :
      G⁻¹ k l * (G⁻¹ * ((dual G r i j c l)ᴴ * G⁻¹ * A k)).trace =
        (G⁻¹ k l * G l r) * (star c * A k i j) := by
    rw [dual, conjTranspose_smul, hG.isHermitian.apply, conjTranspose_mul, conjTranspose_mul,
      hG.isHermitian.eq, conjTranspose_single, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, trace_smul, ← Matrix.mul_assoc G, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv_cancel_right _ _ hi, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hi, Matrix.one_mul, trace_single_mul, smul_eq_mul, smul_eq_mul,
      mul_assoc]
  unfold pair
  simp only [h, ← Finset.sum_mul, ← Matrix.mul_apply, Matrix.nonsing_inv_mul _ hi]
  simp [Matrix.one_apply]

private theorem pair_swap {G : Mat} (hG : G.PosDef) (A B : Fin n → Mat) :
    pair G B A = star (pair G A B) := by
  unfold pair
  rw [Finset.sum_comm]
  simp only [star_sum, star_mul, hG.inv.isHermitian.apply, ← trace_conjTranspose,
    conjTranspose_mul, conjTranspose_conjTranspose, hG.inv.isHermitian.eq]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [trace_mul_comm G⁻¹, mul_comm]
  simp only [Matrix.mul_assoc]

private theorem dual_apply (G : Mat) (r i j : Fin n) (c : ℂ) :
    dual G r i j c r i j = G r r * (G i i * c * G j j) := by
  simp [dual, Matrix.mul_apply, Matrix.single, ite_and]

private theorem pair_sub (G : Mat) (A B : Fin n → Mat) :
    traceTensorSquare G G (A - B) =
    traceTensorSquare G G A - pair G A B - (pair G B A - pair G B B) := by
  simp only [traceTensorSquare, pair, Pi.sub_apply, conjTranspose_sub,
    Matrix.sub_mul, trace_sub, mul_sub, Finset.sum_sub_distrib]

/-- Each coordinate of the three-tensor is controlled by its squared norm
and three diagonal metric entries. No lower eigenvalue bound is needed. -/
theorem norm_sq_le_traceTensorSquare_mul_diag {G : Mat} (hG : G.PosDef)
    (A : Fin n → Mat) (r i j : Fin n) :
    ‖A r i j‖ ^ 2 ≤ (traceTensorSquare G G A).re *
      ((G r r).re * (G i i).re * (G j j).re) := by
  let d := (G r r).re * (G i i).re * (G j j).re
  have hp (k : Fin n) : 0 < (G k k).re := (Complex.pos_iff.mp hG.diag_pos).1
  have he (k : Fin n) : ((G k k).re : ℂ) = G k k :=
    Complex.ext rfl (Complex.pos_iff.mp hG.diag_pos).2
  have hd : 0 < d := mul_pos (mul_pos (hp r) (hp i)) (hp j)
  let c := A r i j / (d : ℂ)
  have hc : dual G r i j c r i j = A r i j := by
    rw [dual_apply, show G r r * (G i i * c * G j j) = c * d by
      dsimp only [d]
      rw [ofReal_mul, ofReal_mul, he, he, he]
      ring]
    exact div_mul_cancel₀ _ (ofReal_ne_zero.mpr hd.ne')
  have hs := (Complex.nonneg_iff.mp (traceTensorSquare_nonneg hG hG
    (A - dual G r i j c))).1
  have ht : star c * A r i j = ((‖A r i j‖ ^ 2 / d : ℝ) : ℂ) := by
    dsimp only [c]
    rw [star_div₀, Complex.star_def, conj_ofReal, div_mul_eq_mul_div,
      mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ofReal_div]
  rw [pair_sub, pair_swap hG A, pair_dual hG A, pair_dual hG, hc, ht,
    Complex.star_def, conj_ofReal, sub_self, sub_zero, sub_re, ofReal_re] at hs
  exact (div_le_iff₀ hd).mp (sub_nonneg.mp hs)

private theorem sum_bound {E : Type*} [NormedAddCommGroup E] {a : Fin n → E} {C : ℝ}
    (ha : ∀ i, ‖a i‖ ≤ C) : ‖∑ i, a i‖ ≤ n * C := by
  refine (norm_sum_le _ _).trans ?_
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ ha i))

private theorem mul_bound (A B : Mat) : ‖A * B‖ ≤ n * (‖A‖ * ‖B‖) := by
  refine (Matrix.norm_le_iff (by positivity)).mpr fun i j ↦ ?_
  rw [Matrix.mul_apply]
  refine sum_bound fun k ↦ ?_
  rw [norm_mul]
  exact mul_le_mul (Matrix.norm_apply_le_norm _) (Matrix.norm_apply_le_norm _)
    (norm_nonneg _) (norm_nonneg _)

private theorem pairing_bound (A : Mat) {u v : V} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖2 * (star u ⬝ᵥ (A *ᵥ v)).im‖ ≤ 2 * (n * (n * ‖A‖)) := by
  rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans ?_) zero_le_two
  unfold dotProduct
  refine sum_bound fun i ↦ ?_
  rw [norm_mul, Pi.star_apply, norm_star]
  refine (mul_le_of_le_one_left (norm_nonneg _) ((norm_le_pi_norm u i).trans hu)).trans ?_
  change ‖∑ j, A i j * v j‖ ≤ _
  refine sum_bound fun j ↦ ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) ((norm_le_pi_norm v j).trans hv)).trans
    (Matrix.norm_apply_le_norm _)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {b : ↥(closedForms n X)}

private theorem matrix_bound (g : ↥(closedForms n X)) (e : Chart n X) (z : V) :
    ‖metricMatrix g e z‖ ≤ ‖g.val e z‖ := by
  refine (Matrix.norm_le_iff (norm_nonneg _)).mpr fun i j ↦ ?_
  have h (v : V) (hv : ‖v‖ = 1) :
      ‖g.val e z ![Pi.single i 1,v]‖ ≤ ‖g.val e z‖ := by
    have hm (l : Fin 2) : ‖(![Pi.single i 1,v] : Fin 2 → V) l‖ ≤ (fun _ ↦ (1 : ℝ)) l := by
      fin_cases l <;> simp [Pi.norm_single,hv]
    simpa using (g.val e z).le_opNorm_mul_prod_of_le hm
  let v : V := Pi.single j 1
  have hv : ‖v‖ = 1 := by simp [v,Pi.norm_single]
  have h₁ := h v hv
  have h₂ := h (I • v) (by simp [norm_smul,hv])
  simp only [metricMatrix, Matrix.of_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    norm_div, norm_div, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith only [h₁,h₂]

private theorem matrix_derivative_bound (g : ↥(closedForms n X)) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) {C : ℝ}
    (hC : ∀ i, ‖wirtinger (metricMatrix g e) z (Pi.single i 1)‖ ≤ C)
    {v : V} (hv : ‖v‖ = 1) : ‖fderiv ℝ (metricMatrix g e) z v‖ ≤ 2 * (n * C) := by
  let G := metricMatrix g e
  have h : wirtinger G z v = ∑ i, v i • wirtinger G z (Pi.single i 1) := by
    conv_lhs => arg 3; rw [← basis_expansion v]
    simp only [← wirtinger_linear]
    simp only [wirtinger, Finset.smul_sum, map_sum, ← Finset.sum_sub_distrib]
  have h' : ‖wirtinger G z v‖ ≤ n * C := by
    rw [h]
    refine sum_bound fun i ↦ ?_
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((norm_le_pi_norm v i).trans hv.le)).trans
      (hC i)
  have he : fderiv ℝ G z v = wirtinger G z v + wirtingerBar G z v := by
    rw [wirtinger, wirtingerBar, ← smul_add, sub_add_add_cancel, ← two_smul ℂ,
      inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]
    rfl
  change ‖fderiv ℝ G z v‖ ≤ _
  rw [he, metricMatrix_wirtingerBar g e hz]
  apply (norm_add_le _ _).trans
  rw [Matrix.norm_conjTranspose, two_mul]
  exact add_le_add h' h'

private theorem chart_derivative_bound (g : ↥(closedForms n X)) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) {C : ℝ} (hc : 0 ≤ C)
    (hC : ∀ i, ‖wirtinger (metricMatrix g e) z (Pi.single i 1)‖ ≤ C) :
    ‖iteratedFDeriv ℝ 1 (g.val e) z‖ ≤ 2 * (n * (n * (2 * (n * C)))) := by
  rw [norm_iteratedFDeriv_one]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro d hd
  apply ContinuousAlternatingMap.opNorm_le_bound _ (by positivity)
  intro m
  let y := fun i ↦ ‖m i‖⁻¹ • m i
  have hy (i : Fin 2) : ‖y i‖ ≤ 1 := by
    by_cases h : m i = 0
    · simp only [y,h,smul_zero,norm_zero,zero_le_one]
    exact (norm_smul_inv_norm (𝕜 := ℝ) h).le
  have hr : (fun i ↦ ‖m i‖ • y i) = m := by
    funext i
    by_cases h : m i = 0
    · simp [h]
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr h) _
  have h : ‖fderiv ℝ (g.val e) z d y‖ ≤ 2 * (n * (n * (2 * (n * C)))) := by
    have hy' : y = ![y 0,y 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hy', metric_derivative_eval g e hz]
    apply (pairing_bound _ (hy 0) (hy 1)).trans
    have ht := matrix_derivative_bound g e hz hC hd
    gcongr
  have he := (fderiv ℝ (g.val e) z d).map_smul_univ (fun i ↦ ‖m i‖) y
  rw [hr] at he
  have hn : 0 ≤ ∏ i, ‖m i‖ := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg hn,mul_comm]
  exact mul_le_mul_of_nonneg_right h hn

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [CompactSpace X] [T2Space X]
  {g : ↥(closedForms n X)}

private theorem relative_bound (hg : IsKahler g) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (r : Fin n) :
    ‖relativeMetricDerivative b g e z r‖ ≤
      Real.sqrt (calabiEnergy b g e z * ‖metricMatrix g e z‖ ^ 3) := by
  have hG := metricMatrix_posDef hg e hz
  let G := metricMatrix g e z
  have hn (k : Fin n) : 0 ≤ (G k k).re := (Complex.pos_iff.mp hG.diag_pos).1.le
  have hu (k : Fin n) : (G k k).re ≤ ‖G‖ :=
    (Complex.re_le_norm _).trans (Matrix.norm_apply_le_norm _)
  refine (Matrix.norm_le_iff (Real.sqrt_nonneg _)).mpr fun i j ↦
    Real.le_sqrt_of_sq_le ((norm_sq_le_traceTensorSquare_mul_diag hG _ _ _ _).trans
      (mul_le_mul_of_nonneg_left ?_ (calabiEnergy_nonneg hg e hz)))
  rw [pow_succ, sq]
  exact mul_le_mul (mul_le_mul (hu r) (hu i) (hn _) (norm_nonneg _)) (hu j)
    (hn _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

private theorem add_sqrt_bound {x y a b E : ℝ} (hx : 0 ≤ x)
    (ha : 0 ≤ a) (hE : 0 ≤ E) (h : x ≤ y * (Real.sqrt (E * a) + b)) :
    x ^ 2 ≤ (1 + 2 * y ^ 2 * (a + b ^ 2)) * (1 + E) := by
  have hsq := Real.sq_sqrt (mul_nonneg hE ha)
  have hsum : (Real.sqrt (E * a) + b) ^ 2 ≤ 2 * (E * a + b ^ 2) := by
    nlinarith only [hsq, sq_nonneg (Real.sqrt (E * a) - b)]
  calc
    _ ≤ (y * (Real.sqrt (E * a) + b)) ^ 2 := pow_le_pow_left₀ hx h _
    _ = y ^ 2 * (Real.sqrt (E * a) + b) ^ 2 := mul_pow _ _ _
    _ ≤ y ^ 2 * (2 * (E * a + b ^ 2)) := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ ≤ _ := by
      nlinarith only [hE, mul_nonneg (sq_nonneg y) ha,
        mul_nonneg (mul_nonneg (sq_nonneg y) (sq_nonneg b)) hE]

/-- One compact-chart constant works for every Kähler metric satisfying
the upper comparison at the evaluation point. -/
theorem exists_chart_derivative_sq_bound_of_metric_upper (hb : IsKahler b)
    (e : Chart n X) {K : Set V} (hK : IsCompact K) (hs : K ⊆ e.val.target)
    {N : ℝ} (hN : 0 < N) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : ↥(closedForms n X), IsKahler g → ∀ z ∈ K,
      (∀ v : V, g.val e z ![v,I • v] ≤ N * b.val e z ![v,I • v]) →
      ‖iteratedFDeriv ℝ 1 (g.val e) z‖ ^ 2 ≤ C * (1 + calabiEnergy b g e z) := by
  have hc : ContinuousOn (b.val e) K := fun z hz ↦
    (b.property.2.1 e z (hs hz)).1.continuousAt.continuousWithinAt
  have hd : ContinuousOn (chernSymbol b e) K := by
    intro z hz
    exact (continuousAt_pi.mpr fun r ↦
      (chernSymbol_differentiableAt hb e (hs hz) r).continuousAt).continuousWithinAt
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hc
  obtain ⟨L,hL⟩ := hK.exists_bound_of_continuousOn hd
  let P := N * |M|
  have hp : 0 ≤ P := mul_nonneg hN.le (abs_nonneg _)
  refine ⟨1 + 2 * (2 * (n * (n * (2 * (n : ℝ))))) ^ 2 *
    (P ^ 3 + (n * (P * |L|)) ^ 2), by positivity, ?_⟩
  intro g hg z hz hu
  have he := calabiEnergy_nonneg (b := b) hg e (hs hz)
  let B := Real.sqrt (calabiEnergy b g e z * P ^ 3) + n * (P * |L|)
  have hB : 0 ≤ B := by unfold B; positivity
  have hG : ‖metricMatrix g e z‖ ≤ P :=
    (matrix_bound g e z).trans ((chartNorm_le_of_metric_upper hg e (hs hz) hN hu).trans
      (mul_le_mul_of_nonneg_left ((hM z hz).trans (le_abs_self M)) hN.le))
  apply add_sqrt_bound (norm_nonneg _) (pow_nonneg hp 3) he
  simp only [mul_assoc]
  refine chart_derivative_bound g e (hs hz) hB fun i ↦ ?_
  have hA := relative_bound (b := b) hg e (hs hz) i
  have hΓ : ‖chernSymbol b e z i‖ ≤ |L| :=
    (norm_le_pi_norm _ i).trans ((hL z hz).trans (le_abs_self L))
  rw [← sub_add_cancel (wirtinger _ _ _) (metricMatrix g e z * chernSymbol b e z i)]
  refine (norm_add_le _ _).trans (add_le_add (hA.trans (Real.sqrt_le_sqrt ?_))
    ((mul_bound _ _).trans ?_))
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hG _) he
  · exact mul_le_mul_of_nonneg_left (mul_le_mul hG hΓ (norm_nonneg _) hp) (Nat.cast_nonneg _)

/-- A bound on Calabi energy gives a first derivative bound independent of
the particular metric, the time interval, and the initial data. -/
theorem exists_chart_derivative_bound_of_calabiEnergy (hb : IsKahler b)
    (e : Chart n X) {K : Set V} (hK : IsCompact K) (hs : K ⊆ e.val.target)
    {N : ℝ} (hN : 0 < N) (E : ℝ) :
    ∃ C : ℝ, ∀ g : ↥(closedForms n X), IsKahler g → ∀ z ∈ K,
      (∀ v : V, g.val e z ![v,I • v] ≤ N * b.val e z ![v,I • v]) →
      calabiEnergy b g e z ≤ E → ‖iteratedFDeriv ℝ 1 (g.val e) z‖ ≤ C := by
  obtain ⟨C,hC,H⟩ := exists_chart_derivative_sq_bound_of_metric_upper hb e hK hs hN
  refine ⟨Real.sqrt (C * (1 + E)), ?_⟩
  intro g hg z hz hu he
  exact Real.le_sqrt_of_sq_le ((H g hg z hz hu).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right he _) hC.le))

/-- The trace heat inequality controls the square of the first chart
derivative of the evolving two-form, including at time zero. Comparison
is needed only on the prescribed set. The constants precede the choices
of initial metric, solution and terminal time. -/
theorem trace_heat_chart_derivative_on (hb : IsKahler b)
    (e : Chart n X) {K : Set V} (hK : IsCompact K) (hs : K ⊆ e.val.target)
    {N : ℝ} (hN : 0 < N) :
    ∃ D C : ℝ, 0 < D ∧ 0 < C ∧ ∀ (U : Set X) (w₀ : ↥(closedForms n X)) (T : ℝ)
      (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow w₀ w T),
      (∀ t ∈ Ico 0 T, ∀ (f : Chart n X) y, y ∈ f.val.target → f.val.symm y ∈ U →
        ∀ v : V, N⁻¹ * b.val f y ![v, I • v] ≤ (w t).val f y ![v, I • v] ∧
          (w t).val f y ![v, I • v] ≤ N * b.val f y ![v, I • v]) →
      ∀ t (ht : t ∈ Ico 0 T), ∀ z ∈ K, e.val.symm z ∈ U →
        let x := e.val.symm z
        derivWithin (fun s ↦ metricTrace hb (w s) x) (Ico 0 T) t -
          complexLaplacian (hw.2.2.choose t ht) (metricTrace hb (w t)) x +
          ‖iteratedFDeriv ℝ 1 ((w t).val e) z‖ ^ 2 / D ≤ C := by
  obtain ⟨C,hC,H⟩ := trace_heat_calabiFunction_on hb hN
  obtain ⟨A,hA,H'⟩ := exists_chart_derivative_sq_bound_of_metric_upper hb e hK hs hN
  let B := N * n + 1
  have hB : 1 ≤ B := le_add_of_nonneg_left (by positivity)
  have hp : 0 < B := one_pos.trans_le hB
  refine ⟨A * B, C + 1, mul_pos hA hp, add_pos_of_nonneg_of_pos hC one_pos, ?_⟩
  intro U w₀ T w hw hc t ht z hz hu x
  have hg := hw.2.2.choose t ht
  have h := H U w₀ T w hw hc t ht (e.val.symm z) hu
  dsimp only at h
  rw [calabiFunction_apply hb hg e (hs hz)] at h
  have hd := H' _ hg z hz (fun v ↦ (hc t ht e z (hs hz) hu v).2)
  have hd' := (div_le_iff₀ hA).mpr (hd.trans_eq (mul_comm _ _))
  have hdiv := div_le_div_of_nonneg_right hd' hp.le
  rw [add_div, div_div] at hdiv
  have hB' : 1 / B ≤ 1 := (div_le_iff₀ hp).mpr (by simpa using hB)
  unfold x B at *
  linarith only [h, hdiv, hB']

end KAWA
