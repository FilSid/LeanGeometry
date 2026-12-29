module

public import LeanGeometry.KahlerRicciFlow.CalabiUniform
public import LeanGeometry.KahlerRicciFlow.ChernFrame
import all LeanGeometry.KahlerRicciFlow.CalabiCutoff
import all LeanGeometry.KahlerRicciFlow.CurvatureContinuity
import all LeanGeometry.KahlerRicciFlow.InitialJets
import all LeanGeometry.KahlerRicciFlow.FlowClass
import LeanGeometry.KahlerRicciFlow.ShiftJets
import LeanGeometry.Geometry.Kahler.MetricTracePositive
import LeanGeometry.Geometry.Kahler.MetricOrder
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The first intrinsic estimate for a global Kähler-Ricci flow

Tosatti, KAWA Theorem 3.11, p. 23, first order for a global flow under
comparison on an open set. We use the Hermitian convention for the
background norm. Both the zero-order term and the covariant derivative
are measured with the fixed metric. The delayed constant can be chosen
before the initial data, including for an infinite time interval.
-/

public section
namespace KAWA
open Matrix Complex Set Filter
open scoped Manifold ContDiff ENNReal Topology ComplexOrder MatrixOrder Matrix.Norms.Elementwise

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

private theorem traceTensorSquare_one_re (A : Fin n → Mat) :
    (traceTensorSquare 1 1 A).re = ∑ k, ∑ i, ∑ j, ‖A k j i‖ ^ 2 := by
  simp [traceTensorSquare, Matrix.one_apply, Matrix.trace, Matrix.mul_apply,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]

private theorem traceTensorSquare_one_le {G : Mat} (hG : G.PosDef) (A : Fin n → Mat) :
    (traceTensorSquare 1 1 A).re ≤ (traceTensorSquare G G A).re * G.trace.re ^ 3 := by
  rw [traceTensorSquare_one_re]
  apply le_trans (b := ∑ k, ∑ i, ∑ j, (traceTensorSquare G G A).re *
      ((G k k).re * (G j j).re * (G i i).re))
    (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      norm_sq_le_traceTensorSquare_mul_diag hG A k j i)
  simp only [← Finset.mul_sum, ← Finset.sum_mul, Matrix.trace, diag_apply, Complex.re_sum]
  exact le_of_eq (by ring)

private theorem inverse_frame {H : Mat} (hH : H.PosDef) :
    ∃ J : Mat, IsUnit J.det ∧ H⁻¹ = J * Jᴴ ∧ Jᴴ * H * J = 1 := by
  obtain ⟨J,hJ,h⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_mul_star_self.mp
    hH.inv.isStrictlyPositive
  rw [star_eq_conjTranspose] at h
  refine ⟨J, J.isUnit_iff_isUnit_det.mp hJ, h, ?_⟩
  have hi := isUnit_iff_ne_zero.mpr hH.det_pos.ne'
  have he := Matrix.nonsing_inv_mul H hi
  rw [h, Matrix.mul_assoc] at he
  exact mul_eq_one_comm.mp he

/-- All three inverse-metric factors may be changed at once. The loss
is bounded by the cube of the relative trace. -/
theorem traceTensorSquare_le_trace_pow_three {H G : Mat} (hH : H.PosDef) (hG : G.PosDef)
    (A : Fin n → Mat) :
    (traceTensorSquare H H A).re ≤
      (traceTensorSquare G G A).re * (H⁻¹ * G).trace.re ^ 3 := by
  obtain ⟨J,hJ,h,he⟩ := inverse_frame hH
  have hi := J.isUnit_iff_isUnit_det.mpr hJ
  have hG' : (Jᴴ * G * J).PosDef := hi.posDef_star_left_conjugate_iff.mpr hG
  have ha := traceTensorSquare_one_le hG' (pullThree J A)
  rw [traceTensorSquare_pullThree hJ, trace_mul_cycle, ← h, ← he,
    traceTensorSquare_pullThree hJ] at ha
  exact ha

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b g : ↥(closedForms n X)} {z : Fin n → ℂ}

private theorem relative_raised (b : ↥(closedForms n X)) (hg : IsKahler g) (e : Chart n X)
    (hz : z ∈ e.val.target) (k : Fin n) :
    relativeMetricDerivative b g e z k = metricMatrix g e z *
      (chernSymbol g e z k - chernSymbol b e z k) := by
  unfold relativeMetricDerivative chernSymbol
  rw [Matrix.mul_sub, Matrix.mul_nonsing_inv_cancel_left _ _
    (isUnit_iff_ne_zero.mpr (metricMatrix_posDef hg e hz).det_pos.ne')]

/-- The covariant derivative of the evolving metric transforms as a
three-tensor, including the antiholomorphic row index. -/
theorem relativeMetricDerivative_change (hb : IsKahler b) (hg : IsKahler g)
    (e f : Chart n X) (hz : z ∈ e.val.target) (hx : e.val.symm z ∈ f.val.source) :
    let F := f.val ∘ e.val.symm
    let J := LinearMap.toMatrix' (fderiv ℂ F z).toLinearMap
    relativeMetricDerivative b g e z = pullThree J (relativeMetricDerivative b g f (F z)) := by
  intro F J
  funext k
  rw [relative_raised b hg e hz, metricMatrix_change g e f hz hx, Matrix.mul_assoc,
    chernSymbol_difference_change hb hg e f hz hx k]
  simp only [pullThree, F, J, Matrix.mul_sum, Matrix.mul_smul, Matrix.sum_mul,
    Matrix.smul_mul, Matrix.mul_assoc, Function.comp_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [relative_raised b hg f (f.val.map_source hx) i, Matrix.mul_assoc]

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X] in
/-- The antiholomorphic covariant derivative is the adjoint of the
holomorphic derivative. This accounts for both halves of the real jet. -/
theorem relativeMetricDerivative_adjoint (b g : ↥(closedForms n X))
    (e : Chart n X) (hz : z ∈ e.val.target) (k : Fin n) :
    (relativeMetricDerivative b g e z k)ᴴ =
      wirtingerBar (metricMatrix g e) z (Pi.single k 1) -
        (chernSymbol b e z k)ᴴ * metricMatrix g e z := by
  rw [relativeMetricDerivative, conjTranspose_sub, conjTranspose_mul,
    (metricMatrix_isHermitian g e hz).eq, metricMatrix_wirtingerBar g e hz]

private theorem trace_pair_change {J : Mat} (hJ : IsUnit J.det) (H G : Mat) :
    let H' := Jᴴ * H * J
    let G' := Jᴴ * G * J
    (H'⁻¹ * (G'ᴴ * H'⁻¹ * G')).trace = (H⁻¹ * (Gᴴ * H⁻¹ * G)).trace := by
  intro H' G'
  have hh : IsUnit Jᴴ.det := by rw [det_conjTranspose]; exact hJ.star
  simp only [H', G', Matrix.mul_inv_rev, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left Jᴴ _ hh,
    Matrix.mul_nonsing_inv_cancel_left J _ hJ]
  simp only [← Matrix.mul_assoc]
  rw [trace_mul_cycle]
  simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left J _ hJ]

private theorem trace_pair_le_sq {H G : Mat} (hH : H.PosDef) (hG : G.PosDef) :
    (H⁻¹ * (Gᴴ * H⁻¹ * G)).trace.re ≤ (H⁻¹ * G).trace.re ^ 2 := by
  obtain ⟨J,_,hJ,_⟩ := inverse_frame hH
  have h := matrix_le_trace_mul hG.inv hH.inv.posSemidef
  have hi := isUnit_iff_ne_zero.mpr hG.det_pos.ne'
  rw [Matrix.nonsing_inv_nonsing_inv _ hi, trace_mul_comm G H⁻¹,
    ← sub_nonneg, Matrix.nonneg_iff_posSemidef] at h
  have ht := ((h.conjTranspose_mul_mul_same G).conjTranspose_mul_mul_same J).trace_nonneg
  rw [trace_mul_cycle, ← hJ, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.nonsing_inv_mul_cancel_right G _ hi,
    hG.isHermitian.eq, Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul,
    smul_eq_mul, sub_nonneg] at ht
  have hr := (Complex.le_def.mp ht).1
  rw [hG.isHermitian.eq, sq]
  rw [Complex.mul_re] at hr
  exact hr.trans (sub_le_self _ (mul_self_nonneg _))

/-- Pointwise first-order norm of the Kähler form for `g` relative to
`b`. We add its Hermitian Hilbert-Schmidt norm and the norm of its covariant
derivative. Both time-independent contractions use the background inverse.
The two derivative types have equal squared norm by adjunction. -/
@[expose] noncomputable def backgroundFirstNorm (b g : ↥(closedForms n X)) (x : X) : ℝ :=
  let e : Chart n X := ⟨chartAt V x, chart_mem_atlas _ _⟩
  let H := metricMatrix b e (e.val x)
  let G := metricMatrix g e (e.val x)
  let A := relativeMetricDerivative b g e (e.val x)
  Real.sqrt (H⁻¹ * (Gᴴ * H⁻¹ * G)).trace.re +
    Real.sqrt (2 * (traceTensorSquare H H A).re)

/-- The arbitrary chart in the definition can be replaced by any chart at
the point. In particular the norm has no dependence on a chart cover. -/
theorem backgroundFirstNorm_apply (hb : IsKahler b) (hg : IsKahler g)
    (e : Chart n X) (hz : z ∈ e.val.target) :
    let H := metricMatrix b e z
    let G := metricMatrix g e z
    let A := relativeMetricDerivative b g e z
    backgroundFirstNorm b g (e.val.symm z) =
      Real.sqrt (H⁻¹ * (Gᴴ * H⁻¹ * G)).trace.re +
        Real.sqrt (2 * (traceTensorSquare H H A).re) := by
  let f : Chart n X := ⟨chartAt V (e.val.symm z), chart_mem_atlas _ _⟩
  have hx : e.val.symm z ∈ f.val.source := mem_chart_source _ _
  let J := LinearMap.toMatrix' (fderiv ℂ (f.val ∘ e.val.symm) z).toLinearMap
  have hJ : IsUnit J.det := isUnit_iff_ne_zero.mpr (chartJac_ne_zero e f hz hx)
  dsimp only
  rw [metricMatrix_change b e f hz hx, metricMatrix_change g e f hz hx,
    relativeMetricDerivative_change hb hg e f hz hx, traceTensorSquare_pullThree hJ,
    trace_pair_change hJ]
  rfl

/-- Evaluation in an arbitrary background unitary frame. The second sum
includes the adjoints, which represent antiholomorphic derivatives. -/
theorem backgroundFirstNorm_frame (hb : IsKahler b) (hg : IsKahler g)
    (e : Chart n X) (hz : z ∈ e.val.target) {J : Mat} (hJ : IsUnit J.det)
    (hu : Jᴴ * metricMatrix b e z * J = 1) :
    let G := Jᴴ * metricMatrix g e z * J
    let A := pullThree J (relativeMetricDerivative b g e z)
    backgroundFirstNorm b g (e.val.symm z) =
      Real.sqrt (∑ i, ∑ j, ‖G j i‖ ^ 2) +
        Real.sqrt (∑ k, ∑ i, ∑ j, (‖A k j i‖ ^ 2 + ‖(A k)ᴴ j i‖ ^ 2)) := by
  intro G A
  rw [backgroundFirstNorm_apply hb hg e hz, ← trace_pair_change hJ,
    ← traceTensorSquare_pullThree hJ, hu, traceTensorSquare_one_re]
  congr 2
  · change ((1 : Mat)⁻¹ * (Gᴴ * 1⁻¹ * G)).trace.re = _
    simp [Matrix.trace, Matrix.mul_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  · simp only [A, Finset.sum_add_distrib, conjTranspose_apply, norm_star, two_mul]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm

/-- The fixed-background first norm is controlled by the moving Calabi
energy and the relative trace, without a lower eigenvalue bound. -/
theorem backgroundFirstNorm_le (hb : IsKahler b) (hg : IsKahler g) (x : X) :
    backgroundFirstNorm b g x ≤ metricTrace hb g x +
      Real.sqrt (2 * (calabiFunction hb hg x * metricTrace hb g x ^ 3)) := by
  let e : Chart n X := ⟨chartAt V x, chart_mem_atlas _ _⟩
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  have hG := metricMatrix_posDef hg e hz
  have hH := metricMatrix_posDef hb e hz
  have h₀ := trace_pair_le_sq hH hG
  have h₁ := traceTensorSquare_le_trace_pow_three hH hG (relativeMetricDerivative b g e (e.val x))
  rw [← metricTrace_apply hb g e hz, ofReal_re, e.val.left_inv hx] at h₀ h₁
  rw [← e.val.left_inv hx, backgroundFirstNorm_apply hb hg e hz, calabiFunction_apply hb hg e hz,
    e.val.left_inv hx]
  exact add_le_add (Real.sqrt_le_iff.mpr ⟨metricTrace_nonneg hb hg x, h₀⟩)
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h₁ zero_le_two))

private theorem backgroundFirstNorm_le_of_bounds
    (hb : IsKahler b) (hg : IsKahler g) (x : X) {P M : ℝ}
    (hp : metricTrace hb g x ≤ P) (hm : calabiFunction hb hg x ≤ M) :
    backgroundFirstNorm b g x ≤ P + Real.sqrt (2 * (M * P ^ 3)) := by
  have hn := metricTrace_nonneg hb hg x
  refine (backgroundFirstNorm_le hb hg x).trans (add_le_add hp
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ zero_le_two)))
  exact mul_le_mul hm (pow_le_pow_left₀ hn hp _) (pow_nonneg hn _)
    ((calabiFunction_nonneg hb hg x).trans hm)

local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℝ), ℝ⟯

private theorem intrinsic_cutoff {U K : Set X} (hu : IsOpen U) (hk : IsCompact K)
    (hku : K ⊆ U) :
    ∃ (L : Set X) (f : FunR), IsCompact L ∧ L ⊆ U ∧ K ⊆ L ∧
      (∀ x, f x ∈ Icc 0 1) ∧ (∀ x ∉ interior L, f x = 0) ∧ (∀ x ∈ K, f x = 1) := by
  let : IsManifold 𝓘(ℝ, V) ∞ X := real_smooth_manifold
  obtain ⟨W,hW,hKW,hWU⟩ := normal_exists_closure_subset hk.isClosed hu hku
  have hd : Disjoint Wᶜ K := disjoint_left.mpr fun _ hx hy ↦ hx (hKW hy)
  obtain ⟨f,hzero,hone,hf⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤)
    𝓘(ℝ, V) hW.isClosed_compl hk.isClosed hd
  refine ⟨closure W, f, isClosed_closure.isCompact, hWU, hKW.trans subset_closure, hf, ?_, ?_⟩
  · exact fun x hx ↦ hzero (show x ∈ Wᶜ from fun h ↦ hx (interior_maximal subset_closure hW h))
  · exact fun _ hx ↦ hone hx

/-- Uniform bounds on the Calabi energy on an arbitrary compact subset,
using the time weight `t / (1 + t)` independently of the initial metric.
The unweighted estimate depends on the initial metric but not on time. -/
theorem calabiFunction_bound_of_comparison (hb : IsKahler b)
    {U K : Set X} (hu : IsOpen U) (hk : IsCompact K) (hku : K ⊆ U)
    {N : ℝ} (hN : 0 < N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w₀ : ↥(closedForms n X), IsKahler w₀ → ∃ C₀ : ℝ,
      ∀ (T : ℝ) (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow w₀ w T),
      (∀ t ∈ Ico 0 T, ∀ (e : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ U →
        ∀ v : V, N⁻¹ * b.val e z ![v, I • v] ≤ (w t).val e z ![v, I • v] ∧
          (w t).val e z ![v, I • v] ≤ N * b.val e z ![v, I • v]) →
      ∀ t (ht : t ∈ Ico 0 T), ∀ x ∈ K,
        let S := calabiFunction hb (hw.2.2.choose t ht)
        t / (1 + t) * S x ≤ C ∧ S x ≤ C₀ := by
  classical
  obtain ⟨L,f,hL,hLU,hKL,hf,hzero,hone⟩ := intrinsic_cutoff (n := n) hu hk hku
  obtain ⟨A,hA,hev⟩ := exists_calabi_evolution_of_comparison hb hN
  obtain ⟨B,hB,hbound⟩ := cutoff_control hb f hN
  obtain ⟨C,hC,H⟩ := calabi_cutoff_bound hb hL hN (A := A + 8 * B) (by positivity)
  refine ⟨C,hC,?_⟩
  intro w₀ h₀
  obtain ⟨M,hM⟩ := hL.exists_bound_of_continuousOn
    (calabiFunction hb h₀).contMDiff.continuous.continuousOn
  refine ⟨|M| + C,?_⟩
  intro T w hw hc
  let S := fun t ↦ if ht : t ∈ Ico 0 T then calabiFunction hb (hw.2.2.choose t ht) else 0
  have hS (t : ℝ) (ht : t ∈ Ico 0 T) : S t = calabiFunction hb (hw.2.2.choose t ht) :=
    dite_eq_left ht
  let u := fun t ↦ f * f * S t
  have hu' (t : ℝ) (x : X) : u t x = f x * f x * S t x := rfl
  have hcont : ContinuousOn (fun p : X × ℝ ↦ S p.2 p.1) (univ ×ˢ Ico 0 T) := by
    apply glue_continuity (n := n)
    intro e
    apply (hw.1.locallySmooth_calabiEnergy hw.2.2.choose hb e).continuousOn.congr
    intro p hp
    change S p.1 (e.val.symm p.2) = calabiEnergy b (w p.1) e p.2
    rw [hS p.1 hp.1, calabiFunction_apply hb _ e hp.2]
  have hf' : Continuous (fun p : X × ℝ ↦ f p.1) :=
    f.contMDiff.continuous.comp continuous_fst
  have hsub (t : ℝ) (ht : t ∈ Ico 0 T) (x : X) :
      u t x ∈ Icc 0 (calabiFunction hb (hw.2.2.choose t ht) x) := by
    rw [hu',hS t ht]
    have hn := calabiFunction_nonneg hb (hw.2.2.choose t ht) x
    exact ⟨mul_nonneg (mul_self_nonneg _) hn, mul_le_of_le_one_left hn
      ((mul_le_of_le_one_right (hf x).1 (hf x).2).trans (hf x).2)⟩
  have hfront (t : ℝ) (x : X) (hx : x ∉ interior L) : u t x = 0 := by
    rw [hu',hzero x hx,zero_mul,zero_mul]
  have hheat (t : ℝ) (ht : t ∈ Ioo 0 T) (x : X) (hx : x ∈ interior L) :
      let hg := hw.2.2.choose t ⟨ht.1.le,ht.2⟩
      DifferentiableAt ℝ (fun s ↦ u s x) t ∧
        deriv (fun s ↦ u s x) t - complexLaplacian hg (u t) x ≤
          (A + 8 * B) * (1 + calabiFunction hb hg x) := by
    intro hg
    have hxU := hLU (interior_subset hx)
    let j : Chart n X := ⟨chartAt V x, chart_mem_atlas _ _⟩
    have hxj : x ∈ j.val.source := mem_chart_source _ _
    have hz := j.val.map_source hxj
    have hx' : j.val.symm (j.val x) ∈ U := by rwa [j.val.left_inv hxj]
    have ht' : t ∈ Ico (0 : ℝ) T := ⟨ht.1.le,ht.2⟩
    have htr : metricTrace hg b x ≤ N * n := by
      have h := metricTrace_le_of_form_le hg j hz (N := N) (g := b)
        (fun v ↦ (inv_mul_le_iff₀ hN).mp (hc t ht' j _ hz hx' v).1)
      rwa [j.val.left_inv hxj] at h
    obtain ⟨hl,hn⟩ := hbound _ hg x (hf x) htr
    obtain ⟨Y,hY,hkato,he⟩ := hev hw ht hg x (fun e hy ↦
      hc t ht' e _ (e.val.map_source hy) ((e.val.left_inv hy).symm ▸ hxU))
    have htN := Ico_mem_nhds ht.1 ht.2
    have hd := ((timeSmooth (hw.1.locallySmooth_calabiEnergy hw.2.2.choose hb j) hz).differentiableOn
      (by simp) t ht').differentiableAt htN
    have heq : (fun s ↦ u s x) =ᶠ[𝓝 t] fun s ↦
        f x * f x * calabiEnergy b (w s) j (j.val x) := by
      filter_upwards [htN] with s hs
      rw [hu',hS s hs]
      rfl
    have hdu := (hd.hasDerivAt.const_mul (f x * f x)).congr_of_eventuallyEq heq
    refine ⟨hdu.differentiableAt, ?_⟩
    rw [hdu.deriv,show u t = f * f * calabiFunction hb hg by unfold u; rw [hS t ht']]
    exact cutoff_heat hg f _ x hA.le hB (hf x) (calabiFunction_nonneg hb hg x) hl hn
      (hkato.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left zero_le_one) zero_le_two) hY)) (he j hxj)
  obtain ⟨hpos,hall⟩ := H w₀ T w hw (fun t ht e z hz hx ↦ hc t ht e z hz (hLU hx)) u
    ((hf'.mul hf').continuousOn.mul (hcont.mono (prod_mono_left (subset_univ L))))
    (fun t ht x _ ↦ hsub t ht x) (fun t _ x _ ↦ hfront t x) hheat
  intro t ht x hx
  have ht0 : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl,ht.1.trans_lt ht.2⟩
  have hi (y : X) (hy : y ∈ L) : u 0 y ≤ |M| := by
    have he : calabiFunction hb (hw.2.2.choose 0 ht0) y = calabiFunction hb h₀ y := by
      let e : Chart n X := ⟨chartAt V y, chart_mem_atlas _ _⟩
      change calabiEnergy b (w 0) e (e.val y) = calabiEnergy b w₀ e (e.val y)
      rw [hw.2.1]
    exact (hsub 0 ht0 y).2.trans (he.trans_le
      ((le_abs_self _).trans ((hM y hy).trans (le_abs_self M))))
  have h := And.intro (hpos t ht x (hKL hx)) (hall _ (abs_nonneg M) hi t ht x (hKL hx))
  rwa [hu',hone x hx,one_mul,one_mul,hS t ht] at h

/-- First intrinsic estimate for a global flow under comparison on `U`.
The two constants work simultaneously on the compact set `K`. The delayed
constant is chosen before the initial metric and both constants are
independent of the terminal time, which can be infinite. -/
theorem backgroundFirstNorm_bound_of_comparison (hb : IsKahler b)
    {U K : Set X} (hu : IsOpen U) (hk : IsCompact K) (hku : K ⊆ U)
    {N : ℝ} (hN : 0 < N) :
    ∃ C : ℝ → ℝ, ∀ w₀ : ↥(closedForms n X), IsKahler w₀ → ∃ C₀ : ℝ,
      ∀ (τ : ℝ≥0∞) (w : ℝ → ↥(closedForms n X)), IsKahlerRicciFlowOn w₀ w τ →
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ (e : Chart n X) z, z ∈ e.val.target →
        e.val.symm z ∈ U → ∀ v : V,
          N⁻¹ * b.val e z ![v, I • v] ≤ (w t).val e z ![v, I • v] ∧
          (w t).val e z ![v, I • v] ≤ N * b.val e z ![v, I • v]) →
      ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ x ∈ K,
        backgroundFirstNorm b (w t) x ≤ C₀ ∧
        (∀ ε : ℝ, 0 < ε → ε ≤ t → backgroundFirstNorm b (w t) x ≤ C ε) := by
  obtain ⟨B,_,H⟩ := calabiFunction_bound_of_comparison hb hu hk hku hN
  let F := fun M : ℝ ↦ N * n + Real.sqrt (2 * (M * (N * n) ^ 3))
  refine ⟨fun ε ↦ F (B / (ε / (1 + ε))),?_⟩
  intro a ha
  obtain ⟨M,hM⟩ := H a ha
  refine ⟨F M,?_⟩
  intro τ w hw hc t ht ht' x hx
  obtain ⟨T,htT,hT⟩ := IsKahlerRicciFlowOn.finite_interval ht ht'
  have hlt {s : ℝ} (h : s ∈ Ico 0 T) : ENNReal.ofReal s < τ :=
    (ENNReal.ofReal_lt_ofReal_iff (ht.trans_lt htT.2)).mpr h.2 |>.trans_le hT
  have hf := hw T (ht.trans_lt htT.2) hT
  have hg := hf.2.2.choose t htT
  have htr : metricTrace hb (w t) x ≤ N * n := by
    let e : Chart n X := ⟨chartAt V x, chart_mem_atlas _ _⟩
    have hx' : x ∈ e.val.source := mem_chart_source _ _
    have hz := e.val.map_source hx'
    have hy : e.val.symm (e.val x) ∈ U := by rw [e.val.left_inv hx']; exact hku hx
    have h := metricTrace_le_of_form_le hb e hz (N := N) (g := w t)
      (fun v ↦ (hc t ht ht' e _ hz hy v).2)
    rwa [e.val.left_inv hx'] at h
  obtain ⟨hp,ha'⟩ := hM T w hf (fun s h ↦ hc s h.1 (hlt h)) t htT x hx
  refine ⟨backgroundFirstNorm_le_of_bounds hb hg x htr ha', fun ε hε he ↦
    backgroundFirstNorm_le_of_bounds hb hg x htr (M := B / (ε / (1 + ε))) ?_⟩
  rw [le_div_iff₀ (by positivity), mul_comm]
  have hmono : ε / (1 + ε) ≤ t / (1 + t) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [he]
  exact (mul_le_mul_of_nonneg_right hmono (calabiFunction_nonneg hb hg x)).trans hp

end KAWA
