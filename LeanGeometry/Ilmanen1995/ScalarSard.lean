module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.Jacobian
public import LeanGeometry.Ilmanen1995.RegularRadii
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Topology.Compactness.Lindelof

/-! # Scalar Sard ingredients for cut surfaces

These lemmas reduce the regular-level argument on surface charts to the
nonzero-Hessian and vanishing-Hessian parts of the critical set.
-/

namespace LeanGeometry.Ilmanen1995

open Set MeasureTheory Filter
open scoped ENNReal NNReal ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Critical values arising from a differentiable parametrized curve have
zero length. The parameter set does not need to be measurable. -/
public theorem volume_image_eq_zero_of_critical_curve {f : E → ℝ} {γ : ℝ → E}
    {s : Set ℝ} (hγ : ∀ t ∈ s, DifferentiableAt ℝ γ t)
    (hf : ∀ t ∈ s, HasFDerivAt f (0 : E →L[ℝ] ℝ) (γ t)) :
    volume ((f ∘ γ) '' s) = 0 := by
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := fun _ ↦ (0 : ℝ →L[ℝ] ℝ))
  · intro t ht
    simpa only [ContinuousLinearMap.zero_comp] using
      ((hf t ht).comp t (hγ t ht).hasFDerivAt).hasFDerivWithinAt
  · intro t ht
    simp

/-- A local cover by differentiable curves suffices for the covered critical
values to have zero length, using second countability of the domain. -/
public theorem volume_image_eq_zero_of_locally_covered_critical_curves
    [SecondCountableTopology E] {f : E → ℝ} {q : Set E}
    (hf : ∀ x ∈ q, HasFDerivAt f (0 : E →L[ℝ] ℝ) x)
    (hcurve : ∀ x ∈ q, ∃ (U : Set E) (γ : ℝ → E) (s : Set ℝ),
      IsOpen U ∧ x ∈ U ∧ q ∩ U ⊆ γ '' s ∧ ∀ t ∈ s, DifferentiableAt ℝ γ t) :
    volume (f '' q) = 0 := by
  classical
  rcases q.eq_empty_or_nonempty with hq | hq
  · simp [hq]
  have : Nonempty q := hq.to_subtype
  choose U γ s hU hxU hcover hγ using fun x : q ↦ hcurve x x.property
  obtain ⟨i, hi⟩ := (HereditarilyLindelofSpace.isLindelof q).indexed_countable_subcover U hU
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩)
  have hqeq : q = ⋃ n, q ∩ U (i n) := by
    rw [← inter_iUnion, inter_eq_left.mpr hi]
  rw [hqeq, image_iUnion, measure_iUnion_null_iff]
  intro n
  let a := i n
  let p := s a ∩ γ a ⁻¹' (q ∩ U a)
  have hsub : f '' (q ∩ U a) ⊆ (f ∘ γ a) '' p := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨t, ht, rfl⟩ := hcover a hx
    exact ⟨t, ⟨ht, hx⟩, rfl⟩
  exact measure_mono_null hsub <|
    volume_image_eq_zero_of_critical_curve (fun t ht ↦ hγ a t ht.1)
      (fun t ht ↦ hf (γ a t) ht.2.1)

/-- Two applications of the mean value theorem give a quadratic estimate
when the first derivative vanishes at one endpoint and the second derivative
is bounded on the convex region. -/
public theorem norm_sub_le_mul_sq_of_fderiv_eq_zero {f : E → ℝ} {s : Set E} (hs : Convex ℝ s)
    (hf : ∀ z ∈ s, DifferentiableAt ℝ f z) (hf' : ∀ z ∈ s, DifferentiableAt ℝ (fderiv ℝ f) z)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ z ∈ s, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) (hx' : fderiv ℝ f x = 0) :
    ‖f y - f x‖ ≤ M * ‖y - x‖ ^ 2 := by
  let T := s ∩ Metric.closedBall x ‖y - x‖
  have hT : Convex ℝ T := hs.inter (convex_closedBall x _)
  have hxT : x ∈ T := ⟨hx, Metric.mem_closedBall_self (norm_nonneg _)⟩
  have hyT : y ∈ T := ⟨hy, Metric.mem_closedBall.mpr (by rw [dist_eq_norm])⟩
  have hderiv (z : E) (hz : z ∈ T) : ‖fderiv ℝ f z‖ ≤ M * ‖y - x‖ := by
    have hdist : ‖z - x‖ ≤ ‖y - x‖ := by
      simpa only [← dist_eq_norm] using Metric.mem_closedBall.mp hz.2
    calc
      ‖fderiv ℝ f z‖ = ‖fderiv ℝ f z - fderiv ℝ f x‖ := by rw [hx', sub_zero]
      _ ≤ M * ‖z - x‖ := hs.norm_image_sub_le_of_norm_fderiv_le hf' hbound hx hz.1
      _ ≤ M * ‖y - x‖ := mul_le_mul_of_nonneg_left hdist hM
  simpa only [pow_two, mul_assoc] using
    hT.norm_image_sub_le_of_norm_fderiv_le (fun z (hz : z ∈ T) ↦ hf z hz.1) hderiv hxT hyT

private theorem volume_image_le_of_locally_quadratic {f : ℝ × ℝ → ℝ} {A : Set (ℝ × ℝ)}
    (hA : MeasurableSet A) (C : ℝ≥0)
    (hlocal : ∀ x ∈ A, ∃ U, IsOpen U ∧ x ∈ U ∧ HolderOnWith C 2 f (A ∩ U)) :
    volume (f '' A) ≤ (C : ℝ≥0∞) * volume A := by
  classical
  rcases A.eq_empty_or_nonempty with h | h
  · simp [h]
  have : Nonempty A := h.to_subtype
  choose U hU hxU hHolder using fun x : A ↦ hlocal x x.property
  obtain ⟨i, hi⟩ := (HereditarilyLindelofSpace.isLindelof A).indexed_countable_subcover U hU
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩)
  let pieces := fun n ↦ A ∩ U (i n)
  have hpieces : (⋃ n, pieces n) = A := by
    dsimp only [pieces]
    rw [← inter_iUnion, inter_eq_left.mpr hi]
  have hbound (n : ℕ) : volume (f '' disjointed pieces n) ≤ (C : ℝ≥0∞) * volume (disjointed pieces n) := by
    have hC : HolderOnWith C 2 f (disjointed pieces n) :=
      (hHolder (i n)).mono (disjointed_subset pieces n)
    simpa using
      hC.hausdorffMeasure_image_le (by norm_num : (0 : ℝ≥0) < 2) (d := 1) zero_le_one
  calc
    volume (f '' A) = volume (⋃ n, f '' disjointed pieces n) := by
      rw [← image_iUnion, iUnion_disjointed, hpieces]
    _ ≤ ∑' n, volume (f '' disjointed pieces n) := measure_iUnion_le _
    _ ≤ ∑' n, (C : ℝ≥0∞) * volume (disjointed pieces n) := tsum_le_tsum hbound
    _ = (C : ℝ≥0∞) * volume A := by
      rw [ENNReal.tsum_mul_left, ← measure_iUnion (disjoint_disjointed pieces)
        (MeasurableSet.disjointed fun n ↦ hA.inter (hU (i n)).measurableSet),
        iUnion_disjointed, hpieces]

private theorem volume_image_eq_zero_of_locally_quadratic {f : ℝ × ℝ → ℝ} {A : Set (ℝ × ℝ)}
    (hA : MeasurableSet A)
    (hlocal : ∀ C : ℝ≥0, 0 < C → ∀ x ∈ A,
      ∃ U, IsOpen U ∧ x ∈ U ∧ HolderOnWith C 2 f (A ∩ U)) :
    volume (f '' A) = 0 := by
  rw [← Metric.iUnion_inter_closedBall_nat A 0, image_iUnion, measure_iUnion_null_iff]
  intro n
  let q := A ∩ Metric.closedBall 0 n
  have hq : MeasurableSet q := hA.inter Metric.isClosed_closedBall.measurableSet
  have hqfin : volume q ≠ (∞ : ℝ≥0∞) :=
    measure_ne_top_of_subset inter_subset_right measure_closedBall_lt_top.ne
  change volume (f '' q) = 0
  by_contra hn
  obtain ⟨c, hc, hlt⟩ := ENNReal.exists_pos_mul_lt hqfin hn
  let C := (min c 1).toNNReal
  have hCeq : (C : ℝ≥0∞) = min c 1 :=
    ENNReal.coe_toNNReal ((min_le_right c 1).trans_lt ENNReal.one_lt_top).ne
  have hC : 0 < C := by
    apply ENNReal.coe_pos.mp
    rw [hCeq]
    exact lt_min hc zero_lt_one
  have hle := volume_image_le_of_locally_quadratic hq C (fun x hx ↦ by
    obtain ⟨U, hU, hxU, hH⟩ := hlocal C hC x hx.1
    exact ⟨U, hU, hxU, hH.mono (inter_subset_inter_left _ inter_subset_left)⟩)
  rw [hCeq] at hle
  exact (not_le_of_gt hlt) (hle.trans (mul_le_mul_left (min_le_left c 1) _))

/-- For a scalar `C²` function on an open plane chart, critical points where
the entire Hessian vanishes have a null set of values. -/
public theorem volume_image_eq_zero_of_fderiv_eq_zero_and_hessian_eq_zero
    {f : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) :
    volume (f '' {x ∈ U | fderiv ℝ f x = 0 ∧ fderiv ℝ (fderiv ℝ f) x = 0}) = 0 := by
  let A := {x ∈ U | fderiv ℝ f x = 0 ∧ fderiv ℝ (fderiv ℝ f) x = 0}
  have h₁ : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by norm_num)
  have h₂ : ContDiffOn ℝ 0 (fderiv ℝ (fderiv ℝ f)) U := h₁.fderiv_of_isOpen hU (by simp)
  have hm₁ : Measurable (U.domRestrict (fderiv ℝ f)) := h₁.continuousOn.domRestrict.measurable
  have hm₂ : Measurable (U.domRestrict (fderiv ℝ (fderiv ℝ f))) :=
    h₂.continuousOn.domRestrict.measurable
  have hA : MeasurableSet A := by
    have hpre := (hm₁ (measurableSet_singleton 0)).inter (hm₂ (measurableSet_singleton 0))
    convert hU.measurableSet.subtype_image hpre using 1
    ext x
    constructor
    · rintro ⟨hx, h₁x, h₂x⟩
      exact ⟨⟨x, hx⟩, ⟨h₁x, h₂x⟩, rfl⟩
    · rintro ⟨⟨y, hy⟩, ⟨h₁y, h₂y⟩, rfl⟩
      exact ⟨hy, h₁y, h₂y⟩
  apply volume_image_eq_zero_of_locally_quadratic hA
  intro C hC x hx
  have hc₀ : ContinuousAt (fderiv ℝ (fderiv ℝ f)) x :=
    h₂.continuousOn.continuousAt (hU.mem_nhds hx.1)
  have hnorm : Continuous (fun L : (ℝ × ℝ →L[ℝ] (ℝ × ℝ →L[ℝ] ℝ)) ↦ ‖L‖) :=
    continuous_norm (E := ℝ × ℝ →L[ℝ] (ℝ × ℝ →L[ℝ] ℝ))
  have hc : ContinuousAt (fun z ↦ ‖fderiv ℝ (fderiv ℝ f) z‖) x :=
    hnorm.continuousAt.comp hc₀
  have hsmall : {z | ‖fderiv ℝ (fderiv ℝ f) z‖ < (C : ℝ)} ∈ 𝓝 x := by
    refine hc.preimage_mem_nhds (t := Iio (C : ℝ)) (gt_mem_nhds ?_)
    change ‖fderiv ℝ (fderiv ℝ f) x‖ < (C : ℝ)
    rw [hx.2.2, ContinuousLinearMap.opNorm_zero]
    exact_mod_cast hC
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp (inter_mem (hU.mem_nhds hx.1) hsmall)
  refine ⟨Metric.ball x r, Metric.isOpen_ball, Metric.mem_ball_self hr, ?_⟩
  intro y hy z hz
  have hquad := norm_sub_le_mul_sq_of_fderiv_eq_zero (convex_ball x r)
    (fun p hp ↦ (hf.contDiffAt (hU.mem_nhds (hrsub hp).1)).differentiableAt (by norm_num))
    (fun p hp ↦ (h₁.contDiffAt (hU.mem_nhds (hrsub hp).1)).differentiableAt (by simp))
    C.coe_nonneg (fun p hp ↦ (hrsub hp).2.le) hy.2 hz.2 hy.1.2.1
  have hdist : dist (f y) (f z) ≤ (C : ℝ) * dist y z ^ 2 := by
    rw [dist_comm (f y), dist_comm y, dist_eq_norm, dist_eq_norm]
    exact hquad
  rw [edist_dist, edist_dist, NNReal.coe_ofNat, ENNReal.rpow_two,
    ← ENNReal.ofReal_pow dist_nonneg, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal hdist

private theorem scalar_inr_isInvertible (L : ℝ × ℝ →L[ℝ] ℝ) (h : L (0, 1) ≠ 0) :
    (L ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
  let e := (LinearEquiv.smulOfNeZero ℝ ℝ (L (0, 1)) h).toContinuousLinearEquiv
  refine ⟨e, ?_⟩
  apply ContinuousLinearMap.ext
  intro t
  change L (0, 1) * t = L (0, t)
  have hs : t • ((0, 1) : ℝ × ℝ) = (0, t) := by simp
  rw [← hs, map_smul, smul_eq_mul, mul_comm]

private theorem locally_covered_level_of_snd {g : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hg : ContDiffAt ℝ 1 g x) (hd : fderiv ℝ g x (0, 1) ≠ 0) :
    ∃ (V : Set (ℝ × ℝ)) (γ : ℝ → ℝ × ℝ) (s : Set ℝ), IsOpen V ∧ x ∈ V ∧
      {y | g y = g x} ∩ V ⊆ γ '' s ∧ ∀ t ∈ s, DifferentiableAt ℝ γ t := by
  have hinv := scalar_inr_isInvertible _ hd
  have hnz : (1 : ℕ∞ω) ≠ 0 := by norm_num
  let ψ := hg.implicitFunction hnz hinv
  have hψ : ContDiffAt ℝ 1 ψ x.1 := hg.contDiffAt_implicitFunction hnz hinv
  let s := {t | ContDiffAt ℝ 1 ψ t}
  have hs : s ∈ 𝓝 x.1 := hψ.eventually (by simp)
  have hlev : {y | g y = g x ↔ ψ y.1 = y.2} ∈ 𝓝 x :=
    hg.eventually_apply_eq_iff_implicitFunction hnz hinv
  obtain ⟨V, hV, ho, hxV⟩ := mem_nhds_iff.mp
    (inter_mem hlev (continuous_fst.continuousAt.preimage_mem_nhds hs))
  refine ⟨V, fun t ↦ (t, ψ t), s, ho, hxV, ?_, ?_⟩
  · intro y hy
    obtain ⟨heq, ht⟩ := hV hy.2
    exact ⟨y.1, ht, Prod.ext rfl (heq.mp hy.1)⟩
  · intro t ht
    exact differentiableAt_id.prodMk ((show ContDiffAt ℝ 1 ψ t from ht).differentiableAt (by simp))

private theorem locally_covered_level_of_fst {g : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hg : ContDiffAt ℝ 1 g x) (hd : fderiv ℝ g x (1, 0) ≠ 0) :
    ∃ (V : Set (ℝ × ℝ)) (γ : ℝ → ℝ × ℝ) (s : Set ℝ), IsOpen V ∧ x ∈ V ∧
      {y | g y = g x} ∩ V ⊆ γ '' s ∧ ∀ t ∈ s, DifferentiableAt ℝ γ t := by
  let e := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
  have he : e (e x) = x := Prod.swap_swap x
  have hge : ContDiffAt ℝ 1 g (e (e x)) := by rwa [he]
  have hgeval : fderiv ℝ (g ∘ e) (e x) (0, 1) ≠ 0 := by
    rw [fderiv_comp (e x) (hge.differentiableAt (by simp)) e.differentiableAt,
      e.fderiv, ContinuousLinearMap.comp_apply, he]
    exact hd
  obtain ⟨V, γ, s, hV, hxV, hcover, hγ⟩ :=
    locally_covered_level_of_snd (hge.comp _ e.contDiff.contDiffAt) hgeval
  refine ⟨e ⁻¹' V, e ∘ γ, s, hV.preimage e.continuous, hxV, ?_, ?_⟩
  · intro y hy
    have hey : e (e y) = y := Prod.swap_swap y
    have hye : e y ∈ {z | (g ∘ e) z = (g ∘ e) (e x)} ∩ V := by
      refine ⟨?_, hy.2⟩
      simpa only [mem_ofPred_eq, Function.comp_apply, hey, he] using hy.1
    obtain ⟨t, ht, heq⟩ := hcover hye
    exact ⟨t, ht, by rw [Function.comp_apply, heq, hey]⟩
  · exact fun t ht ↦ e.differentiableAt.comp t (hγ t ht)

private theorem nonzero_on_coordinate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : ℝ × ℝ →L[ℝ] F) (hL : L ≠ 0) : L (0, 1) ≠ 0 ∨ L (1, 0) ≠ 0 := by
  by_contra! hz
  apply hL
  apply ContinuousLinearMap.ext
  intro x
  have hx : x.1 • ((1, 0) : ℝ × ℝ) + x.2 • ((0, 1) : ℝ × ℝ) = x := by
    apply Prod.ext <;> simp
  calc
    L x = L (x.1 • ((1, 0) : ℝ × ℝ) + x.2 • ((0, 1) : ℝ × ℝ)) := congrArg L hx.symm
    _ = (0 : ℝ × ℝ →L[ℝ] F) x := by
      simp only [map_add, map_smul, hz.1, hz.2, smul_zero, add_zero, zero_apply]

/-- Where the Hessian is nonzero, one component of the derivative defines a
regular local level curve containing nearby critical points. -/
public theorem volume_image_eq_zero_of_fderiv_eq_zero_and_hessian_ne_zero
    {f : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) :
    volume (f '' {x ∈ U | fderiv ℝ f x = 0 ∧ fderiv ℝ (fderiv ℝ f) x ≠ 0}) = 0 := by
  let q := {x ∈ U | fderiv ℝ f x = 0 ∧ fderiv ℝ (fderiv ℝ f) x ≠ 0}
  have hd (x : ℝ × ℝ) (hx : x ∈ q) : HasFDerivAt f (0 : ℝ × ℝ →L[ℝ] ℝ) x := by
    rw [← hx.2.1]
    exact ((hf.contDiffAt (hU.mem_nhds hx.1)).differentiableAt (by norm_num)).hasFDerivAt
  have hf₁ : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by norm_num)
  apply volume_image_eq_zero_of_locally_covered_critical_curves hd
  intro x hx
  let H := fderiv ℝ (fderiv ℝ f) x
  obtain ⟨w, hw, hHw⟩ : ∃ w : ℝ × ℝ, (w = (0, 1) ∨ w = (1, 0)) ∧ H w ≠ 0 := by
    rcases nonzero_on_coordinate H hx.2.2 with h | h
    · exact ⟨(0, 1), Or.inl rfl, h⟩
    · exact ⟨(1, 0), Or.inr rfl, h⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ × ℝ, H w v ≠ 0 := by
    by_contra! h
    exact hHw (ContinuousLinearMap.ext fun v ↦ h v)
  let eval := ContinuousLinearMap.apply ℝ ℝ v
  let g := eval ∘ fderiv ℝ f
  have hf₁x := hf₁.contDiffAt (hU.mem_nhds hx.1)
  have hg : ContDiffAt ℝ 1 g x := eval.contDiff.contDiffAt.comp x hf₁x
  have hgd : fderiv ℝ g x w ≠ 0 := by
    rw [show g = eval ∘ fderiv ℝ f from rfl,
      fderiv_comp x eval.differentiableAt (hf₁x.differentiableAt (by simp)), eval.fderiv]
    exact hv
  have hlocal : ∃ (V : Set (ℝ × ℝ)) (γ : ℝ → ℝ × ℝ) (s : Set ℝ), IsOpen V ∧ x ∈ V ∧
      {y | g y = g x} ∩ V ⊆ γ '' s ∧ ∀ t ∈ s, DifferentiableAt ℝ γ t := by
    rcases hw with rfl | rfl
    · exact locally_covered_level_of_snd hg hgd
    · exact locally_covered_level_of_fst hg hgd
  obtain ⟨V, γ, s, hV, hxV, hcover, hγ⟩ := hlocal
  refine ⟨V, γ, s, hV, hxV, ?_, hγ⟩
  intro y hy
  apply hcover
  exact ⟨by change eval (fderiv ℝ f y) = eval (fderiv ℝ f x); rw [hy.1.2.1, hx.2.1], hy.2⟩

/-- Scalar Morse–Sard in dimension two for an open real plane chart. -/
public theorem volume_image_critical_points_eq_zero_of_contDiffOn
    {f : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) :
    volume (f '' {x ∈ U | fderiv ℝ f x = 0}) = 0 := by
  have hpartition : {x ∈ U | fderiv ℝ f x = 0} =
      {x ∈ U | fderiv ℝ f x = 0 ∧ fderiv ℝ (fderiv ℝ f) x = 0} ∪
      {x ∈ U | fderiv ℝ f x = 0 ∧ fderiv ℝ (fderiv ℝ f) x ≠ 0} := by
    ext x
    simp only [mem_ofPred_eq, mem_union]
    tauto
  rw [hpartition, image_union, measure_union_null_iff]
  exact ⟨volume_image_eq_zero_of_fderiv_eq_zero_and_hessian_eq_zero hU hf,
    volume_image_eq_zero_of_fderiv_eq_zero_and_hessian_ne_zero hU hf⟩

/-- Almost every positive radius is a regular value of radial distance on a
scalar plane chart. Sard is applied to squared distance, which is smooth even
at a preimage of the center. -/
public theorem volume_positive_critical_radii_eq_zero_of_contDiffOn
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : ℝ × ℝ → F} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) :
    volume {r : ℝ | 0 < r ∧ ∃ x ∈ U, ‖f x‖ = r ∧ fderiv ℝ (fun z ↦ ‖f z‖) x = 0} = 0 := by
  let g := fun x ↦ ‖f x‖ ^ 2
  have hg : ContDiffOn ℝ 2 g U := (contDiff_norm_sq ℝ).comp_contDiffOn hf
  have hNull := volume_positive_sq_preimage_eq_zero
    (volume_image_critical_points_eq_zero_of_contDiffOn hU hg)
  apply measure_mono_null _ hNull
  rintro r ⟨hr, x, hx, hxnorm, hxd⟩
  have hfx : f x ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at hxnorm
    exact hr.ne' hxnorm.symm
  have hfd := (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  have hgd : fderiv ℝ g x = 0 := (fderiv_norm_sq_eq_zero_iff hfd hfx).mpr hxd
  exact ⟨hr, ⟨x, ⟨hx, hgd⟩, congrArg (fun u : ℝ ↦ u ^ 2) hxnorm⟩⟩

end LeanGeometry.Ilmanen1995
