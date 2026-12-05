module

public import LeanGeometry.Ilmanen1995.TransverseCornerCharts
import LeanGeometry.Ilmanen1995.MinimizingCrosscutTransversality
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! # Distance-minimizing crosscuts avoid convex regular corners -/

namespace LeanGeometry.Ilmanen1995

open Filter Set
open scoped ContDiff InnerProductSpace Topology

/-- At a closest pair, every one-sided differentiable germ in the endpoint set
has a nonpositive dot product with the chord into the other component. -/
public theorem inner_chord_nonpos_of_minimum_one_sided_germ
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Set E} {p q v : E} {γ : ℝ → E}
    (hmin : ∀ z ∈ A, dist p q ≤ dist z q)
    (hγ : HasDerivAt γ v 0) (h0 : γ 0 = p)
    (hγA : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ A) :
    ⟪q-p,v⟫_ℝ ≤ 0 := by
  have hNear : ∀ᶠ t in 𝓝[≥] (0 : ℝ), γ t ∈ insert p A := by
    rw [← nhdsGT_sup_nhdsWithin_singleton,eventually_sup,nhdsWithin_singleton]
    exact ⟨hγA.mono fun _ hA ↦ mem_insert_of_mem _ hA,by simp [h0]⟩
  have hMin' : ∀ z ∈ insert p A, dist p q ≤ dist z q := by
    intro z hz
    rcases mem_insert_iff.mp hz with rfl | hz
    · exact le_rfl
    · exact hmin z hz
  exact inner_nonpos_of_dist_minimizing_right_curve hγ.hasDerivWithinAt h0 hNear hMin'

/-- A distance-minimizing segment cannot depart into the nonnegative cone
of two realized one-sided endpoint germs lying in the same component. -/
public theorem chord_not_in_positive_cone_of_minimizing_corner
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Set E} {p q u v : E} {γ₁ γ₂ : ℝ → E}
    (hpq : p ≠ q) (hmin : ∀ z ∈ A, dist p q ≤ dist z q)
    (hγ₁ : HasDerivAt γ₁ u 0) (hγ₂ : HasDerivAt γ₂ v 0)
    (h₁ : γ₁ 0 = p) (h₂ : γ₂ 0 = p)
    (hA₁ : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ₁ t ∈ A)
    (hA₂ : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ₂ t ∈ A)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    q-p ≠ a • u + b • v := by
  intro h
  have hU := inner_chord_nonpos_of_minimum_one_sided_germ hmin hγ₁ h₁ hA₁
  have hV := inner_chord_nonpos_of_minimum_one_sided_germ hmin hγ₂ h₂ hA₂
  have hp : 0 < ⟪q-p,q-p⟫_ℝ := real_inner_self_pos.mpr (sub_ne_zero.mpr hpq.symm)
  have hn : ⟪q-p,a • u + b • v⟫_ℝ ≤ 0 := by
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hU) (mul_nonpos_of_nonneg_of_nonpos hb hV)
  exact hp.not_ge ((congrArg (fun x ↦ ⟪q-p,x⟫_ℝ) h).le.trans hn)


private theorem right_derivative_nonneg_of_eventually_ge {f : ℝ → ℝ} {d : ℝ}
    (hD : HasDerivAt f d 0) (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), f 0 ≤ f t) : 0 ≤ d := by
  apply ge_of_tendsto hD.tendsto_slope_zero_right
  filter_upwards [h, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht hpos
  rw [zero_add,smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr (le_of_lt hpos)) (sub_nonneg.mpr ht)

/-- A closest-pair segment cannot depart into a differentiably straightened
positive quadrant if both positive axis germs lie in its endpoint component. -/
public theorem not_minimizing_at_straightened_quadrant
    (e : OpenPartialHomeomorph ℂ (ℝ × ℝ))
    {A : Set ℂ} {p q : ℂ}
    (hp : p ∈ e.source) (h0 : e p = 0) (hpq : p ≠ q)
    (he : DifferentiableAt ℝ e p) (heInv : DifferentiableAt ℝ e.symm 0)
    (hA₁ : ∀ᶠ t in 𝓝[>] (0 : ℝ), e.symm (t,0) ∈ A)
    (hA₂ : ∀ᶠ t in 𝓝[>] (0 : ℝ), e.symm (0,t) ∈ A)
    (hInside : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 ≤ (e (p+t • (q-p))).1 ∧ 0 ≤ (e (p+t • (q-p))).2) :
    ¬ ∀ z ∈ A, dist p q ≤ dist z q := by
  intro hMin
  let w := q-p
  let D := fderiv ℝ e p
  let L := fderiv ℝ e.symm 0
  have hD : HasFDerivAt e D p := he.hasFDerivAt
  have hL : HasFDerivAt e.symm L 0 := heInv.hasFDerivAt
  have hI : L.comp D = ContinuousLinearMap.id ℝ ℂ := by
    have hLocal : (e.symm : (ℝ × ℝ) → ℂ) ∘ e =ᶠ[𝓝 p] id := e.eventually_left_inverse hp
    have hL' : HasFDerivAt e.symm L (e p) := h0.symm ▸ hL
    rw [← (hL'.comp p hD).fderiv, hLocal.fderiv_eq (𝕜 := ℝ), fderiv_id]
  have hStep : HasDerivAt (fun t : ℝ ↦ p+t • w) w 0 := by
    simpa only [id_eq,one_smul] using (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p)
  have hD' : HasFDerivAt e D ((fun t : ℝ ↦ p + t • w) 0) := by
    simpa only [zero_smul,add_zero] using hD
  have hCurve : HasDerivAt (fun t : ℝ ↦ e (p+t • w)) (D w) 0 :=
    hD'.comp_hasDerivAt 0 hStep
  have hFst : HasDerivAt (fun t : ℝ ↦ (e (p+t • w)).1) (D w).1 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hCurve
  have hSnd : HasDerivAt (fun t : ℝ ↦ (e (p+t • w)).2) (D w).2 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hCurve
  have ha : 0 ≤ (D w).1 := right_derivative_nonneg_of_eventually_ge hFst
    (hInside.mono fun t ht ↦ by simpa only [zero_smul,add_zero,h0,Prod.fst_zero] using ht.1)
  have hb : 0 ≤ (D w).2 := right_derivative_nonneg_of_eventually_ge hSnd
    (hInside.mono fun t ht ↦ by simpa only [zero_smul,add_zero,h0,Prod.snd_zero] using ht.2)
  have hAxis₁ : HasDerivAt (fun t : ℝ ↦ (t,(0 : ℝ))) (1,0) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hAxis₂ : HasDerivAt (fun t : ℝ ↦ ((0 : ℝ),t)) (0,1) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ))
  have hu : HasDerivAt (fun t : ℝ ↦ e.symm (t,0)) (L (1,0)) 0 :=
    hL.comp_hasDerivAt_of_eq 0 hAxis₁ rfl
  have hv : HasDerivAt (fun t : ℝ ↦ e.symm (0,t)) (L (0,1)) 0 :=
    hL.comp_hasDerivAt_of_eq 0 hAxis₂ rfl
  have hp' : e.symm 0 = p := h0 ▸ e.left_inv hp
  apply (chord_not_in_positive_cone_of_minimizing_corner hpq hMin hu hv hp' hp' hA₁ hA₂ ha hb)
  have hBasis : D w = (D w).1 • ((1,0) : ℝ × ℝ) + (D w).2 • ((0,1) : ℝ × ℝ) := by
    ext <;> simp
  have hInv : L (D w) = w := DFunLike.congr_fun hI w
  calc
    q-p = L (D w) := hInv.symm
    _ = (D w).1 • L (1,0) + (D w).2 • L (0,1) := by
      conv_lhs => rw [hBasis,map_add,map_smul,map_smul]


/-- Actual closed axis paths in the complement stay in the endpoint's
closed-complement component. Their regular straightening excludes a
closest-pair endpoint at an original convex-sector crossing. -/
public theorem not_minimizing_at_closed_complement_quadrant
    (e : OpenPartialHomeomorph ℂ (ℝ × ℝ)) {U : Set ℂ} {p q : ℂ}
    (hp : p ∈ e.source) (h0 : e p = 0) (hpq : p ≠ q)
    (he : DifferentiableAt ℝ e p) (heInv : DifferentiableAt ℝ e.symm 0)
    {δ : ℝ} (hδ : 0 < δ)
    (hT₁ : MapsTo (fun t : ℝ ↦ (t,(0 : ℝ))) (Icc 0 δ) e.target)
    (hT₂ : MapsTo (fun t : ℝ ↦ ((0 : ℝ),t)) (Icc 0 δ) e.target)
    (hU₁ : (fun t : ℝ ↦ e.symm (t,0)) '' Icc 0 δ ⊆ Uᶜ)
    (hU₂ : (fun t : ℝ ↦ e.symm (0,t)) '' Icc 0 δ ⊆ Uᶜ)
    (hInside : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 ≤ (e (p+t • (q-p))).1 ∧ 0 ≤ (e (p+t • (q-p))).2) :
    ¬ ∀ z ∈ connectedComponentIn Uᶜ p, dist p q ≤ dist z q := by
  let γ₁ : ℝ → ℂ := fun t ↦ e.symm (t,0)
  let γ₂ : ℝ → ℂ := fun t ↦ e.symm (0,t)
  have hcp : IsPreconnected (Icc (0 : ℝ) δ) := (convex_Icc 0 δ).isPreconnected
  have hC₁ : ContinuousOn γ₁ (Icc 0 δ) :=
    e.continuousOn_symm.comp (continuous_id.prodMk continuous_const).continuousOn hT₁
  have hC₂ : ContinuousOn γ₂ (Icc 0 δ) :=
    e.continuousOn_symm.comp (continuous_const.prodMk continuous_id).continuousOn hT₂
  have hp' : e.symm 0 = p := h0 ▸ e.left_inv hp
  have hp₁ : p ∈ γ₁ '' Icc 0 δ := ⟨0,left_mem_Icc.mpr hδ.le,hp'⟩
  have hp₂ : p ∈ γ₂ '' Icc 0 δ := ⟨0,left_mem_Icc.mpr hδ.le,hp'⟩
  have hA₁ := (hcp.image _ hC₁).subset_connectedComponentIn hp₁ hU₁
  have hA₂ := (hcp.image _ hC₂).subset_connectedComponentIn hp₂ hU₂
  have hT : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Icc 0 δ := by
    have hB : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Iio δ :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hδ)
    filter_upwards [hB,self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht₁ ht₂
    exact ⟨le_of_lt ht₂,le_of_lt ht₁⟩
  exact not_minimizing_at_straightened_quadrant e hp h0 hpq he heInv
    (hT.mono fun t ht ↦ hA₁ (mem_image_of_mem _ ht))
    (hT.mono fun t ht ↦ hA₂ (mem_image_of_mem _ ht)) hInside


/-- Work directly with the two active score functions of an actual
normal-crossing chart. The face lies on their positive side locally,
and the two score levels are excluded from the face. -/
public theorem not_minimizing_at_two_active_scores
    {U V : Set ℂ} (hV : IsOpen V) {p q : ℂ} (hpV : p ∈ V) (hpq : p ≠ q)
    {f g : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f V) (hg : ContDiffOn ℝ 1 g V)
    (hIndependent : LinearIndependent ℝ ![fderiv ℝ f p, fderiv ℝ g p])
    (hSide : ∀ z ∈ U ∩ V, f p ≤ f z ∧ g p ≤ g z)
    (hExcluded : ∀ z ∈ V, (f z = f p ∨ g z = g p) → z ∉ U)
    (hChord : openSegment ℝ p q ⊆ U) :
    ¬ ∀ z ∈ connectedComponentIn Uᶜ p, dist p q ≤ dist z q := by
  obtain ⟨e,r,hr,hp,hSource,hTarget,h0,hCoord,hE,hInv⟩ :=
    exists_rectangular_chart_of_independent_scalar_differentials Complex.finrank_real_complex
      one_ne_zero hV hpV hf hg hIndependent
  have h0T : (0 : ℝ × ℝ) ∈ e.target := h0 ▸ e.map_source hp
  have he : DifferentiableAt ℝ e p :=
    (hE.contDiffAt (e.open_source.mem_nhds hp)).differentiableAt one_ne_zero
  have heInv : DifferentiableAt ℝ e.symm 0 :=
    (hInv.contDiffAt (e.open_target.mem_nhds h0T)).differentiableAt one_ne_zero
  let δ := r/2
  have hδ : 0 < δ := by positivity
  have hA (t : ℝ) (ht : t ∈ Icc 0 δ) : t ∈ Ioo (-r) r := by
    exact ⟨(neg_neg_of_pos hr).trans_le ht.1, ht.2.trans_lt (by dsimp only [δ]; linarith)⟩
  have hr0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_neg_of_pos hr,hr⟩
  have hT₁ : MapsTo (fun t : ℝ ↦ (t,(0 : ℝ))) (Icc 0 δ) e.target := by
    rw [hTarget]; exact fun t ht ↦ ⟨hA t ht,hr0⟩
  have hT₂ : MapsTo (fun t : ℝ ↦ ((0 : ℝ),t)) (Icc 0 δ) e.target := by
    rw [hTarget]; exact fun t ht ↦ ⟨hr0,hA t ht⟩
  have hU₁ : (fun t : ℝ ↦ e.symm (t,0)) '' Icc 0 δ ⊆ Uᶜ := by
    rintro z ⟨t,ht,rfl⟩
    have hSrc := e.map_target (hT₁ ht)
    apply hExcluded _ (hSource hSrc)
    right
    apply sub_eq_zero.mp
    exact (congrArg Prod.snd (hCoord hSrc)).symm.trans (congrArg Prod.snd (e.right_inv (hT₁ ht)))
  have hU₂ : (fun t : ℝ ↦ e.symm (0,t)) '' Icc 0 δ ⊆ Uᶜ := by
    rintro z ⟨t,ht,rfl⟩
    have hSrc := e.map_target (hT₂ ht)
    apply hExcluded _ (hSource hSrc)
    left
    apply sub_eq_zero.mp
    exact (congrArg Prod.fst (hCoord hSrc)).symm.trans (congrArg Prod.fst (e.right_inv (hT₂ ht)))
  refine not_minimizing_at_closed_complement_quadrant e hp h0 hpq he heInv hδ hT₁ hT₂ hU₁ hU₂ ?_
  let γ : ℝ → ℂ := fun t ↦ p+t • (q-p)
  have hγ : ContinuousAt γ 0 := (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have hS : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ e.source := by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    apply hγ.eventually (e.open_source.mem_nhds ?_)
    simpa only [γ,zero_smul,add_zero] using hp
  have hB : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Iio 1 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [hS,hB,self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht ht₁ ht₀
  have hSeg : γ t ∈ openSegment ℝ p q := by
    simpa only [γ,AffineMap.lineMap_apply_module',add_comm] using
      lineMap_mem_openSegment ℝ p q (show t ∈ Ioo 0 1 from ⟨ht₀,ht₁⟩)
  have hSigns := hSide (γ t) ⟨hChord hSeg,hSource ht⟩
  change 0 ≤ (e (γ t)).1 ∧ 0 ≤ (e (γ t)).2
  rw [hCoord ht]
  exact ⟨sub_nonneg.mpr hSigns.1,sub_nonneg.mpr hSigns.2⟩

end LeanGeometry.Ilmanen1995
