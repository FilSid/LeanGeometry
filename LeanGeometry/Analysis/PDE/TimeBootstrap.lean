module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Abel

/-!
# Time regularity of a spatially smooth evolution on a closed cylinder

This is a bootstrap for the time derivatives in Tosatti, KAWA §3.3, p. 15.
Space derivatives come from a separate regularity argument. No differentiability
across the temporal boundary is assumed.
-/

public section
namespace LeanGeometry
noncomputable section
open Set Filter MeasureTheory Asymptotics
open scoped Topology ContDiff Interval

universe v

variable {E F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set E} {T : ℝ}
local notation "J" => Icc (0 : ℝ) T

private def dx (f : E × ℝ → F) (p : E × ℝ) := fderiv ℝ (fun y => f (y, p.2)) p.1

variable {u q : E × ℝ → F}

private theorem dt_dx [CompleteSpace F] (ho : IsOpen Ω)
    (hu : ∀ p ∈ Ω ×ˢ J, DifferentiableAt ℝ (fun y => u (y, p.2)) p.1)
    (hc : ContinuousOn q (Ω ×ˢ J))
    (hq : ∀ p ∈ Ω ×ˢ J, DifferentiableAt ℝ (fun y => q (y, p.2)) p.1)
    (hd : ContinuousOn (dx q) (Ω ×ˢ J))
    (ht : ∀ p ∈ Ω ×ˢ J, HasDerivWithinAt (fun s => u (p.1, s)) (q p) J p.2)
    (p : E × ℝ) (hp : p ∈ Ω ×ˢ J) :
    HasDerivWithinAt (fun s => dx u (p.1, s)) (dx q p) J p.2 := by
  have hT := hp.2.1.trans hp.2.2
  -- Clamp the integrand alone, to apply the fundamental theorem at both endpoints.
  let g := fun s : ℝ => dx q (p.1, projIcc 0 T hT s)
  have hg : Continuous g :=
    hd.comp_continuous (f := fun s => (p.1, (projIcc 0 T hT s : ℝ)))
      (continuous_const.prodMk (continuous_subtype_val.comp continuous_projIcc))
      (fun s => ⟨hp.1, (projIcc 0 T hT s).property⟩)
  have eg : ∀ s ∈ J, g s = dx q (p.1, s) := by
    intro s hs
    simp only [g, projIcc_of_mem hT hs]
  have eq : ∀ t ∈ J, dx u (p.1, t) = dx u (p.1, 0) + ∫ s in (0 : ℝ)..t, g s := by
    intro t h
    have hs : Icc (0 : ℝ) t ⊆ J := Icc_subset_Icc_right h.2
    have sub : uIcc 0 t ⊆ J := uIcc_of_le h.1 ▸ hs
    have hev : (fun y => ∫ s in (0 : ℝ)..t, q (y, s)) =ᶠ[𝓝 p.1]
        (fun y => u (y, t) - u (y, 0)) := by
      filter_upwards [ho.mem_nhds hp.1] with y hy
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun s => u (y, s)) h.1
      · exact fun s hst => (ht (y, s) ⟨hy, hs hst⟩).continuousWithinAt.mono hs
      · intro s hst
        exact (ht (y, s) ⟨hy, hs (Ioo_subset_Icc_self hst)⟩).hasDerivAt
          (mem_of_superset (Icc_mem_nhds hst.1 hst.2) hs)
      · exact (hc.comp (f := fun s => (y, s))
          (continuous_const.prodMk continuous_id).continuousOn
          (fun _ hst => ⟨hy, sub hst⟩)).intervalIntegrable
    -- Differentiate the integrated evolution in space.
    have H := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
      (𝕜 := ℝ) (μ := volume) (f := fun y s => q (y, s)) (a := 0) (b := t) (ho.mem_nhds hp.1)
      (hc.mono (prod_mono_right sub))
      (fun s hst x hx => (hq (x, s) ⟨hx, sub hst⟩).differentiableWithinAt)
      (hd.mono (prod_mono_right sub))
    have eqd := (H.congr_of_eventuallyEq hev.symm).fderiv
    rw [fderiv_fun_sub (hu (p.1, t) ⟨hp.1, h⟩) (hu (p.1, 0) ⟨hp.1, left_mem_Icc.mpr hT⟩)] at eqd
    rw [intervalIntegral.integral_congr (g := fun s => dx q (p.1, s))
      (fun s hst => eg s (sub hst)), add_comm]
    exact sub_eq_iff_eq_add.mp eqd
  have H := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 p.2)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  rw [eg _ hp.2] at H
  exact (H.hasDerivWithinAt.const_add _).congr eq (eq p.2 hp.2)

private theorem joint_deriv
    (hu : ∀ p ∈ Ω ×ˢ J, DifferentiableAt ℝ (fun y => u (y, p.2)) p.1)
    (hc : ContinuousOn q (Ω ×ˢ J))
    (ht : ∀ p ∈ Ω ×ˢ J, HasDerivWithinAt (fun s => u (p.1, s)) (q p) J p.2)
    (p : E × ℝ) (hp : p ∈ Ω ×ˢ J) :
    HasFDerivWithinAt u ((dx u p).coprod (ContinuousLinearMap.toSpanSingleton ℝ (q p)))
      (Ω ×ˢ J) p := by
  rw [hasFDerivWithinAt_iff_isLittleO]
  let l := 𝓝[Ω ×ˢ J] p
  have hv : Tendsto Prod.snd l (𝓝 p.2) :=
    continuousAt_snd.tendsto.mono_left nhdsWithin_le_nhds
  have hw : Tendsto Prod.fst l (𝓝 p.1) :=
    continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds
  have hprod : Tendsto (fun z : (E × ℝ) × ℝ => (z.1.1, z.2)) (l ×ˢ 𝓝[J] p.2) l := by
    unfold l
    rw [nhdsWithin_prod_eq p.1 p.2]
    exact (tendsto_fst.comp tendsto_fst).prodMk tendsto_snd
  -- Control the remainder along an entire time segment in the closed interval.
  have htime : (fun z : E × ℝ => u z - u (z.1, p.2) -
      ContinuousLinearMap.toSpanSingleton ℝ (q p) (z.2 - p.2)) =o[l] fun z => z.2 - p.2 := by
    rw [isLittleO_iff]
    intro ε hε
    let D := fun z => ContinuousLinearMap.toSpanSingleton ℝ (q z)
    have hd : Tendsto (fun z : (E × ℝ) × ℝ => D (z.1.1, z.2)) (l ×ˢ 𝓝[J] p.2) (𝓝 (D p)) :=
      ((ContinuousLinearMap.smulRightL ℝ ℝ F (ContinuousLinearMap.id ℝ ℝ)).continuous.tendsto
        (q p)).comp ((hc p hp).tendsto.comp hprod)
    have seg : ∀ᶠ z in l, segment ℝ p.2 z.2 ⊆ J := by
      filter_upwards [self_mem_nhdsWithin] with z hz using
        (convex_Icc (0 : ℝ) T).segment_subset hp.2 hz.2
    have near : ∀ᶠ z in l, ∀ t ∈ segment ℝ p.2 z.2, dist (D (z.1, t)) (D p) < ε :=
      Filter.Eventually.segment_of_prod_nhdsWithin
        (r := fun (z : E × ℝ) t => dist (D (z.1, t)) (D p) < ε)
        (tendsto_const_nhds (x := p.2)) hv (Metric.tendsto_nhds.mp hd ε hε) seg
    filter_upwards [self_mem_nhdsWithin, seg, near] with z hz hs hn
    exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := fun t => u (z.1, t)) (f' := fun t => D (z.1, t)) (φ := D p)
      (fun t h => (ht (z.1, t) ⟨hz.1, hs h⟩).hasFDerivWithinAt.mono hs)
      (fun t h => (by simpa only [dist_eq_norm_sub] using (hn t h).le))
      (convex_segment ..) (left_mem_segment ..) (right_mem_segment ..)
  calc
    _ = fun z => (u (z.1, p.2) - u p - dx u p (z.1 - p.1)) +
          (u z - u (z.1, p.2) - ContinuousLinearMap.toSpanSingleton ℝ (q p) (z.2 - p.2)) := by
      funext z
      simp only [ContinuousLinearMap.coprod_apply, Prod.fst_sub, Prod.snd_sub]
      abel
    _ =o[l] fun z => z - p := by
      apply IsLittleO.add
      · exact ((hu p hp).hasFDerivAt.isLittleO.comp_tendsto hw).trans_isBigO
          (by simp [isBigO_of_le, Prod.norm_def])
      · exact htime.trans_isBigO (by simp [isBigO_of_le, Prod.norm_def])

variable [FiniteDimensional ℝ E] {k m : ℕ}

private theorem joint_succ (ho : IsOpen Ω) (hT : 0 < T)
    (hu : ∀ p ∈ Ω ×ˢ J, DifferentiableAt ℝ (fun y => u (y, p.2)) p.1)
    (hd : ContDiffOn ℝ k (dx u) (Ω ×ˢ J))
    (hq : ContDiffOn ℝ k q (Ω ×ˢ J))
    (ht : ∀ p ∈ Ω ×ˢ J, HasDerivWithinAt (fun s => u (p.1, s)) (q p) J p.2) :
    ContDiffOn ℝ (k + 1) u (Ω ×ˢ J) := by
  apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
    (ho.uniqueDiffOn.prod (uniqueDiffOn_Icc hT))).mpr
  refine ⟨by simp, _, ?_, joint_deriv hu hq.continuousOn ht⟩
  rw [contDiffOn_clm_apply]
  intro v
  exact (hd.clm_apply (contDiffOn_const (c := v.1))).add
    ((contDiffOn_const (c := v.2)).smul hq)

-- The first m spatial derivatives, including the function, are jointly C^k.
private def Jets (Ω : Set E) (T : ℝ) (k : ℕ) :
    ℕ → {G : Type v} → [NormedAddCommGroup G] → [NormedSpace ℝ G] → (E × ℝ → G) → Prop
  | 0, _, _, _, f => ContDiffOn ℝ k f (Ω ×ˢ Icc 0 T)
  | m + 1, _, _, _, f => Jets Ω T k m f ∧
      (∀ p ∈ Ω ×ˢ Icc 0 T, DifferentiableAt ℝ (fun y => f (y, p.2)) p.1) ∧ Jets Ω T k m (dx f)

omit [FiniteDimensional ℝ E] in
private theorem Jets.congr (ho : IsOpen Ω) (h : Jets Ω T k m u) (he : EqOn q u (Ω ×ˢ J)) :
    Jets Ω T k m q := by
  induction m generalizing F with
  | zero => rw [Jets] at h ⊢; exact h.congr he
  | succ m ih =>
    rw [Jets] at h ⊢
    have he' : ∀ p ∈ Ω ×ˢ J, (fun y => q (y, p.2)) =ᶠ[𝓝 p.1] (fun y => u (y, p.2)) := by
      intro p hp
      filter_upwards [ho.mem_nhds hp.1] with y hy using he (show (y, p.2) ∈ Ω ×ˢ J from ⟨hy, hp.2⟩)
    exact ⟨ih h.1 he, fun p hp => (h.2.1 p hp).congr_of_eventuallyEq (he' p hp),
      ih h.2.2 (fun p hp => (he' p hp).fderiv_eq)⟩

omit [FiniteDimensional ℝ E] in
private theorem jets_of_contDiffOn (ho : IsOpen Ω) (hT : 0 < T)
    (hw : ContDiffOn ℝ ∞ u (Ω ×ˢ J)) : Jets Ω T k m u := by
  induction m generalizing F with
  | zero => rw [Jets]; exact contDiffOn_infty.mp hw k
  | succ m ih =>
    have hd : ∀ p ∈ Ω ×ˢ J, HasFDerivAt (fun y => u (y, p.2))
        ((fderivWithin ℝ u (Ω ×ˢ J) p).comp (ContinuousLinearMap.inl ℝ E ℝ)) p.1 := by
      intro p hp
      exact (hw.differentiableOn (by simp) p hp).hasFDerivWithinAt.comp_hasFDerivAt p.1
        (g := u) (t := Ω ×ˢ J)
        (hasFDerivAt_prodMk_left p.1 p.2)
        ((ho.eventually_mem hp.1).mono fun _ hy => ⟨hy, hp.2⟩)
    rw [Jets]
    refine ⟨ih hw, fun p hp => (hd p hp).differentiableAt, ih ?_⟩
    exact ((hw.fderivWithin (ho.uniqueDiffOn.prod (uniqueDiffOn_Icc hT)) (by simp)).clm_comp
      (contDiffOn_const (c := ContinuousLinearMap.inl ℝ E ℝ))).congr fun p hp => (hd p hp).fderiv

-- Pairing and postcomposition are proved together by induction on the jet order.
private theorem jets_closed (ho : IsOpen Ω) (k m : ℕ) :
    (∀ {G H : Type v} [NormedAddCommGroup G] [NormedSpace ℝ G]
        [NormedAddCommGroup H] [NormedSpace ℝ H] {f : E × ℝ → G} {g : E × ℝ → H},
      Jets Ω T k m f → Jets Ω T k m g → Jets Ω T k m (fun p => (f p, g p))) ∧
    (∀ {G H : Type v} [NormedAddCommGroup G] [NormedSpace ℝ G]
        [NormedAddCommGroup H] [NormedSpace ℝ H] {f : E × ℝ → G} {φ : G → H},
      Jets Ω T k m f → (∀ p ∈ Ω ×ˢ J, ContDiffAt ℝ ∞ φ (f p)) → Jets Ω T k m (φ ∘ f)) := by
  induction m with
  | zero =>
    constructor
    · intro G H _ _ _ _ f g hf hg
      rw [Jets] at hf hg ⊢
      exact hf.prodMk hg
    · intro G H _ _ _ _ f φ hf hφ
      rw [Jets] at hf ⊢
      exact fun p hp => ((hφ p hp).of_le (by simp)).comp_contDiffWithinAt p (hf p hp)
  | succ m ih =>
    constructor
    · intro G H _ _ _ _ f g hf hg
      rw [Jets] at hf hg ⊢
      refine ⟨ih.1 hf.1 hg.1, fun p hp => (hf.2.1 p hp).prodMk (hg.2.1 p hp), ?_⟩
      have hprod : ContDiff ℝ ∞ (fun L : (E →L[ℝ] G) × (E →L[ℝ] H) => L.1.prod L.2) := by
        rw [← contDiffOn_univ, contDiffOn_clm_apply]
        intro v
        exact (contDiffOn_fst.clm_apply (contDiffOn_const (c := v))).prodMk
          (contDiffOn_snd.clm_apply (contDiffOn_const (c := v)))
      apply (ih.2 (ih.1 hf.2.2 hg.2.2) (fun _ _ => hprod.contDiffAt)).congr ho
      exact fun p hp => (hf.2.1 p hp).fderiv_prodMk (hg.2.1 p hp)
    · intro G H _ _ _ _ f φ hf hφ
      rw [Jets] at hf ⊢
      have hφ' := fun p hp => (hφ p hp).differentiableAt (by simp)
      refine ⟨ih.2 hf.1 hφ, fun p hp => (hφ' p hp).comp p.1 (hf.2.1 p hp), ?_⟩
      have hcomp : ContDiff ℝ ∞ (fun L : (G →L[ℝ] H) × (E →L[ℝ] G) => L.1.comp L.2) :=
        contDiff_fst.clm_comp contDiff_snd
      have hd := ih.2 hf.1 (φ := fderiv ℝ φ) fun p hp => (hφ p hp).fderiv_right (by simp)
      apply (ih.2 (ih.1 hd hf.2.2) (fun _ _ => hcomp.contDiffAt)).congr ho
      exact fun p hp => fderiv_comp p.1 (hφ' p hp) (hf.2.1 p hp)

omit [FiniteDimensional ℝ E] in
private theorem jets_zero
    (hu : ∀ p ∈ Ω ×ˢ J, ContDiffAt ℝ ∞ (fun y => u (y, p.2)) p.1)
    (hc : ∀ n, ContinuousOn (fun p : E × ℝ =>
      iteratedFDeriv ℝ n (fun y => u (y, p.2)) p.1) (Ω ×ˢ J)) : Jets Ω T 0 m u := by
  induction m generalizing F with
  | zero =>
    rw [Jets, Nat.cast_zero, contDiffOn_zero]
    apply ((continuousMultilinearCurryFin0 ℝ E F).continuous.comp_continuousOn (hc 0)).congr
    exact fun p _ => (iteratedFDeriv_zero_apply (𝕜 := ℝ) (x := p.1)
      (f := fun y => u (y, p.2)) 0).symm
  | succ m ih =>
    rw [Jets]
    refine ⟨ih hu hc, fun p hp => (hu p hp).differentiableAt (by simp), ih ?_ ?_⟩
    · exact fun p hp => (hu p hp).fderiv_right (by simp)
    · intro n
      apply ((continuousMultilinearCurryRightEquiv' ℝ n E F).continuous.comp_continuousOn
        (hc (n + 1))).congr
      intro p _
      rw [Function.comp_apply, iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
        LinearIsometryEquiv.apply_symm_apply]
      rfl

omit [FiniteDimensional ℝ E] in
private theorem jets_dx (h : ∀ n, Jets Ω T k n u) (n : ℕ) : Jets Ω T k n (dx u) := by
  have H := h (n + 1)
  rw [Jets] at H
  exact H.2.2

omit [FiniteDimensional ℝ E] in
private theorem jets_differentiableAt (h : ∀ n, Jets Ω T k n u) :
    ∀ p ∈ Ω ×ˢ J, DifferentiableAt ℝ (fun y => u (y, p.2)) p.1 := by
  have H := h (0 + 1)
  rw [Jets] at H
  exact H.2.1

omit [FiniteDimensional ℝ E] in
private theorem jets_contDiffOn (h : ∀ n, Jets Ω T k n u) :
    ContDiffOn ℝ k u (Ω ×ˢ J) := by
  have H := h 0
  rwa [Jets] at H

private theorem jets_succ [CompleteSpace F] (ho : IsOpen Ω) (hT : 0 < T)
    (hu : ∀ n, Jets Ω T k n u) (hq : ∀ n, Jets Ω T k n q)
    (ht : ∀ p ∈ Ω ×ˢ J, HasDerivWithinAt (fun s => u (p.1, s)) (q p) J p.2) :
    Jets Ω T (k + 1) m u := by
  induction m generalizing F with
  | zero =>
    rw [Jets, Nat.cast_add, Nat.cast_one]
    exact joint_succ ho hT (jets_differentiableAt hu) (jets_contDiffOn (jets_dx hu))
      (jets_contDiffOn hq) ht
  | succ m ih =>
    rw [Jets]
    refine ⟨ih hu hq ht, jets_differentiableAt hu, ih (jets_dx hu) (jets_dx hq) ?_⟩
    exact dt_dx ho (jets_differentiableAt hu) (jets_contDiffOn hq).continuousOn
      (jets_differentiableAt hq) (jets_contDiffOn (jets_dx hq)).continuousOn ht

/-- Bootstrap a second-order evolution with smooth coefficients on the closed
slab. Only the spatial derivatives of the solution are assumed jointly
continuous. Time derivatives at the boundary are one-sided. -/
theorem contDiffOn_of_spatial_jets_evolution_with_coefficients
    [CompleteSpace F] {G : Type v} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (ho : IsOpen Ω) (hT : 0 < T)
    (w : E × ℝ → G) (hw : ContDiffOn ℝ ∞ w (Ω ×ˢ J))
    (φ : G × F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F) → F)
    (hu : ∀ p ∈ Ω ×ˢ J, ContDiffAt ℝ ∞ (fun y => u (y, p.2)) p.1)
    (hc : ∀ n, ContinuousOn (fun p : E × ℝ =>
      iteratedFDeriv ℝ n (fun y => u (y, p.2)) p.1) (Ω ×ˢ J))
    (hφ : ∀ p ∈ Ω ×ˢ J, ContDiffAt ℝ ∞ φ
      (w p, u p, fderiv ℝ (fun y => u (y, p.2)) p.1,
        fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1))
    (ht : ∀ p ∈ Ω ×ˢ J, HasDerivWithinAt (fun s => u (p.1, s))
      (φ (w p, u p, fderiv ℝ (fun y => u (y, p.2)) p.1,
        fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1)) J p.2) :
    ContDiffOn ℝ ∞ u (Ω ×ˢ J) := by
  have hall : ∀ k n, Jets Ω T k n u := by
    intro k
    induction k with
    | zero => exact fun _ => jets_zero hu hc
    | succ k ih =>
      let v := fun p => (w p, u p, dx u p, dx (dx u) p)
      have hq : ∀ n, Jets Ω T k n (φ ∘ v) := by
        intro n
        have h := jets_closed (T := T) ho k n
        exact h.2 (h.1 (jets_of_contDiffOn ho hT hw) (h.1 (ih n)
          (h.1 (jets_dx ih n) (jets_dx (jets_dx ih) n)))) hφ
      exact fun _ => jets_succ ho hT ih hq ht
  exact contDiffOn_infty.mpr fun k => jets_contDiffOn (hall k)

/-- A second-order evolution with jointly continuous spatial derivatives of all
orders is smooth in space and time, up to both ends of the slab. The right-hand
side only needs to be smooth at the jets actually attained by the solution.
This gives the time bootstrap after obtaining spatial regularity in the local
parabolic equation in Tosatti, KAWA §3.3. -/
theorem contDiffOn_of_spatial_jets_evolution [CompleteSpace F]
    (ho : IsOpen Ω) (hT : 0 < T)
    (φ : (E × ℝ) × F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F) → F)
    (hu : ∀ p ∈ Ω ×ˢ J, ContDiffAt ℝ ∞ (fun y => u (y, p.2)) p.1)
    (hc : ∀ n, ContinuousOn (fun p : E × ℝ =>
      iteratedFDeriv ℝ n (fun y => u (y, p.2)) p.1) (Ω ×ˢ J))
    (hφ : ∀ p ∈ Ω ×ˢ J, ContDiffAt ℝ ∞ φ
      (p, u p, fderiv ℝ (fun y => u (y, p.2)) p.1,
        fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1))
    (ht : ∀ p ∈ Ω ×ˢ J, HasDerivWithinAt (fun s => u (p.1, s))
      (φ (p, u p, fderiv ℝ (fun y => u (y, p.2)) p.1,
        fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1)) J p.2) :
    ContDiffOn ℝ ∞ u (Ω ×ˢ J) := by
  exact contDiffOn_of_spatial_jets_evolution_with_coefficients ho hT id contDiffOn_id φ
    hu hc hφ ht

end
end LeanGeometry
