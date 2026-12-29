module

public import LeanGeometry.Bridges.Kahler.HorizontalTranslation
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! # Ordered products of orthonormal gradient translations

Combine real and imaginary gradient flows in a finite order. At each step
record the spatial isometry and the joint real derivative, factoring out
the spatial isometry on the left. This formula is additive in the shift.
When all components are included the derivative is complex linear.
The inverse uses the reverse order, without a commutation assumption.
-/

public section

namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Filter Set Complex
open scoped Manifold ContDiff Topology

variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "C" => (Fin d → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

private def translates (hw : IsPositiveForm w) (s : Fin d → FunR) (Z : X → C)
    (t : C → C) (A : C → X → X) : Prop :=
  Continuous (Function.uncurry A) ∧ (∀ u x, Z (A u x) = Z x + t u) ∧
  ∀ u (e q : Chart n X) z, z ∈ e.val.target → A u (e.val.symm z) ∈ q.val.source →
    let F := fun p : C × V ↦ q.val (A p.1 (e.val.symm p.2))
    DifferentiableAt ℝ F (u,z) ∧ ∃ D : V →L[ℂ] V,
      (∀ v b, w.val q (F (u,z)) ![D v,D b] = w.val e z ![v,b]) ∧
      (∀ i, D (hw.chartGradient (s i) e z) = hw.chartGradient (s i) q (F (u,z))) ∧
      ∀ a v, fderiv ℝ F (u,z) (a,v) =
        D (v + ∑ i, t a i • hw.chartGradient (s i) e z)

variable {hw : IsPositiveForm w} {s : Fin d → C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {Z : X → (Fin d → ℂ)}
    {t r : (Fin d → ℂ) → (Fin d → ℂ)} {A B : (Fin d → ℂ) → X → X}

private theorem translates.comp (hA : translates hw s Z t A) (hB : translates hw s Z r B) :
    translates hw s Z (t + r) (fun u x ↦ A u (B u x)) := by
  refine ⟨hA.1.comp (continuous_fst.prodMk hB.1), fun u x ↦ ?_, ?_⟩
  · rw [hA.2.1, hB.2.1, add_assoc, add_comm (r u), Pi.add_apply]
  intro u e q z hz hq
  let m := achart V (B u (e.val.symm z))
  have hm : B u (e.val.symm z) ∈ m.val.source := mem_chart_source _ _
  let G := fun p : C × V ↦ m.val (B p.1 (e.val.symm p.2))
  let F := fun p : C × V ↦ q.val (A p.1 (m.val.symm p.2))
  let H := fun p : C × V ↦ (p.1, G p)
  have he : m.val.symm (G (u,z)) = B u (e.val.symm z) := m.val.left_inv hm
  have hg : A u (m.val.symm (G (u,z))) ∈ q.val.source := by rwa [he]
  obtain ⟨hd, D, hi, hs, hu⟩ := hB.2.2 u e m z hz hm
  obtain ⟨hf, L, hl, ht, hv⟩ := hA.2.2 u m q (G (u,z)) (m.val.map_source hm) hg
  have hnear : (fun p : C × V ↦ q.val (A p.1 (B p.1 (e.val.symm p.2)))) =ᶠ[𝓝 (u,z)] F ∘ H := by
    have hc : ContinuousAt (fun p : C × V ↦ B p.1 (e.val.symm p.2)) (u,z) :=
      hB.1.continuousAt.comp (continuousAt_fst.prodMk
        ((e.val.continuousAt_symm hz).comp continuousAt_snd))
    filter_upwards [hc.eventually (m.val.open_source.eventually_mem hm)] with p hp
    exact congrArg (fun x ↦ q.val (A p.1 x)) (m.val.left_inv hp).symm
  have hD := (show DifferentiableAt ℝ F (H (u,z)) from hf).hasFDerivAt.comp (u,z)
    (hasFDerivAt_fst.prodMk (show DifferentiableAt ℝ G (u,z) from hd).hasFDerivAt)
  refine ⟨hD.differentiableAt.congr_of_eventuallyEq hnear, L.comp D, ?_, ?_, ?_⟩
  · exact fun v b ↦ (congrArg (fun y ↦ w.val q y ![L (D v),L (D b)])
      hnear.eq_of_nhds).trans ((hl _ _).trans (hi v b))
  · intro i
    rw [ContinuousLinearMap.comp_apply, hs, ht]
    exact congrArg (hw.chartGradient (s i) q) hnear.eq_of_nhds.symm
  · intro a v
    rw [hnear.fderiv_eq, hD.fderiv]
    change fderiv ℝ F (u, G (u,z)) (a, fderiv ℝ G (u,z) (a,v)) = L (D _)
    rw [hv, hu]
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add, map_sum, map_smul, hs]
    rw [add_assoc, add_comm (∑ i, r a i • _)]

private def has_shift (hw : IsPositiveForm w) (s : Fin d → FunR) (Z : X → C)
    (t : C → C) : Prop :=
  ∃ A B : C → X → X, (∀ u x, A u (B u x) = x) ∧ (∀ u x, B u (A u x) = x) ∧
    translates hw s Z t A ∧ translates hw s Z (-t) B ∧ ∀ x, A 0 x = x

private theorem has_shift.add (ht : has_shift hw s Z t) (hr : has_shift hw s Z r) :
    has_shift hw s Z (t + r) := by
  obtain ⟨A,B,h,k,ha,hb,h0⟩ := ht
  obtain ⟨P,Q,p,q,hp,hq,p0⟩ := hr
  refine ⟨fun u x ↦ A u (P u x), fun u x ↦ Q u (B u x), fun u x ↦ ?_, fun u x ↦ ?_,
    ha.comp hp, ?_, fun x ↦ (congrArg (A 0) (p0 x)).trans (h0 x)⟩
  · simp only [p, h]
  · simp only [k, q]
  · rw [neg_add_rev]
    exact hq.comp hb

private theorem shift_zero (hw : IsPositiveForm w) (s : Fin d → FunR) (Z : X → C) :
    has_shift hw s Z 0 := by
  have hi : translates hw s Z 0 (fun _ ↦ id) := by
    refine ⟨continuous_snd, fun u x ↦ (add_zero _).symm, ?_⟩
    intro u e q z hz hq
    let f := q.val ∘ e.val.symm
    have hd : DifferentiableAt ℂ f z :=
      (chart_change_contDiffAt e q hz hq).differentiableAt (by simp)
    have h := (hd.hasFDerivAt.restrictScalars ℝ).comp (u,z) (f := Prod.snd) hasFDerivAt_snd
    refine ⟨h.differentiableAt, fderiv ℂ f z, ?_, fun i ↦ hw.chartGradient_change (s i) e q hz hq,
      fun a v ↦ ?_⟩
    · intro v b
      rw [w.property.2.2 e q z hz hq]
      rfl
    · change fderiv ℝ (f ∘ Prod.snd) (u,z) (a,v) = _
      rw [h.fderiv]
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
      rfl
  exact ⟨_, _, fun _ _ ↦ rfl, fun _ _ ↦ rfl, hi, by rwa [neg_zero], fun _ ↦ rfl⟩

private theorem shift_sum (p : Fin d → C → C)
    (h : ∀ i, has_shift hw s Z (p i)) (u : Finset (Fin d)) :
    has_shift hw s Z (∑ i ∈ u, p i) := by
  induction u using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact shift_zero hw s Z
  | @insert i u hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih


private theorem real_variation {F : ℝ → V → V} {u : C} {z g : V} (p : C →L[ℝ] ℝ)
    (hd : DifferentiableAt ℝ (Function.uncurry F) (p u,z))
    (hs : DifferentiableAt ℂ (F (p u)) z)
    (ht : HasDerivAt (fun r ↦ F r z) g (p u)) :
    let H := fun x : C × V ↦ F (p x.1) x.2
    DifferentiableAt ℝ H (u,z) ∧ ∀ a v,
      fderiv ℝ H (u,z) (a,v) = fderiv ℂ (F (p u)) z v + p a • g := by
  let D := fderiv ℝ (Function.uncurry F) (p u,z)
  have h₁ := (hd.hasFDerivAt.comp (p u) (f := fun r ↦ (r,z))
    (hasFDerivAt_prodMk_left (p u) z)).unique ht.hasFDerivAt
  have h₂ := (hd.hasFDerivAt.comp z (f := fun y ↦ (p u,y))
    (hasFDerivAt_prodMk_right (p u) z)).unique (hs.hasFDerivAt.restrictScalars ℝ)
  let L := (p.comp (ContinuousLinearMap.fst ℝ C V)).prod (ContinuousLinearMap.snd ℝ C V)
  have h := hd.hasFDerivAt.comp (u,z) (f := L) L.hasFDerivAt
  refine ⟨h.differentiableAt, fun a v ↦ ?_⟩
  change fderiv ℝ (Function.uncurry F ∘ L) (u,z) (a,v) = _
  rw [h.fderiv]
  change D (p a,v) = _
  rw [show (p a,v) = (0,v) + (p a,0) by simp, map_add]
  exact congrArg₂ (· + ·) (DFunLike.congr_fun h₂ v) (DFunLike.congr_fun h₁ (p a))

private def has_flow (hw : IsPositiveForm w) (f : FunR) : Prop :=
  ∃ Φ : Flow ℝ X, (∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ) ∧
    (∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let F := fun a ↦ q.val ∘ Φ a ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z)) ∧
    ∀ t (e : Chart n X) z, z ∈ e.val.target → ∀ v b,
      pullbackPairing w (Φ t) e z v b = w.val e z ![v,b]

private theorem shift_of_flow (f : FunR) (hf : has_flow hw f)
    (k : Fin d → ℝ) (hk : ∀ i x, hw.gradientPair (s i) f x = k i)
    (c : C) (hZ : ∀ (Φ : Flow ℝ X), (∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ) →
      ∀ t x, Z (Φ t x) = Z x + t • c)
    (hc : ∀ (e : Chart n X) z, z ∈ e.val.target →
      ∑ i, c i • hw.chartGradient (s i) e z = hw.chartGradient f e z)
    (p : C →L[ℝ] ℝ) : has_shift hw s Z (fun u ↦ p u • c) := by
  obtain ⟨Φ,hγ,hd,hi⟩ := hf
  have ha (l : C →L[ℝ] ℝ) : translates hw s Z (fun u ↦ l u • c) (fun u ↦ Φ (l u)) := by
    refine ⟨Φ.continuous (l.continuous.comp continuous_fst) continuous_snd,
      fun u ↦ hZ Φ hγ (l u), ?_⟩
    intro u e q z hz hq
    let F := fun a ↦ q.val ∘ Φ a ∘ e.val.symm
    have hs : DifferentiableAt ℂ (F (l u)) z := (hd (l u) e q z hz hq).1.differentiableAt two_ne_zero
    have ht : HasDerivAt (fun a ↦ F a z) (hw.chartGradient f q (F (l u) z)) (l u) :=
      (hγ _ _ trivial).2 q hq
    obtain ⟨hd',hD⟩ := real_variation (u := u) l
      ((hd (l u) e q z hz hq).2.differentiableAt two_ne_zero) hs ht
    have hg (i : Fin d) := hw.chartGradient_flow_of_translate Φ hd hi (s i)
      (hw.translate_eq_of_gradientPair f Φ hγ (s i) (hk i)) (l u) e q hz hq
    refine ⟨hd', fderiv ℂ (F (l u)) z, fun v b ↦ ?_, hg, fun a v ↦ ?_⟩
    · exact (pullbackPairing_apply w (Φ.continuous continuous_const continuous_id)
        e q hz hq hs v b).symm.trans (hi _ e z hz v b)
    · refine (hD a v).trans ?_
      rw [map_add, map_sum, ← hc q (F (l u) z) (q.val.map_source hq), Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.smul_apply, map_smul, hg, F]
      rw [smul_assoc]
  refine ⟨fun u ↦ Φ (p u), fun u ↦ Φ (-p u), fun u x ↦ ?_, fun u x ↦ ?_, ha p, ?_, ?_⟩
  · change Φ (p u) (Φ (-p u) x) = _
    rw [← Φ.map_add, add_neg_cancel, Φ.map_zero_apply]
  · change Φ (-p u) (Φ (p u) x) = _
    rw [← Φ.map_add, neg_add_cancel, Φ.map_zero_apply]
  · simpa only [_root_.neg_apply, neg_smul, Pi.neg_def] using ha (-p)
  · intro x
    change Φ (p 0) x = x
    rw [map_zero, Φ.map_zero_apply]

private theorem full_shift (hw : IsPositiveForm w) (s r : Fin d → FunR) (Z : X → C)
    (hZ : ∀ x i, Z x i = (s i x : ℂ) + I * (r i x : ℂ))
    (hI : ∀ i (e : Chart n X) z, z ∈ e.val.target →
      hw.chartGradient (r i) e z = I • hw.chartGradient (s i) e z)
    (hs : ∀ i, has_flow hw (s i)) (hr : ∀ i, has_flow hw (r i))
    (hss : ∀ i j x, hw.gradientPair (s i) (s j) x = if i = j then 1 else 0)
    (hrr : ∀ i j x, hw.gradientPair (r i) (r j) x = if i = j then 1 else 0)
    (hsr : ∀ i j x, hw.gradientPair (s i) (r j) x = 0) :
    has_shift hw s Z id := by
  let P := fun i (u : C) ↦ (u i).re • (Pi.single i 1 : C)
  let Q := fun i (u : C) ↦ (u i).im • (Pi.single i I : C)
  have hp (i : Fin d) : has_shift hw s Z (P i) := by
    refine shift_of_flow (s i) (hs i) _ (fun j ↦ hss j i) (Pi.single i 1) ?_ ?_
      (reCLM.comp (ContinuousLinearMap.proj i))
    · intro Φ hγ t x
      funext j
      have h (y : X) : hw.gradientPair (r j) (s i) y = 0 :=
        (hw.gradientPair_comm _ _ y).trans (hsr i j y)
      rw [Pi.add_apply, Pi.smul_apply, hZ, hZ, hw.translate_eq_of_gradientPair _ Φ hγ _ h,
        hw.translate_eq_of_gradientPair _ Φ hγ _ (hss j i)]
      by_cases he : j = i <;> simp [he, real_smul, add_right_comm]
    · intro e z _
      simp [Pi.single_apply, ite_smul]
  have hq (i : Fin d) : has_shift hw s Z (Q i) := by
    refine shift_of_flow (r i) (hr i) _ (fun j ↦ hsr j i) (Pi.single i I) ?_ ?_
      (imCLM.comp (ContinuousLinearMap.proj i))
    · intro Φ hγ t x
      funext j
      rw [Pi.add_apply, Pi.smul_apply, hZ, hZ, hw.translate_eq_of_gradientPair _ Φ hγ _ (hsr j i),
        hw.translate_eq_of_gradientPair _ Φ hγ _ (hrr j i)]
      by_cases he : j = i <;> simp [he, real_smul, add_mul, mul_comm I, add_assoc]
    · intro e z hz
      simp [Pi.single_apply, ite_smul, hI i e z hz]
  have he : (∑ i, P i) + (∑ i, Q i) = id := by
    funext u j
    simp [Finset.sum_apply, P, Q, Pi.single_apply, smul_ite, real_smul, re_add_im]
  rw [← he]
  exact (shift_sum P hp _).add (shift_sum Q hq _)

private theorem translates.complex (h : translates hw s Z t A)
    (ht : ∀ (c : ℂ) (a : C), t (c • a) = c • t a)
    (u : C) (e q : Chart n X) (z : V) (hz : z ∈ e.val.target)
    (hq : A u (e.val.symm z) ∈ q.val.source) :
    let F := fun p : C × V ↦ q.val (A p.1 (e.val.symm p.2))
    DifferentiableAt ℂ F (u,z) := by
  intro F
  obtain ⟨hd,D,_,_,hD⟩ := h.2.2 u e q z hz hq
  have hm (c : ℂ) (y : C × V) : fderiv ℝ F (u,z) (c • y) = c • fderiv ℝ F (u,z) y := by
    obtain ⟨a,v⟩ := y
    change fderiv ℝ F (u,z) (c • a,c • v) = _
    rw [hD, hD, ht, ← map_smul, smul_add, Finset.smul_sum]
    simp only [Pi.smul_apply, smul_assoc]
  let L : (C × V) →L[ℂ] V := {
    toFun := fderiv ℝ F (u,z)
    map_add' := map_add _
    map_smul' := hm
    cont := (fderiv ℝ F (u,z)).continuous }
  exact (differentiableAt_iff_restrictScalars ℝ hd).mpr ⟨L, rfl⟩

private theorem translates.holomorphic (h : translates hw s Z t A)
    (ht : ∀ (c : ℂ) (a : C), t (c • a) = c • t a)
    (u : C) (e q : Chart n X) (z : V) (hz : z ∈ e.val.target)
    (hq : A u (e.val.symm z) ∈ q.val.source) :
    let F := fun p : C × V ↦ q.val (A p.1 (e.val.symm p.2))
    ContDiffAt ℂ ω F (u,z) ∧ ∃ D : V →L[ℂ] V,
      (∀ v b, w.val q (F (u,z)) ![D v,D b] = w.val e z ![v,b]) ∧
      ∀ a v, fderiv ℂ F (u,z) (a,v) =
        D (v + ∑ i, t a i • hw.chartGradient (s i) e z) := by
  intro F
  obtain ⟨_,D,hi,_,hD⟩ := h.2.2 u e q z hz hq
  refine ⟨?_,D,hi,fun a v ↦ ?_⟩
  · let U := {p : C × V | p.2 ∈ e.val.target ∧ A p.1 (e.val.symm p.2) ∈ q.val.source}
    have hd : DifferentiableOn ℂ F U :=
      fun p hp ↦ (h.complex ht p.1 e q p.2 hp.1 hp.2).differentiableWithinAt
    have hc : ContinuousAt (fun p : C × V ↦ A p.1 (e.val.symm p.2)) (u,z) :=
      h.1.continuousAt.comp (continuousAt_fst.prodMk
        ((e.val.continuousAt_symm hz).comp continuousAt_snd))
    exact (hd.analyticAt_of_finiteDimensional
      ((continuousAt_snd.eventually (e.val.open_target.eventually_mem hz)).and
        (hc.eventually (q.val.open_source.eventually_mem hq)))).contDiffAt
  · have hd : DifferentiableAt ℂ F (u,z) := h.complex ht u e q z hz hq
    have he : fderiv ℝ F (u,z) (a,v) = _ := hD a v
    rw [hd.fderiv_restrictScalars ℝ] at he
    exact he

local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)

/-- Ordered translations along a parallel frame and its rotations.
The joint differential is the spatial isometry applied to the sum of
the input vector and the frame expansion of the parameter variation.
For the inverse the expansion is subtracted. The zero parameter gives
the identity on the whole manifold. -/
theorem exists_ordered_translations [T3Space X] (hw : IsPositiveForm w)
    (hc : IsCompleteMetric w) (s r : Fin d → FunR) (Z : X → C)
    (hZ : ∀ x i, Z x i = (s i x : ℂ) + I * (r i x : ℂ))
    (hI : ∀ i (e : Chart n X) z, z ∈ e.val.target →
      hw.chartGradient (r i) e z = I • hw.chartGradient (s i) e z)
    (hs : ∀ i (e : Chart n X) y, S y ∈ e.val.target → ∀ v,
      chartRealCovDeriv w e (hw.chartRealGradient (s i) e) y v = 0)
    (hr : ∀ i (e : Chart n X) y, S y ∈ e.val.target → ∀ v,
      chartRealCovDeriv w e (hw.chartRealGradient (r i) e) y v = 0)
    (hss : ∀ i j x, hw.gradientPair (s i) (s j) x = if i = j then 1 else 0)
    (hrr : ∀ i j x, hw.gradientPair (r i) (r j) x = if i = j then 1 else 0)
    (hsr : ∀ i j x, hw.gradientPair (s i) (r j) x = 0) :
    ∃ A B : C → X → X, Continuous (Function.uncurry A) ∧ Continuous (Function.uncurry B) ∧
      (∀ u x, A u (B u x) = x) ∧ (∀ u x, B u (A u x) = x) ∧
      (∀ u x, Z (A u x) = Z x + u) ∧ (∀ u x, Z (B u x) = Z x - u) ∧
      (∀ u (e q : Chart n X) z, z ∈ e.val.target → A u (e.val.symm z) ∈ q.val.source →
        let F := fun p : C × V ↦ q.val (A p.1 (e.val.symm p.2))
        ContDiffAt ℂ ω F (u,z) ∧ ∃ D : V →L[ℂ] V,
          (∀ v b, w.val q (F (u,z)) ![D v,D b] = w.val e z ![v,b]) ∧
          ∀ a v, fderiv ℂ F (u,z) (a,v) =
            D (v + ∑ i, a i • hw.chartGradient (s i) e z)) ∧
      (∀ u (e q : Chart n X) z, z ∈ e.val.target → B u (e.val.symm z) ∈ q.val.source →
        let F := fun p : C × V ↦ q.val (B p.1 (e.val.symm p.2))
        ContDiffAt ℂ ω F (u,z) ∧ ∃ D : V →L[ℂ] V,
          (∀ v b, w.val q (F (u,z)) ![D v,D b] = w.val e z ![v,b]) ∧
          ∀ a v, fderiv ℂ F (u,z) (a,v) =
            D (v - ∑ i, a i • hw.chartGradient (s i) e z)) ∧
      ∀ x, A 0 x = x := by
  have h₁ (i : Fin d) : has_flow hw (s i) :=
    hw.exists_translation_flow hc _ (hs i) fun x ↦ by rw [← hw.gradientPair_self, hss, ite_eq_left rfl]
  have h₂ (i : Fin d) : has_flow hw (r i) :=
    hw.exists_translation_flow hc _ (hr i) fun x ↦ by rw [← hw.gradientPair_self, hrr, ite_eq_left rfl]
  obtain ⟨A,B,h,k,ha,hb,h0⟩ := full_shift hw s r Z hZ hI h₁ h₂ hss hrr hsr
  refine ⟨A,B,ha.1,hb.1,h,k,ha.2.1,fun u x ↦ ?_,ha.holomorphic (fun _ _ ↦ rfl),?_,h0⟩
  · exact (hb.2.1 u x).trans (sub_eq_add_neg _ _).symm
  · intro u e q z hz hq
    have hneg (c : ℂ) (a : C) : (-id : C → C) (c • a) = c • (-id : C → C) a := (smul_neg c a).symm
    simpa only [Pi.neg_apply, id_eq, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg] using
      hb.holomorphic hneg u e q z hz hq

end LeanGeometry.Kahler.IsPositiveForm
