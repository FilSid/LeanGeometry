module

public import LeanGeometry.Bridges.Kahler.HorizontalTranslationOrdered

/-! # The retraction along complete coordinate translations

The inverse translations remove the Euclidean coordinates. Their spatial
differentials are isometries, so the differential of the retraction has
exactly the frame directions as kernel. The translations are ordered.
No commutation lemma or prior metric splitting is needed.
-/

public section

namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Matrix Filter Set Complex
open scoped Manifold ContDiff Topology

variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "C" => (Fin d → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- Retraction onto the zero fiber and holomorphic sections through
every point, with a common kernel formula for the retraction. -/
theorem exists_horizontal_retraction [T3Space X] (hw : IsPositiveForm w)
    (hc : IsCompleteMetric w) (s r : Fin d → FunR) (Z : X → C)
    (hZ : ∀ x i, Z x i = (s i x : ℂ) + I * (r i x : ℂ))
    (hhol : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (hI : ∀ i (e : Chart n X) z, z ∈ e.val.target →
      hw.chartGradient (r i) e z = I • hw.chartGradient (s i) e z)
    (hs : ∀ i (e : Chart n X) y, S y ∈ e.val.target → ∀ v,
      chartRealCovDeriv w e (hw.chartRealGradient (s i) e) y v = 0)
    (hr : ∀ i (e : Chart n X) y, S y ∈ e.val.target → ∀ v,
      chartRealCovDeriv w e (hw.chartRealGradient (r i) e) y v = 0)
    (hss : ∀ i j x, hw.gradientPair (s i) (s j) x = if i = j then 1 else 0)
    (hrr : ∀ i j x, hw.gradientPair (r i) (r j) x = if i = j then 1 else 0)
    (hsr : ∀ i j x, hw.gradientPair (s i) (r j) x = 0) :
    ∃ R : X → X, Continuous R ∧ (∀ x, Z (R x) = 0) ∧ (∀ x, R (R x) = R x) ∧
      (∀ (e q : Chart n X) z, z ∈ e.val.target → R (e.val.symm z) ∈ q.val.source →
        ContDiffAt ℂ ω (q.val ∘ R ∘ e.val.symm) z ∧
        ∀ v, fderiv ℂ (q.val ∘ R ∘ e.val.symm) z v = 0 ↔
          v = ∑ i, fderiv ℂ (Z ∘ e.val.symm) z v i • hw.chartGradient (s i) e z) ∧
      ∀ x, ∃ L : C → X, Continuous L ∧ (∀ z, Z (L z) = z) ∧
        (∀ y, R y = R x ↔ L (Z y) = y) ∧
        ∀ (e : Chart n X) z, L z ∈ e.val.source → ContDiffAt ℂ ω (e.val ∘ L) z := by
  obtain ⟨A, B, hA, hB, hAB, hBA, hZA, hZB, ha, hb, h0⟩ :=
    hw.exists_ordered_translations hc s r Z hZ hI hs hr hss hrr hsr
  let R (x : X) := B (Z x) x
  have hZc : Continuous Z := by
    refine continuous_pi fun i ↦ ?_
    simp_rw [hZ]
    exact (Complex.continuous_ofReal.comp (s i).contMDiff.continuous).add
      (continuous_const.mul (Complex.continuous_ofReal.comp (r i).contMDiff.continuous))
  have hzero (x) : Z (R x) = 0 := (hZB _ _).trans (sub_self _)
  refine ⟨R, hB.comp (hZc.prodMk continuous_id), hzero, ?_, ?_, ?_⟩
  · intro x
    change B (Z (R x)) (R x) = R x
    rw [hzero, ← h0 (B 0 (R x)), hAB]
  · intro e q z hz hq
    let F := fun a : C × V ↦ q.val (B a.1 (e.val.symm a.2))
    let G := Z ∘ e.val.symm
    obtain ⟨hF, D, hD, hd⟩ := hb (G z) e q z hz hq
    have hG := hhol e z hz
    refine ⟨hF.comp z (f := fun y ↦ (G y,y)) (hG.prodMk contDiffAt_id), ?_⟩
    intro v
    have h := (hF.differentiableAt (by simp)).hasFDerivAt.comp z (f := fun y ↦ (G y,y))
      ((hG.differentiableAt (by simp)).hasFDerivAt.prodMk (hasFDerivAt_id z))
    have he : fderiv ℂ (q.val ∘ R ∘ e.val.symm) z v =
        D (v - ∑ i, fderiv ℂ G z v i • hw.chartGradient (s i) e z) :=
      (DFunLike.congr_fun h.fderiv v).trans (hd _ _)
    have hker (t : V) : D t = 0 ↔ t = 0 := by
      refine ⟨fun ht ↦ ?_, fun ht ↦ by rw [ht, map_zero]⟩
      by_contra hn
      apply (hw e z hz t hn).ne'
      rw [← hD, ht, map_smul, ht, smul_zero]
      change w.val q (q.val (R (e.val.symm z))) ![0,0] = 0
      rw [metricMatrix_eval w q (q.val.map_source hq),
        mulVec_zero, dotProduct_zero, zero_im, mul_zero]
    rw [he, hker, sub_eq_zero]
  intro x
  let L := fun z ↦ A z (R x)
  have hL (z) : Z (L z) = z := by rw [show L z = _ from rfl, hZA, hzero, zero_add]
  refine ⟨L, hA.comp (continuous_id.prodMk continuous_const), hL, ?_, ?_⟩
  · intro y
    constructor
    · intro h
      change A (Z y) (R x) = y
      rw [← h]
      exact hAB _ _
    intro h
    calc
      R y = B (Z y) y := rfl
      _ = B (Z y) (L (Z y)) := congrArg (B (Z y)) h.symm
      _ = R x := hBA _ _
  intro e z hz
  let q := achart V (R x)
  have hq : R x ∈ q.val.source := mem_chart_source _ _
  have he := q.val.left_inv hq
  obtain ⟨h, _⟩ := ha z q e _ (q.val.map_source hq) (by rw [he]; exact hz)
  have hh := h.comp z (f := fun t ↦ (t,q.val (R x))) (contDiffAt_id.prodMk contDiffAt_const)
  simpa only [Function.comp_def, he] using hh

end LeanGeometry.Kahler.IsPositiveForm
