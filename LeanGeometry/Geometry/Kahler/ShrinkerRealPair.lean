module

public import LeanGeometry.Geometry.Kahler.ShrinkerRealCurvature
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Linarith

/-! # Contraction of the real curvature in arbitrary Kähler charts

Differentiating metric compatibility yields the last slot antisymmetry.
This gives pair symmetry in every chart and identifies the real Ricci
contraction without a restriction to a preferred chart.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter
open scoped Topology ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "EndR" => (E →L[ℝ] E)
local notation "Cov" => (E →L[ℝ] ℝ)
local notation "Bilin" => (E →L[ℝ] Cov)

private theorem metric_snd_deriv (hw : IsPositiveForm w) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) (u v p q : E) :
    let _ : NormedAddCommGroup Bilin := ContinuousLinearMap.toNormedAddCommGroup
    let _ : NormedSpace ℝ Bilin := ContinuousLinearMap.toNormedSpace
    let _ : NormedAddCommGroup (E →L[ℝ] Bilin) := ContinuousLinearMap.toNormedAddCommGroup
    let _ : NormedSpace ℝ (E →L[ℝ] Bilin) := ContinuousLinearMap.toNormedSpace
    let G := chartRealMetric w e
    let A := chartRealConnection w e y
    let D := fderiv ℝ (chartRealConnection w e) y
    fderiv ℝ (fderiv ℝ G) y u v p q =
      G y q (D u v p + A u (A v p)) + G y p (D u v q + A u (A v q)) +
      G y (A u q) (A v p) + G y (A u p) (A v q) := by
  intro _ _ _ _ G A D
  let L (v p : E) := (ContinuousLinearMap.apply ℝ E p).comp
    (ContinuousLinearMap.apply ℝ EndR v)
  let P (p : E) := ContinuousLinearMap.apply ℝ Cov p
  let T := ((ContinuousLinearMap.apply ℝ ℝ q).comp (P p)).comp
    (ContinuousLinearMap.apply ℝ Bilin v)
  have he : T ∘ fderiv ℝ G =ᶠ[𝓝 y]
      fun z ↦ G z q (chartRealConnection w e z v p) +
        G z p (chartRealConnection w e z v q) := by
    filter_upwards [(S).continuous.continuousAt.eventually (e.val.open_target.eventually_mem hy)]
      with z hz
    exact (hw.chartRealConnection_metric e hz v p q).trans
      (congrArg (· + _) (chartRealMetric_symm w e hz _ _))
  have hA := ((hw.chartRealConnection_smooth e hy).differentiableAt (by simp)).hasFDerivAt
  have hG := chartRealMetric_smooth w e hy
  have h := (hG.differentiableAt (by simp)).hasFDerivAt
  have hd := ((hG.fderiv_right (m := 1) (by simp)).differentiableAt_one).hasFDerivAt
  have h₁ := ((P q).hasFDerivAt.comp y h).clm_apply ((L v p).hasFDerivAt.comp y hA)
  have h₂ := ((P p).hasFDerivAt.comp y h).clm_apply ((L v q).hasFDerivAt.comp y hA)
  have ht := (T.hasFDerivAt.comp y hd).unique ((h₁.add h₂).congr_of_eventuallyEq he)
  have hu : fderiv ℝ (fderiv ℝ G) y u v p q =
      G y q (D u v p) + fderiv ℝ G y u q (A v p) +
      (G y p (D u v q) + fderiv ℝ G y u p (A v q)) := DFunLike.congr_fun ht u
  rw [hu, hw.chartRealConnection_metric e hy, hw.chartRealConnection_metric e hy,
    map_add, map_add]
  abel

/-- Skew-adjointness of the curvature endomorphism in a Kähler chart. -/
theorem IsPositiveForm.chartRealCurvature_skew (hw : IsPositiveForm w) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) (u v p q : E) :
    chartRealMetric w e y (chartRealCurvature w e y u v p) q =
      -chartRealMetric w e y (chartRealCurvature w e y u v q) p := by
  have h := (chartRealMetric_smooth w e hy).isSymmSndFDerivAt (by simp)
  have hs := DFunLike.congr_fun (DFunLike.congr_fun (h.eq u v) p) q
  rw [metric_snd_deriv hw e hy, metric_snd_deriv hw e hy] at hs
  let A := chartRealConnection w e y
  rw [chartRealMetric_symm w e hy (A v q) (A u p),
    chartRealMetric_symm w e hy (A v p) (A u q)] at hs
  rw [chartRealMetric_symm w e hy _ q, chartRealMetric_symm w e hy _ p,
    chartRealCurvature_apply, chartRealCurvature_apply, map_sub, map_sub]
  linarith only [hs]

private theorem pair_symmetry {α : Type*} (B : α → α → α → α → ℝ)
    (hf : ∀ a b c d, B a b c d = -B b a c d)
    (hg : ∀ a b c d, B a b c d = -B a b d c)
    (hc : ∀ a b c d, B a b c d = B c b a d - B c a b d)
    (a b c d : α) : B a b c d = B c d a b := by
  have h₁ := hc a b c d
  have h₂ := hc a b d c
  have h₃ := hc c d a b
  have h₄ := hc c d b a
  rw [hf c b, hf c a] at h₁
  rw [hg a b d, hf d b, hf d a] at h₂
  rw [hg a d c, hg a c d] at h₃
  rw [hg c d b, hg b d c, hg b c d] at h₄
  linarith only [h₁, h₂, h₃, h₄]

/-- Exchange of the two curvature pairs at an arbitrary chart point. -/
theorem IsPositiveForm.chartRealCurvature_pair (hw : IsPositiveForm w) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) (u v p q : E) :
    chartRealMetric w e y (chartRealCurvature w e y u v p) q =
      chartRealMetric w e y (chartRealCurvature w e y p q u) v := by
  refine pair_symmetry (fun a b c d ↦ chartRealMetric w e y (chartRealCurvature w e y a b c) d)
    ?_ (hw.chartRealCurvature_skew e hy) ?_ u v p q
  · intro a b c d
    rw [chartRealCurvature_apply, chartRealCurvature_apply, ← neg_sub,
      map_neg, _root_.neg_apply]
  · intro a b c d
    rw [hw.chartRealCurvature_bianchi e hy, map_sub, _root_.sub_apply]

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

/-- The real Ricci contraction in every chart equals the real pairing
of the Ricci form defined by the local logarithmic volume density. -/
theorem IsPositiveForm.chartRealCurvature_ricci (hw : IsPositiveForm w) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) (u v : E) :
    let R := chartRealCurvature w e y
    LinearMap.trace ℝ E ((R.flip u).flip v).toLinearMap = chartRealMetric hw.ricci e y u v := by
  intro R
  have he : (R u v).toLinearMap = ((R.flip v).flip u).toLinearMap -
      ((R.flip u).flip v).toLinearMap :=
    LinearMap.ext fun p ↦ hw.chartRealCurvature_bianchi e hy u v p
  have ht : LinearMap.trace ℝ E (R u v).toLinearMap = 0 :=
    hw.chartRealCurvature_trace_zero e hy u v
  rw [he, map_sub] at ht
  have hs := hw.chartRealCurvature_contraction e hy (hw.chartRealCurvature_pair e hy) u v
  dsimp only at hs
  linarith only [ht, hs]

end LeanGeometry.Kahler
