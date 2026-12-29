module

public import LeanGeometry.Geometry.Kahler.ShrinkerRealCurvature
public import LeanGeometry.Geometry.Kahler.HorizontalBackwardCompact

/-! # Curvature in contracting directions

A sequence of isometries covering a convergent sequence of points carries
the curvature to the moving curvature with transformed first two arguments.
If one argument contracts and the other has a limit after passage to an
isometric subsequence, the corresponding curvature operator vanishes.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Filter
open scoped Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

private theorem tendsto_apply {B C : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    {A : ℕ → B →L[ℝ] C} {b : ℕ → B} {L : B →L[ℝ] C} {x : B}
    (h : Tendsto A atTop (𝓝 L)) (g : Tendsto b atTop (𝓝 x)) :
    Tendsto (fun j ↦ A j (b j)) atTop (𝓝 (L x)) :=
  ((continuous_fst.clm_apply continuous_snd).tendsto (L,x)).comp (h.prodMk_nhds g)

private theorem tendsto_curvature (hw : IsPositiveForm w) (q : Chart n X)
    {y : E} (hy : S y ∈ q.val.target)
    {x u v p : ℕ → E} {b c : E}
    (hx : Tendsto x atTop (𝓝 y)) (hu : Tendsto u atTop (𝓝 0))
    (hv : Tendsto v atTop (𝓝 b)) (hp : Tendsto p atTop (𝓝 c)) :
    Tendsto (fun j ↦ chartRealCurvature w q (x j) (u j) (v j) (p j)) atTop (𝓝 0) := by
  have ha := hw.chartRealConnection_smooth q hy
  have h := ha.continuousAt.tendsto.comp hx
  have hd := (ha.continuousAt_fderiv (by simp)).tendsto.comp hx
  have ht := ((tendsto_apply (tendsto_apply (tendsto_apply hd hu) hv) hp).add
      (tendsto_apply (tendsto_apply h hu) (tendsto_apply (tendsto_apply h hv) hp))).sub
    ((tendsto_apply (tendsto_apply (tendsto_apply hd hv) hu) hp).add
      (tendsto_apply (tendsto_apply h hv) (tendsto_apply (tendsto_apply h hu) hp)))
  simp only [map_zero, _root_.zero_apply, zero_add, sub_zero] at ht
  exact ht

/-- A projection whose image contracts under curvature-intertwining
differentials has flat image bundle. -/
theorem IsPositiveForm.chartRealCurvature_eq_zero_of_contraction (hw : IsPositiveForm w)
    (e q : Chart n X) {z y : V} (hz : z ∈ e.val.target) (hy : y ∈ q.val.target)
    {x : ℕ → V} (hx : Tendsto x atTop (𝓝 y)) (P : M) (hi : P ^ 2 = P)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (J : ℕ → V →L[ℝ] V) (D : ℕ → V →L[ℂ] V)
    (hJ : ∀ j v, w.val q (x j) ![J j v, Complex.I • J j v] =
      w.val e z ![v, Complex.I • v])
    (hD : ∀ j v, D j v = J j (r j • (P *ᵥ v) + (v - P *ᵥ v)))
    (hc : ∀ j u v p, T (J j (S (chartRealCurvature w e (T z) (T u) (T v) (T p)))) =
      chartRealCurvature w q (T (x j)) (T (D j u)) (T (D j v)) (T (J j p)))
    (u v p : E) :
    chartRealCurvature w e (T z) u v (T (P *ᵥ S p)) = 0 := by
  obtain ⟨φ,K,hφ,hK,hk⟩ := hw.exists_tendsto_isometry e q hz hy hx J hJ
  have hD' (b : V) : Tendsto (fun j ↦ D (φ j) b) atTop (𝓝 (K (b - P *ᵥ b))) := by
    have h := ((hr.comp hφ.tendsto_atTop).smul (hk (P *ᵥ b))).add (hk (b - P *ᵥ b))
    rw [zero_smul, zero_add] at h
    refine h.congr' (Eventually.of_forall fun j ↦ ?_)
    change _ = D (φ j) b
    rw [hD, map_add, map_smul]
    rfl
  have hp : Tendsto (fun j ↦ D (φ j) (P *ᵥ S p)) atTop (𝓝 0) := by
    simpa only [mulVec_mulVec, ← sq, hi, sub_self, map_zero] using hD' (P *ᵥ S p)
  have hq : S (T y) ∈ q.val.target := by rwa [ContinuousLinearEquiv.symm_apply_apply]
  have he : S (T z) ∈ e.val.target := by rwa [ContinuousLinearEquiv.symm_apply_apply]
  have h₀ : Tendsto (fun j ↦ T (D (φ j) (P *ᵥ S p))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, map_zero] using ((T).continuous.tendsto _).comp hp
  have hR (b c : E) : chartRealCurvature w e (T z) (T (P *ᵥ S p)) b c = 0 := by
    have hlim := tendsto_curvature hw q hq
      (((T).continuous.tendsto _).comp (hx.comp hφ.tendsto_atTop)) h₀
      (((T).continuous.tendsto _).comp (hD' (S b))) (((T).continuous.tendsto _).comp (hk (S c)))
    let a := S (chartRealCurvature w e (T z) (T (P *ᵥ S p)) b c)
    have hlim' : Tendsto (fun j ↦ T (J (φ j) a)) atTop (𝓝 0) := by
      refine hlim.congr' (Eventually.of_forall fun j ↦ ?_)
      simpa only [a, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply] using (hc (φ j) (P *ᵥ S p) (S b) (S c)).symm
    have hz' := tendsto_nhds_unique (((T).continuous.tendsto _).comp (hk a)) hlim'
    have hka : K a = 0 := (T).injective (hz'.trans (map_zero _).symm)
    exact (S).injective ((hK (hka.trans (map_zero _).symm)).trans (map_zero _).symm)
  rw [hw.chartRealCurvature_bianchi e he, hR, hR, sub_zero]

end LeanGeometry.Kahler
