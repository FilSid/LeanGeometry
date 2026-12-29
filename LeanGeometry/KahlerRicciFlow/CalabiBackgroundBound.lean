module

public import LeanGeometry.Geometry.Kahler.ContractedBianchi
public import LeanGeometry.KahlerRicciFlow.CurvatureContractionBound
public import LeanGeometry.KahlerRicciFlow.ChartInverseBound
public import LeanGeometry.KahlerRicciFlow.CalabiBackground
import all LeanGeometry.KahlerRicciFlow.CalabiDerivative

/-!
# Uniform control of the background term in the Calabi estimate

For a fixed compact subchart and a fixed comparison factor, one constant
works for every Kähler metric comparable at the point in question. We
separate the derivative in the fixed connection from the three corrections
linear in the connection difference. See Phong–Sesum–Sturm v2, (2.50)–(2.52).
-/

public section
namespace KAWA
open Matrix Complex Filter Set
open scoped Topology ContDiff Manifold ComplexOrder Matrix.Norms.Elementwise
noncomputable section
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 900000
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {g b : ↥(closedForms n X)} {z : Fin n → ℂ}
local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

private theorem background_differentiable (hb : IsKahler b)
    (e : Chart n X) (hz : z ∈ e.val.target) (a k l : Fin n) :
    DifferentiableAt ℝ (fun y ↦ chernCovDerivative (chernSymbol b e y)
      (chernCurvature b e) y a k l) z := by
  have hΓ := chernSymbol_differentiableAt hb e hz a
  have hR := chernCurvature_differentiableAt hb e hz k l
  have hW := differentiableAt_wirtinger
    ((chernCurvature_smooth hb e hz k l).of_le (by simp))
    (Pi.single a 1)
  exact ((hW.add (differentiableAt_matrix_mul hΓ hR)).sub
    (differentiableAt_matrix_mul hR hΓ)).sub (DifferentiableAt.fun_sum fun i _ ↦
      (differentiableAt_matrix_entry hΓ i k).smul (chernCurvature_differentiableAt hb e hz i l))

private theorem symbol_bound (b : ↥(closedForms n X)) (hg : IsKahler g) (e : Chart n X)
    (hz : z ∈ e.val.target) {M : ℝ} (hM : 0 < M)
    (hG : ‖metricMatrix g e z‖ ≤ M) (hQ : ‖(metricMatrix g e z)⁻¹‖ ≤ M) :
    ‖fun k ↦ chernSymbol g e z k - chernSymbol b e z k‖ ≤
      ((n : ℝ) * M * Real.sqrt (M ^ 3)) * Real.sqrt (1 + calabiEnergy b g e z) := by
  let G := metricMatrix g e z
  let S := calabiEnergy b g e z
  have hS : 0 ≤ S := calabiEnergy_nonneg hg e hz
  have hu : IsUnit G.det := isUnit_iff_ne_zero.mpr (metricMatrix_posDef hg e hz).det_pos.ne'
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k ↦ ?_
  have he : chernSymbol g e z k - chernSymbol b e z k =
      G⁻¹ * relativeMetricDerivative b g e z k := by
    unfold relativeMetricDerivative
    rw [Matrix.mul_sub, Matrix.nonsing_inv_mul_cancel_left G _ hu]
    rfl
  rw [he]
  refine (mul_bound _ _).trans ?_
  have hr : ‖relativeMetricDerivative b g e z k‖ ≤
      Real.sqrt (M ^ 3) * Real.sqrt (1 + S) := by
    rw [← Real.sqrt_mul (by positivity), mul_comm]
    exact (relative_bound (b := b) hg e hz k).trans (Real.sqrt_le_sqrt
      (mul_le_mul (le_add_of_nonneg_left zero_le_one) (pow_le_pow_left₀ (norm_nonneg _) hG 3)
        (by positivity) (by positivity)))
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul hQ hr (norm_nonneg _) hM.le) (Nat.cast_nonneg _)

/-- The squared norm of the background contribution is bounded by A(1+S).
The constant is chosen before the comparison metric and point. -/
theorem exists_background_contraction_bound (hb : IsKahler b) (e : Chart n X)
    {K : Set V} (hK : IsCompact K) (hs : K ⊆ e.val.target) {N : ℝ} (hN : 0 < N) :
    ∃ A : ℝ, 0 < A ∧ ∀ g : ↥(closedForms n X), IsKahler g → ∀ z ∈ K,
      (∀ v : V, N⁻¹ * b.val e z ![v,I • v] ≤ g.val e z ![v,I • v] ∧
          g.val e z ![v,I • v] ≤ N * b.val e z ![v,I • v]) →
      connectionSquare (metricMatrix g e z) (backgroundContraction b g e z) ≤
        A * (1 + calabiEnergy b g e z) := by
  let R := chernCurvature b e
  let F := fun y ↦ chernCovDerivative (chernSymbol b e y) R y
  have hr : ContinuousOn R K := by
    intro y hy
    exact (continuousAt_pi.mpr fun k ↦ continuousAt_pi.mpr fun l ↦
      (chernCurvature_differentiableAt hb e (hs hy) k l).continuousAt).continuousWithinAt
  have hf : ContinuousOn F K := by
    intro y hy
    exact (continuousAt_pi.mpr fun a ↦ continuousAt_pi.mpr fun k ↦ continuousAt_pi.mpr fun l ↦
      (background_differentiable hb e (hs hy) a k l).continuousAt).continuousWithinAt
  obtain ⟨U,hU⟩ := hK.exists_bound_of_continuousOn hr
  obtain ⟨V₀,hV⟩ := hK.exists_bound_of_continuousOn hf
  obtain ⟨M,hM,hbound⟩ := exists_metric_inverse_bound hb e hK hs hN
  let L := (n : ℝ) * M * Real.sqrt (M ^ 3)
  let C := max (max M L) (max U V₀)
  have hm : M ≤ C := (le_max_left M L).trans (le_max_left _ _)
  have hl : L ≤ C := (le_max_right M L).trans (le_max_left _ _)
  have hu : U ≤ C := (le_max_left U V₀).trans (le_max_right _ _)
  have hv : V₀ ≤ C := (le_max_right U V₀).trans (le_max_right _ _)
  obtain ⟨A,hA,h⟩ := exists_curvature_contraction_bound n (hM.trans_le hm)
  refine ⟨A,hA,?_⟩
  intro g hg z hz hc
  let G := metricMatrix g e z
  let D := fun i ↦ chernSymbol g e z i - chernSymbol b e z i
  let S := calabiEnergy b g e z
  let s := Real.sqrt (1 + S)
  have hS : 0 ≤ S := calabiEnergy_nonneg hg e (hs hz)
  have hs' : 1 ≤ s := Real.one_le_sqrt.mpr (le_add_of_nonneg_right hS)
  obtain ⟨hG,hQ⟩ := hbound g hg z hz hc
  have hD : ‖D‖ ≤ C * s := (symbol_bound b hg e (hs hz) hM hG hQ).trans
    (mul_le_mul_of_nonneg_right hl (Real.sqrt_nonneg _))
  have ha := h G G⁻¹ (F z) (R z) D s (hG.trans hm) (hQ.trans hm)
    ((hV z hz).trans hv) ((hU z hz).trans hu) hs' hD
  have he : backgroundContraction b g e z = fun k ↦ ∑ a, ∑ l, G⁻¹ a l •
      (F z a k l + D a * R z k l - R z k l * D a - ∑ i, D a i k • R z i l) := by
    funext k
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    exact congrArg (G⁻¹ a l • ·) (chernCovDerivative_change
      (chernSymbol g e z) (chernSymbol b e z) R z a k l)
  have heq : s ^ 2 = 1 + calabiEnergy b g e z := Real.sq_sqrt (by unfold S at hS; positivity)
  rw [he, ← heq]
  exact ha

end
end KAWA
