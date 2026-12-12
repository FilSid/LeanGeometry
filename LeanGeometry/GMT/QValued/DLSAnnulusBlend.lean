module

public import LeanGeometry.GMT.QValued.DLSBlendIntegral
public import LeanGeometry.GMT.QValued.DLSAnnulus
import LeanGeometry.GMT.QValued.DLSJoin
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# The extrinsic competitor on an annulus and its energy
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric
open scoped ENNReal ContDiff Topology

variable {m : ℕ}
local notation "X" => Source m
local notation "S" => (sphere (0 : X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
open TopologicalSpace
attribute [local instance] matchingMetric
variable {n N Q : ℕ} {a R : ℝ}
local notation "Y" => Source N
local notation "Z" => Sym (Source n) Q
open scoped NNReal

variable [NeZero m] {x : Source m} {f g : sphere (0:Source m) 1 → Sym (Source n) Q}
    {ξ : Sym (Source n) Q → Source N} {ρ : Source N → Sym (Source n) Q} {K : ℝ≥0}

/-- Interpolate in a Euclidean realization and then retract. -/
@[expose] def dlsAnnulusBlend (a R : ℝ) (x : X) (ξ : Z → Y) (ρ : Y → Z)
    (f g : S → Z) (T : Z) : X → Z :=
  ρ ∘ dlsBlend (ξ T) (dlsInnerWeight m a R ∘ (dist · x)) (dlsOuterWeight a R ∘ (dist · x))
    (ξ ∘ (f ∘ dlsDirection x)) (ξ ∘ (g ∘ dlsDirection x))

omit [NeZero m] in
private theorem weights_smooth (x : X) (_ha : 0 < a) (hR : a < R) :
    ContDiffOn ℝ ∞ (dlsInnerWeight m a R ∘ (dist · x)) {y | 0 < dist y x} ∧
    ContDiffOn ℝ ∞ (dlsOuterWeight a R ∘ (dist · x)) {y | 0 < dist y x} := by
  have hd := dls_dist_contDiff x
  have hw := (sub_pos.mpr hR).ne'
  constructor
  · exact ((contDiffOn_const.sub hd).div contDiffOn_const (fun _ _ => hw)).mul
      ((contDiffOn_const.div hd (fun _ hy => (show 0 < dist _ x from hy).ne')).pow _)
  · exact (hd.sub contDiffOn_const).div contDiffOn_const (fun _ _ => hw)

omit [NeZero m] in
private theorem annulus_smooth_set {Ω : Opens (Source m)}
    (he : (Ω : Set X) = ball x R \ closedBall x a) (ha : 0 < a) :
    closure (Ω : Set X) ⊆ {y | 0 < dist y x} := by
  have ht : closure (Ω : Set X) ⊆ (ball x a)ᶜ :=
    closure_minimal (fun y hy => by
      rw [he] at hy
      exact fun h => hy.2 (ball_subset_closedBall h)) isOpen_ball.isClosed_compl
  exact fun y hy => ha.trans_le (not_lt.mp (fun hz => ht hy (mem_ball.mpr hz)))

private theorem sum_bound (hm : 2 ≤ m) (ha : 0 < a) (hξ : LipschitzWith 1 ξ)
    (T : Z) (b c : Fin m → S → ℝ) (G H : Fin m → X → Y) (y : X)
    (ht : dist y x ∈ Ioo a R)
    (hG : ∀ j, ‖G j y‖ ≤ (dist y x)⁻¹ * b j (dlsDirection x y))
    (hH : ∀ j, ‖H j y‖ ≤ (dist y x)⁻¹ * c j (dlsDirection x y)) :
    (dist y x)^(m-1) * (∑ j, (K * ‖dlsBlendGradient (ξ T)
        (dlsInnerWeight m a R ∘ (dist · x)) (dlsOuterWeight a R ∘ (dist · x))
        (ξ ∘ (f ∘ dlsDirection x)) (ξ ∘ (g ∘ dlsDirection x)) G H j y‖)^2) ≤
      dlsShellWeight a R (dist y x) *
        (16 * (m:ℝ)^3 * (K:ℝ)^2 * dlsBlendCost a R f g b c T (dlsDirection x y)) := by
  let θ := dlsDirection x y
  let W := dlsShellWeight a R (dist y x)
  let U := dlsBlendCost a R f g b c T θ
  have hr := (ha.trans ht.1).trans ht.2
  have hpos : 0 ≤ W := by unfold W dlsShellWeight; positivity
  have hshort (A B : Z) : ‖ξ A - ξ B‖ ≤ matchingDist A B := by
    rw [← dist_eq_norm]
    simpa using! hξ.dist_le_mul A B
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (g := fun _ => (K:ℝ)^2 * (16 * (m:ℝ)^2 * W * U))
    (fun j _ => ?_)).trans_eq ?_
  · rw [mul_pow,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    refine (dls_blend_gradient_estimate hm ha x y ht (ξ T) j
      (u := ξ ∘ (f ∘ dlsDirection x)) (v := ξ ∘ (g ∘ dlsDirection x))
      (G := G) (H := H) (hG j) (hH j) (hshort (f θ) (g θ)) (hshort (g θ) T)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by change 0 ≤ 16 * (m:ℝ)^2 * W; positivity)
    unfold U dlsBlendCost
    gcongr
    · exact Finset.single_le_sum (f := fun k => b k θ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    · exact Finset.single_le_sum (f := fun k => c k θ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  · simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,W,U,θ]
    ring

/-- Quantitative estimate before the Poincaré center is selected. -/
theorem dls_annulus_blend_energy (hm : 2 ≤ m) (ha : 0 < a) (hR : a < R)
    (hξ : LipschitzWith 1 ξ) (hρ : LipschitzWith K ρ)
    (hf : MemSphereSobolev 2 f) (hg : MemSphereSobolev 2 g)
    {b c : Fin m → S → ℝ} (hb : IsSphereSobolevBound 2 f b) (hc : IsSphereSobolevBound 2 g c)
    (x : X) (T : Z) :
    ∃ D, HasDirichletEnergy (ball x R \ closedBall x a) (dlsAnnulusBlend a R x ξ ρ f g T) D ∧
      D ≤ 2 * (R-a) / R * (16 * (m:ℝ)^3 * (K:ℝ)^2 * ∫ θ : S, dlsBlendCost a R f g b c T θ ∂σ) := by
  let Ω : Opens X := ⟨ball x R \ closedBall x a,isOpen_ball.sdiff isClosed_closedBall⟩
  have h : IsDLSShell x a R Ω := IsDLSShell.annulus _ ha.le hR
  have hd : Bornology.IsBounded (Ω : Set X) := isBounded_ball.subset h.subset
  have h₁ := hb.radial hm h (Or.inr ha)
  have h₂ := hc.radial hm h (Or.inr ha)
  obtain ⟨G,hG⟩ := h₁.vectorGradient (Ω := Ω) hd one_le_two hξ
  obtain ⟨H,hH⟩ := h₂.vectorGradient (Ω := Ω) hd one_le_two hξ
  obtain ⟨hA,hB⟩ := weights_smooth x ha hR
  have hgrad := hG.blend hH hd (ξ T)
    (isOpen_lt continuous_const (continuous_id.dist continuous_const))
    (annulus_smooth_set (Ω := Ω) (x := x) (R := R) rfl ha) hA hB
  have hbound := hgrad.retract hd hρ
  obtain ⟨D,hD,-⟩ := (hbound.memMetric one_le_two).existsUnique_dirichletEnergy Ω.isOpen hd
  refine ⟨D,hD,(hD.le_bound_integral hbound).trans ?_⟩
  rw [← integral_const_mul]
  apply h.integral_le ha (integrable_finsetSum _ fun j _ => (hbound.1 j).1.integrable_sq)
    ((dls_blend_cost_integral hf hg hb hc T a R).1.const_mul _)
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,
    ae_all_iff.mpr (h₁.vectorGradient_le (Ω := Ω) hd one_le_two hξ hG),
    ae_all_iff.mpr (h₂.vectorGradient_le (Ω := Ω) hd one_le_two hξ hH)] with y hy h₁' h₂'
  exact sum_bound (f := f) (g := g) hm ha hξ T b c G H y
    ⟨not_le.mp (mt mem_closedBall.mpr hy.2),mem_ball.mp hy.1⟩ h₁' h₂'

end LeanGeometry.QValued
