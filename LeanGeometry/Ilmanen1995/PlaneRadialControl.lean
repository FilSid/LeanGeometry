module

public import LeanGeometry.Ilmanen1995.PlaneGraph
public import LeanGeometry.Ilmanen1995.SheetGraphRadialExcess
import all LeanGeometry.Ilmanen1995.SheetGraphRadialExcess
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Small radial normal on a single sheet of arbitrary codimension -/

namespace LeanGeometry.Ilmanen1995
open MeasureTheory Filter Set Metric
open scoped InnerProductSpace Matrix

local notation "P" => ℝ × ℝ
local notation "D" => fderiv ℝ
local notation "frame" => (![(1,0),(0,1)] : Fin 2 → P)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {e : Fin 2 → E} {F : P → E} {z : P} {R s : ℝ}

/-- The fixed tangent projection annihilates the linear part. The error
is governed by the oscillation of the entire derivative in ambient norm. -/
public theorem IsPlaneShrinkerGraphOn.small_normal {Q : SurfacePlane E} {y : P}
    (hF : IsPlaneShrinkerGraphOn e F (ball z R)) (hR : 0 < R)
    (hs : ∀ x ∈ ball z R, ‖D F x - planeLift e‖ ≤ 1 / 8) (hy : y ∈ ball z R)
    (ht : HasStrongSurfaceTangent (F '' ball z R) (F y) Q) :
    ‖(F y - F z) - Q.val (F y - F z)‖ ≤ (1/4 : ℝ) * ‖F y - F z‖ := by
  let T := Submodule.span ℝ (range fun i ↦ D F y (frame i))
  have hchart : IsProjectedSurfaceChart (F '' ball z R) univ (planeCoords e) (ball z R) F :=
    ⟨isOpen_univ, isOpen_ball, (inter_univ _).symm, hF.2.2.1, hF.2.1.of_le (by norm_num)⟩
  have hQ : Q.val = T.starProjection := by
    rw [(hchart.unique_strong_tangent hy Q).mp ht]
    rfl
  have hT (u : P) : D F y u ∈ T := by
    have he : frame = ⇑(Module.Basis.finTwoProd ℝ) := by funext i; fin_cases i <;> simp
    change D F y u ∈ Submodule.span ℝ (range (D F y ∘ frame))
    rw [he, range_comp]
    change D F y u ∈ Submodule.span ℝ ((D F y).toLinearMap '' _)
    rw [← Submodule.map_span, (Module.Basis.finTwoProd ℝ).span_eq]
    exact ⟨u, Submodule.mem_top, rfl⟩
  have hzero (v : P) : Tᗮ.starProjection (D F y v) = 0 := by
    rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_eq_self_iff.mpr (hT v),
      sub_self]
  let g (x : P) := F x - D F y x
  have hd (x) (hx : x ∈ ball z R) : HasFDerivAt g (D F x - D F y) x :=
    ((hF.2.1.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt
      (by norm_num)).hasFDerivAt.sub (D F y).hasFDerivAt
  have hg : ‖g y - g z‖ ≤ 1/4 * ‖y-z‖ := by
    apply (convex_ball z R).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx ↦ (hd x hx).differentiableAt) _ (mem_ball_self hR) hy
    intro x hx
    rw [(hd x hx).fderiv]
    linarith only [norm_sub_le_norm_sub_add_norm_sub (D F x) (planeLift e) (D F y),
      hs x hx, hs y hy, norm_sub_rev (planeLift e) (D F y)]
  have hdist := norm_planeCoords_le hF.1 (F y - F z)
  rw [map_sub, hF.2.2.1 _ hy, hF.2.2.1 _ (mem_ball_self hR)] at hdist
  have heq : Tᗮ.starProjection (g y - g z) = (F y - F z) - Q.val (F y - F z) := by
    simp only [g, map_sub, hzero, sub_zero]
    rw [← map_sub, Submodule.starProjection_orthogonal_val, hQ, map_sub]
  rw [← heq]
  exact (Tᗮ.norm_starProjection_apply_le _).trans (hg.trans
    (mul_le_mul_of_nonneg_left hdist (by norm_num)))

variable [MeasurableSpace E] [BorelSpace E] {p q : E} {η : ℝ} {m : ℕ}
    {W : Measure (SurfaceVarifoldPoint E)} {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    {θ : E → ℝ} {A : Set E} {τ : A → SurfacePlane E}

/-- An exhausted tangent graph supplies the pointwise marked estimate
needed by the radial material variation theorem. -/
public theorem HasLocalUnitSheets.ae_small_plane_radial_normal
    (hc : HasLocalUnitSheets W θ p s η V) (hg : HasSurfaceTangentGraph W A θ τ)
    (j : Fin m) (hp : F z = q) (hz : D F z = planeLift e)
    (hF : IsPlaneShrinkerGraphOn e F (ball z (3*(s/1024))))
    (hi : F '' ball z (3*(s/1024)) ⊆ (surfaceVarifoldMass (V j)).support)
    (hH : ∀ y ∈ ball z (3*(s/1024)), s * ‖D (D F) y‖ ≤ 16)
    (hcover : (surfaceVarifoldMass (V j)).support ∩ ball q (s/102400) ⊆
      F '' ball z (3*(s/1024))) (hR : R ≤ s / 102400) :
    ∀ᵐ b ∂V j, b.1 ∈ ball q R →
      ‖(b.1 - q) - b.2.val (b.1 - q)‖ ≤ (1/4 : ℝ) * ‖b.1 - q‖ := by
  let t := s / 102400
  have hs := hc.1
  have ht : 0 < t := by unfold t; positivity
  have hsub : ball z t ⊆ ball z (3*(s/1024)) := ball_subset_ball (by unfold t; linarith)
  have hgrad (x : P) (hx : x ∈ ball z t) : ‖D F x - planeLift e‖ ≤ 1/8 := by
    have hdiff (y : P) (hy : y ∈ ball z t) :=
      ((hF.2.1.contDiffAt (isOpen_ball.mem_nhds (hsub hy))).fderiv_right
        (m := 1) (by norm_num)).differentiableAt_one
    have hb (y : P) (hy : y ∈ ball z t) : ‖D (D F) y‖ ≤ 16/s :=
      (le_div_iff₀' hs).mpr (hH y (hsub hy))
    have hm := (convex_ball z t).norm_image_sub_le_of_norm_fderiv_le hdiff hb (mem_ball_self ht) hx
    rw [hz] at hm
    have hxt : ‖x-z‖ < s / 102400 := by simpa [mem_ball, dist_eq_norm, t] using hx
    refine hm.trans ((mul_le_mul_of_nonneg_left hxt.le (by positivity : 0 ≤ 16/s)).trans ?_)
    field_simp
    norm_num
  have hS : ∀ᵐ b ∂V j, b.1 ∈ (surfaceVarifoldMass (V j)).support :=
    ae_of_ae_map measurable_fst.aemeasurable (Measure.support_mem_ae (μ := surfaceVarifoldMass (V j)))
  filter_upwards [hS, ae_tangent_of_submeasure hg (hc.2.1.le j)] with b hb ht' hb'
  obtain ⟨x, hx₀, hx⟩ := hcover ⟨hb, ball_subset_ball hR hb'⟩
  have hx' : x ∈ ball z t := by
    have he := norm_planeCoords_le hF.1 (F x - F z)
    rw [map_sub, hF.2.2.1 _ hx₀, hF.2.2.1 _ (mem_ball_self (by positivity)), hp, hx] at he
    rw [mem_ball,dist_eq_norm]
    exact he.trans_lt (by rw [← dist_eq_norm]; exact (mem_ball.mp hb').trans_le hR)
  have ht'' : HasStrongSurfaceTangent (F '' ball z t) (F x) b.2 := by
    rw [hx]
    exact ht'.mono ((image_mono hsub).trans (hi.trans (hc.2.1.support_subset j)))
  simpa only [hp,hx] using (hF.mono hsub).small_normal ht hgrad hx' ht''

end LeanGeometry.Ilmanen1995
