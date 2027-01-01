module

import LeanGeometry.Ilmanen1995.GraphExtensionBounds
import LeanGeometry.Ilmanen1995.SupportNormalCurvature
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenGraphExtensionBounds

open LeanGeometry.Ilmanen1995
open Metric MeasureTheory Set
local notation "P" => ℝ × ℝ
local notation "D" => fderiv ℝ
assert_no_sorry graph_bounds_3L

/-- At an intermediate radius on the selected component the intrinsic
doubling bound controls both the gradient and the Hessian. -/
private theorem extensionBoundsClient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {p : E} {s : ℝ} {m : ℕ} {W : Measure (SurfaceVarifoldPoint E)}
    {V : Fin m → Measure (SurfaceVarifoldPoint E)} {θ : E → ℝ} {A : Set E}
    {τ : A → SurfacePlane E}
    (hc : HasLocalUnitComponents W θ p s V) (hg : HasSurfaceTangentGraph W A θ τ)
    (j : Fin m) (e : OrthonormalBasis (Fin 3) ℝ E) {u : P → ℝ} {z : P}
    {R L k : ℝ} (hL : 0 < L) (hk : 0 < k) (hcap : L * k ≤ 1/256) (hR : R ≤ 3 * L)
    (hu : ContDiffOn ℝ 2 u (ball z R)) (hz : D u z = 0)
    (hi : frameGraphParam e u '' ball z R ⊆ (surfaceVarifoldMass (V j)).support)
    (hb : ball (frameGraphParam e u z) (8 * L) ⊆ ball p s)
    (hd : ∀ x ∈ (surfaceVarifoldMass (V j)).support ∩ ball (frameGraphParam e u z) (8 * L),
      supportMaxNormalCurvature (surfaceVarifoldMass (V j)).support x ≤ 2 * k) :
    ∀ y ∈ ball z R, ‖D u y‖ ≤ quantitativeCGrad ∧ ‖D (D u) y‖ ≤ 8 * k := by
  have hcurv (x) (hx : x ∈ ball z R)
      (hx' : dist (frameGraphParam e u x) (frameGraphParam e u z) < 8 * L) :
      chartMaxNormalCurvature (frameGraphParam e u) x ≤ 2 * k := by
    rw [hc.frameGraphParam_curvature hg j e isOpen_ball hu hi hx (hb (mem_ball.mpr hx'))]
    exact hd _ ⟨hi (mem_image_of_mem _ hx), mem_ball.mpr hx'⟩
  intro y hy
  obtain ⟨hgrad, hdist⟩ := graph_bounds_3L e hL hk hcap hR hu hz hcurv y hy
  refine ⟨hgrad, ?_⟩
  linarith only [hcurv _ hy (hdist.trans_lt (by linarith)),
    norm_fderiv_fderiv_le_four_mul_chartMaxNormalCurvature e
      (hu.contDiffAt (isOpen_ball.mem_nhds hy)) hgrad]

assert_no_sorry extensionBoundsClient
end LeanGeometryTests.IlmanenGraphExtensionBounds
