module

public import LeanGeometry.Ilmanen1995.WindowPhysical
public import LeanGeometry.Ilmanen1995.WindowJoint
public import LeanGeometry.Ilmanen1995.WindowRadii
public import LeanGeometry.Ilmanen1995.GaussianBlowupSelection
import LeanGeometry.Ilmanen1995.FixedResidualComparison
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # All labels of one prescribed regular window on the selected sequence -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set MeasureTheory Topology Metric ProperImmersedSurfaceSlice
open scoped ContDiff Manifold ENNReal

local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M] [BorelSpace M]
    [MeasurableSpace E] [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M]
    [BorelSpace E] [Nonempty M] {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {ν μ : ℝ → Measure E} {Λ : Measure E} [Λ.Regular]
    {p y : E} {θ : E → ℝ} {F : ℝ × M → E} {ρ : ℝ → Measure M} {k t : ℕ → ℝ}
    {A : Set E} {τ : A → SurfacePlane E} {P : ℝ → E → SurfacePlane E}
    {D d T C ε a r R : ℝ} {B : ℝ → ℝ}

private theorem window_mass_lt (h : HasIntegralGaussianBlowup μ y T ν W A θ τ P d)
    (hd : d ≤ D) (p : E) (ha : 0 < a) :
    surfaceVarifoldMass W (closedBall p (2*a)) <
      ENNReal.ofReal (Real.pi*(windowCountBound D:ℝ)/4 * a^2) := by
  let : W.Regular := h.2.1
  let := isFiniteMeasureOnCompacts_surfaceVarifoldMass W
  have hm : (surfaceVarifoldMass W).real (closedBall p (2*a)) ≤
      gaussianBallGrowthConstant * d * (2*a)^2 :=
    h.2.2.2.1.symm ▸ h.closedBall_mass_le p (by positivity)
  apply (ENNReal.lt_ofReal_iff_toReal_lt measure_closedBall_lt_top.ne).mpr
  refine hm.trans_lt ?_
  have hc : 0 ≤ gaussianBallGrowthConstant := by unfold gaussianBallGrowthConstant; positivity
  have hn : 32 * gaussianBallGrowthConstant * |D| + 1 ≤ (windowCountBound D:ℝ) :=
    Nat.le_ceil _
  have hn' : 0 < (windowCountBound D:ℝ) := lt_of_lt_of_le (by positivity) hn
  have hi : 4*gaussianBallGrowthConstant*d < Real.pi*(windowCountBound D:ℝ)/4 := by
    linarith only [hn,mul_lt_mul_of_pos_right Real.pi_gt_three hn',
      mul_le_mul_of_nonneg_left (hd.trans (le_abs_self D)) hc,
      mul_nonneg hc (abs_nonneg D)]
  linarith only [mul_lt_mul_of_pos_right hi (sq_pos_of_pos ha)]

/-- Every sufficiently late approximant admits a whole embedded cut
from the prescribed compact set of normalized radii. -/
public theorem HasIntegralGaussianBlowup.eventually_window_cuts
    (h : HasIntegralGaussianBlowup μ y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F ρ y T k t S W (ν (-1)) Λ C B)
    (hd : d ≤ D) (hε : ε ∈ Ioc 0 (windowTolerance D)) (ha : 0 < a)
    (hm : Λ (closedBall p (2*a)) < ENNReal.ofReal (ε^2))
    {U : Set ℝ} (hU : IsCompact U) (hsub : U ⊆ Ioo (1:ℝ) 2) (hvU : 1/2 < volume.real U) :
    ∀ᶠ n in atTop, ∃ u ∈ U, ∃ m ≤ windowCountBound D,
      (S n).IsWindowCut p a (a*u) (windowExcess D ε) m := by
  let : W.Regular := h.2.1
  let := isFiniteMeasureOnCompacts_surfaceVarifoldMass W
  let : ∀ j, IsFiniteMeasureOnCompacts (surfaceVarifoldMass (S j).varifold) := fun j ↦ by
    let := (S j).isFiniteMeasureOnCompacts_varifold
    exact isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  let : ∀ j, IsFiniteMeasureOnCompacts (S j).curvatureEnergyMeasure :=
    fun j ↦ (S j).isFiniteMeasureOnCompacts_curvatureEnergyMeasure
  obtain ⟨_, _, _, hsm, hv, _, hcurv, _⟩ := hsel.1
  have hu := hv.surfaceVarifoldMass.eventually_measure_compact_lt
    (isCompact_closedBall p (2*a)) (window_mass_lt h hd p ha)
  have he := hcurv.eventually_measure_compact_lt (isCompact_closedBall p (2*a)) hm
  filter_upwards [hu,he] with n hn hn'
  exact exists_window_cut_at_scale hU hsub hvU (hsm n).2.2.2.2.1 ha hε hn hn'

/-- The whole cut limits are the restrictions of the original marked measure
in sum. They have unit density wherever active, including when they miss the center. -/
public theorem HasIntegralGaussianBlowup.window_sequence
    (h : HasIntegralGaussianBlowup μ y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F ρ y T k t S W (ν (-1)) Λ C B)
    (hd : d ≤ D) (hε : ε ∈ Ioc 0 (windowTolerance D))
    (hp : p ∈ (ν (-1)).support) (hr : 0 < r)
    (hm : Λ (ball p r) < ENNReal.ofReal (ε^2)) :
    ∃ n : ℕ, 0 < n ∧ n ≤ windowCountBound D ∧ ∃ s ∈ Ioo (r/4) (r/2),
      ∃ V : Fin n → Measure (SurfaceVarifoldPoint E),
        HasEmbeddedComponentSequence S p (r/4) s (windowExcess D ε) V ∧
        HasLocalUnitSheets W θ p s (windowExcess D ε) V ∧
        (∑ j, V j) = W.restrict (Prod.fst ⁻¹' ball p s) := by
  let : W.Regular := h.2.1
  let := isFiniteMeasureOnCompacts_surfaceVarifoldMass W
  have ha : 0 < r/4 := by positivity
  obtain ⟨U,hU,hsub,hvol,hzero⟩ := exists_compact_window_radii (surfaceVarifoldMass W) p ha
  have hsmall := (measure_mono (closedBall_subset_ball
    (by linarith : 2*(r/4) < r) (x := p))).trans_lt hm
  obtain ⟨u,hu,n,hn,V,hV,hsum⟩ := exists_joint_window_sequence hU hsel.1.2.2.2.2.1
    (h.eventually_window_cuts hsel hd hε ha hsmall hU hsub hvol)
  have hs : r/4*u ∈ Ioo (r/4) (r/2) :=
    ⟨lt_mul_of_one_lt_right ha (hsub hu).1, by linarith only [mul_lt_mul_of_pos_left (hsub hu).2 ha]⟩
  have hs' := ha.trans hs.1
  have hη := windowExcess_pos D hε.1
  have hmul := (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hn) hη.le).trans_lt
    (window_budget hε).2.2.2.2.2
  have hc := hV.unit_sheets hsum h.2.2.2.2.2.2.1 hsel.1.2.2.2.2.1 hsel.1.unit_defect hs' hη hmul
  rw [← h.2.2.2.1] at hp
  obtain ⟨j,_⟩ := (hc.2.2.2 p (mem_ball_self hs')).1.mp hp
  exact ⟨n,j.pos,hn,_,hs,V,hV,hc,hV.sum_of_sphere_null hsum (hzero u hu)⟩

end LeanGeometry.Ilmanen1995
