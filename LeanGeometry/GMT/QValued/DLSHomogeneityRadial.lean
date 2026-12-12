module

public import LeanGeometry.GMT.QValued.DLSFrequency
public import LeanGeometry.GMT.QValued.Lift

/-! # DLS Corollary 3.16, radial homogeneity of the approximate differential -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω : Opens (Source m)} {f g : Source m → Sym (Source n) Q}
  {a : Source m → Fin Q → Source n} {L : Source m → Fin Q → Source m →L[ℝ] Source n}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))

variable {x y : Source m} {r R α : ℝ}
local notation "X" => Source m
local notation "S" => sphere (0:X) 1
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "B" => ball x R
local notation "μB" => volume.restrict B

/-- Positive dilations between arbitrary points on the same ray inside the
ball. At the center this includes the correct fixed-point condition. -/
@[expose] def IsDLSHomogeneous (f : Source m → Sym (Source n) Q) (x : Source m) (R α : ℝ) : Prop :=
  ∀ y ∈ ball x R, ∀ t : ℝ, 0 < t → x + t • (y - x) ∈ ball x R →
    f (x + t • (y - x)) = dilate (t ^ α) (f y)

variable [NeZero m]

/-- Reverse direction of the a.e. polar decomposition for the vanishing
of a measurable field. Truncation avoids any integrability requirement. -/
theorem dls_zero_of_ae_spheres {Y : Type*} [NormedAddCommGroup Y]
    {g : X → Y} (hg : AEStronglyMeasurable g μB)
    (hz : ∀ᵐ r ∂volume.restrict (Ioo 0 R), ∀ᵐ θ : S ∂σ, g (x + r • (θ:X)) = 0) :
    ∀ᵐ y ∂μB, g y = 0 := by
  let : IsFiniteMeasure μB := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let w (y : X) := min ‖g y‖ 1
  have hm : AEStronglyMeasurable w μB :=
    (show Continuous (fun y : Y => min ‖y‖ 1) from by fun_prop).comp_aestronglyMeasurable hg
  have hn (y : X) : 0 ≤ w y := le_min (norm_nonneg _) zero_le_one
  have hi : Integrable w μB := (integrable_const (1:ℝ)).mono' hm
    (Eventually.of_forall fun y => by rw [Real.norm_of_nonneg (hn y)]; exact min_le_right _ _)
  have he : (∫ y, w y ∂μB) = 0 := by
    rw [dls_integral_ball_spheres hi]
    apply integral_eq_zero_of_ae
    filter_upwards [hz] with r hr
    simp only [dlsSurfaceIntegral,Pi.zero_apply]
    apply mul_eq_zero_of_right
    apply integral_eq_zero_of_ae
    filter_upwards [hr] with θ hθ
    simp [w,hθ]
  filter_upwards [(integral_eq_zero_iff_of_nonneg hn hi).mp he] with y hy
  by_contra h
  exact (lt_min (norm_pos_iff.mpr h) zero_lt_one).ne' hy

/-- Correct radial Euler equation, including the degree-zero case. The
sphere identity is pulled back to almost every point of the ball. -/
theorem dls_radial_euler_of_frequency (hb : IsBounded (Ω : Set X))
    (hmin : IsDirMinimizing Ω f) (hcont : ContinuousOn f Ω)
    (hR : 0 < R) (hx : B ⊆ (Ω : Set X))
    (hp : ∀ s ∈ Ioo 0 R, 0 < dlsHeight f x s)
    (hi : ∀ s ∈ Ioo 0 R, dlsFrequency f x s = α) :
    ∀ᵐ y ∂μB, ∀ b M, HasApproxQFDerivAt f b M y →
      ∀ i, M i (y-x) = α • b i := by
  obtain ⟨a,L,ha,hL,hd⟩ := dls_memLp_derivative_labels hb hmin.sobolev
  have hs : ∀ᵐ r ∂volume.restrict (Ioo 0 R), ∀ᵐ θ : S ∂σ,
      let y := x + r • (θ:X)
      ∀ i, L y i (y-x) = α • a y i := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      dls_frequency_derivative hb hmin hcont hd hR hx hp] with r hr hf
    have he : dlsFrequency f x =ᶠ[𝓝 r] fun _ => α :=
      (isOpen_Ioo.eventually_mem hr).mono hi
    filter_upwards [hf.2.2.mp (he.deriv_eq.trans (deriv_const _ _))] with θ hθ
    let y := x + r • (θ:X)
    have hd' : r • dlsRadialUnit x y = y - x := by
      rw [dlsRadialUnit,← dist_eq_norm,show dist y x = r from dls_dist_polar x hr.1.le θ,
        smul_inv_smul₀ hr.1.ne']
    intro _ i
    change L y i (y-x) = α • a y i
    rw [← hd']
    rw [map_smul,hθ i,smul_smul,← mul_div_assoc,← hi r hr]
    rfl
  have hw (i : Fin Q) : ∀ᵐ y ∂μB, L y i (y-x) - α • a y i = 0 := by
    apply dls_zero_of_ae_spheres
    · have hc : Continuous (fun z : (X →L[ℝ] Source n) × X => z.1 (z.2-x)) := by fun_prop
      have h := hc.comp_aestronglyMeasurable
        ((hL i).aestronglyMeasurable.prodMk (continuous_id.aestronglyMeasurable))
      exact (h.sub ((ha i).aestronglyMeasurable.const_smul α)).mono_measure
        (Measure.restrict_mono hx le_rfl)
    filter_upwards [hs] with r hr
    filter_upwards [hr] with θ hθ using sub_eq_zero.mpr (hθ i)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hx hd,ae_all_iff.mpr hw]
    with y hy hy' b M hM
  obtain ⟨p,hp',hp''⟩ := hM.unique hy
  rw [← hp',← hp'']
  exact fun i => sub_eq_zero.mp (hy' (p i))

end LeanGeometry.QValued
