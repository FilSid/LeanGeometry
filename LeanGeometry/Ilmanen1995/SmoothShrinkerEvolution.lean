module

public import LeanGeometry.Ilmanen1995.SmallTangentGraphs
public import LeanGeometry.Ilmanen1995.MovingCenterDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Smooth self-similar patches at all negative times -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {W : Measure (SurfaceVarifoldPoint E)} {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E}
    {U : Set E} {p : E →L[ℝ] Plane} {V : Set Plane} {G : Plane → E} {m : ℝ}
variable {ν : ℝ → Measure E} {x : E} {a t : ℝ}

namespace ShrinkerPatches

omit [MeasurableSpace E] [BorelSpace E] in
private theorem normal_velocity {z : Plane} {τ : ℝ}
    (h : chartShrinkerResidual τ G frame 0 z = 0) {γ : ℝ → E}
    (hd : HasDerivAt γ ((-(2*τ)⁻¹) • G z) t) :
    (Submodule.span ℝ (range (fun i ↦ fderiv ℝ G z (frame i))))ᗮ.starProjection
      (deriv γ t) = chartMeanCurvatureVector G frame z := by
  rw [hd.deriv,map_smul,neg_smul]
  rw [chartShrinkerResidual,chartNormalPosition,sub_zero] at h
  exact (eq_neg_of_add_eq_zero_left h).symm

omit [MeasurableSpace E] [BorelSpace E] in
private theorem dilation_motion {z : Plane} (ht : t < 0)
    (hi : LinearIndependent ℝ (fun i ↦ fderiv ℝ G z (frame i)))
    (hh : chartShrinkerResidual 1 G frame 0 z = 0) :
    let F := Real.sqrt (-t) • G
    chartShrinkerResidual (-t) F frame 0 z = 0 ∧
      (Submodule.span ℝ (range (fun i ↦ fderiv ℝ F z (frame i))))ᗮ.starProjection
        (deriv (fun s ↦ Real.sqrt (-s) • G z) t) = chartMeanCurvatureVector F frame z := by
  intro F
  have hpos := neg_pos.mpr ht
  have ha := Real.sqrt_pos.mpr hpos
  have he : chartShrinkerResidual (-t) F frame 0 z = 0 := by
    have hh' := chartShrinkerResidual_dilate 1 G frame 0 z hi ha.ne'
    rwa [Real.sq_sqrt hpos.le,mul_one,smul_zero,hh,smul_zero] at hh'
  refine ⟨he,normal_velocity he ?_⟩
  have hd := (Real.hasDerivAt_sqrt hpos.ne').comp t (hasDerivAt_id t).neg
  rw [mul_neg_one] at hd
  refine (hd.smul_const (G z)).congr_deriv ?_
  dsimp [F]
  rw [smul_smul]
  congr 1
  field_simp [ht.ne,ha.ne']
  nlinarith [Real.sq_sqrt hpos.le]

omit [FiniteDimensional ℝ E] in
private theorem dilated_mem (ha : 0 < a) (μ : Measure E) (x : E) :
    x ∈ (dilateAreaMeasure a μ).support ↔ a⁻¹ • x ∈ μ.support := by
  simpa only [parabolicAreaRescale_zero,inv_inv,zero_add] using
    mem_support_parabolicAreaRescale_iff μ 0 x (inv_pos.mpr ha)

omit [FiniteDimensional ℝ E] in
private theorem dilated_restrict (ha : 0 < a) (μ : Measure E) (hu : IsOpen U) :
    (dilateAreaMeasure a μ).restrict ((fun z ↦ a⁻¹ • z) ⁻¹' U) =
      dilateAreaMeasure a (μ.restrict U) := by
  have hv : MeasurableSet ((fun y : E ↦ a⁻¹ • y) ⁻¹' U) :=
    (hu.preimage (continuous_const.smul continuous_id)).measurableSet
  have hh : Measurable (fun y : E ↦ a • y) := measurable_const.smul measurable_id
  rw [dilateAreaMeasure,Measure.restrict_smul,
    Measure.restrict_map hh hv,dilateAreaMeasure]
  simp only [preimage_preimage,inv_smul_smul₀ ha.ne']
  rfl

omit [FiniteDimensional ℝ E] in
private theorem dilated_chart {μ : Measure E}
    (h : IsProjectedSurfaceChart μ.support U p V G) (ha : 0 < a) :
    IsProjectedSurfaceChart (dilateAreaMeasure a μ).support ((fun z ↦ a⁻¹ • z) ⁻¹' U)
      (a⁻¹ • p) V (a • G) := by
  refine ⟨h.1.preimage (continuous_const.smul continuous_id),h.2.1,?_,?_,
    contDiffOn_const.smul h.2.2.2.2⟩
  · ext y
    rw [mem_inter_iff,dilated_mem ha,mem_preimage,← mem_inter_iff,← h.2.2.1]
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z,hz,(inv_smul_smul₀ ha.ne' (G z)).symm⟩
    · rintro ⟨z,hz,he⟩
      exact ⟨z,hz,(congrArg (a • ·) he).trans (smul_inv_smul₀ ha.ne' _)⟩
  · intro z hz
    change a⁻¹ • p (a • G z) = z
    rw [map_smul,inv_smul_smul₀ ha.ne',h.2.2.2.1 z hz]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem spacetime_smooth (hc : ContDiffOn ℝ ∞ G V) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Plane ↦ Real.sqrt (-z.1) • G z.2) (Iio 0 ×ˢ V) := by
  refine (ContDiffOn.sqrt (contDiffOn_fst.neg) ?_).smul
    (hc.comp contDiffOn_snd (fun _ hz ↦ hz.2))
  exact fun _ hz ↦ (neg_pos.mpr hz.1).ne'

end ShrinkerPatches

variable {m₀ : ℝ → Measure E} {y : E} {T : ℝ} {P : ℝ → E → SurfacePlane E} {d : ℝ}

open ShrinkerPatches in
/-- The entire negative-time trajectory of any smooth reference
graph is a smooth local mean curvature flow in normal velocity. The
charts cover the moving support in the indicated open windows, and
the measure retains its constant positive integer weight. -/
public theorem HasIntegralGaussianBlowup.smooth_patch_evolution
    (h : HasIntegralGaussianBlowup m₀ y T ν W A θ τ P d)
    (hx : HasSmoothShrinkerGraphAt W θ x) :
    ∃ (U : Set E) (p : E →L[ℝ] Plane) (V : Set Plane) (G : Plane → E) (n : ℕ),
      x ∈ U ∧ p x ∈ V ∧ G (p x) = x ∧ 0 < n ∧ θ x = n ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × Plane ↦ Real.sqrt (-z.1) • G z.2) (Iio 0 ×ˢ V) ∧
      ∀ t < 0,
        let a := Real.sqrt (-t)
        let B := (fun z ↦ a⁻¹ • z) ⁻¹' U
        let F := a • G
        a • x ∈ (ν t).support ∩ B ∧ IsProjectedSurfaceChart (ν t).support B (a⁻¹ • p) V F ∧
        (ν t).restrict B = dilateAreaMeasure a (ENNReal.ofReal (θ x) •
          ((volume.withDensity (coareaAreaDensity G V)).restrict V).map G) ∧
        ∀ z ∈ V, θ (a⁻¹ • F z) = n ∧ chartShrinkerResidual (-t) F frame 0 z = 0 ∧
          (Submodule.span ℝ (range (fun i ↦ fderiv ℝ F z (frame i))))ᗮ.starProjection
            (deriv (fun s ↦ Real.sqrt (-s) • G z) t) = chartMeanCurvatureVector F frame z := by
  obtain ⟨U,p,V,G,_,n,hg,hx,hn,hm,hθ,_,_,_,hc,hs,hμ,_⟩ := hx
  obtain ⟨hp,he⟩ := hg.regular.1 x hx
  refine ⟨U,p,V,G,n,hx.2,hp,he,hn,hm,spacetime_smooth hc,?_⟩
  intro t ht a B F
  have ha : 0 < a := Real.sqrt_pos.mpr (neg_pos.mpr ht)
  have hv : ν t = dilateAreaMeasure a (surfaceVarifoldMass W) := by
    rw [h.2.2.2.1]
    exact (h.2.2.2.2.2.2.2.2.2.2 t ht).1
  rw [hv]
  refine ⟨?_,dilated_chart hg ha,(dilated_restrict ha _ hg.1).trans (congrArg _ hμ),?_⟩
  · rw [mem_inter_iff,dilated_mem ha]
    simpa only [B,mem_preimage,inv_smul_smul₀ ha.ne',mem_inter_iff] using hx
  · intro z hz
    refine ⟨?_,dilation_motion ht (hg.regular.2.2 _ hz).2.2.2 (hs z hz)⟩
    change θ (a⁻¹ • a • G z) = n
    rw [inv_smul_smul₀ ha.ne',hθ z hz,hm]

end LeanGeometry.Ilmanen1995
