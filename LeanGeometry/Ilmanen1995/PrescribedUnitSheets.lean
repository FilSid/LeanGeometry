module

public import LeanGeometry.Ilmanen1995.MacroUnitSheets
public import LeanGeometry.Ilmanen1995.GaussianAreaRatioWindow
import LeanGeometry.Ilmanen1995.UnitAnnulusApproximation
import LeanGeometry.Ilmanen1995.UnitAnnulusQuantization
import LeanGeometry.Ilmanen1995.VagueCurvatureBudget
import all LeanGeometry.Ilmanen1995.ScaledRegularCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Unit sheets at a prescribed scale

Ilmanen (1995), estimate (23). First select a long interval of nearly
constant mass ratio. On its interior, a single smooth approximation suffices
to quantize that ratio. The weak component extraction uses the original
sequence, with its small curvature budget on the full prescribed ball.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set Topology ProperImmersedSurfaceSlice
open scoped ContDiff ENNReal Manifold
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (ℝ × ℝ) M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]

omit [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M] [Nonempty M] in
private theorem zoom_control (X : ProperImmersedSurfaceSlice M E)
    (hx : ContMDiff IP 𝓘(ℝ, E) ∞ X.position) (p : E) {a : ℝ} (ha : 0 < a) :
    let Z := X.parabolicZoom p ha
    ContMDiff IP 𝓘(ℝ, E) ∞ Z.position ∧
    (∀ j, ContDiffOn ℝ 3 (Z.position ∘ Z.inverse j) (Z.charts j).target) ∧
    Z.curvatureEnergyMeasure.real (closedBall 0 2) =
      X.curvatureEnergyMeasure.real (closedBall p (2*a)) := by
  intro Z
  have hz : ContMDiff IP 𝓘(ℝ, E) ∞ Z.position := by
    have hg : ContDiff ℝ ∞ (fun z : E ↦ a⁻¹ • (z-p)) :=
      (contDiff_id.sub contDiff_const).const_smul _
    exact hg.contMDiff.comp hx
  refine ⟨hz, ?_, ?_⟩
  · intro j
    have hc := (hz.comp_contMDiffOn (Z.chartSmooth j)).contDiffOn
    exact (hc.of_le (by simp : (3 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).congr
      (fun _ hu ↦ congrArg Z.position (Z.inverse_eq _ hu))
  · rw [Z.curvatureEnergyMeasure_real_apply_of_subset_isCompact measurableSet_closedBall
      Subset.rfl (isCompact_closedBall _ _), mul_comm 2 a]
    exact X.zoom_energy p ha 2

set_option maxHeartbeats 900000 in
/-- A single fraction and energy threshold apply at every center and every
admissible input radius. The number of labels need not equal the multiplicity
at the center, since some nearby sheets can miss it. -/
public theorem exists_prescribed_unit_sheet_threshold_with_limits (D : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ c ∈ Ioo (0 : ℝ) 1, ∃ ε₀ > (0 : ℝ),
    ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M]
      [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
      [SecondCountableTopology M] [IsManifold IP ∞ M] [Nonempty M]
      {μ ν : ℝ → Measure E} {y : E} {T d : ℝ} {W : Measure (SurfaceVarifoldPoint E)}
      {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E} {P : ℝ → E → SurfacePlane E}
      {F : ℝ × M → E} {ρ : ℝ → Measure M} {k t : ℕ → ℝ}
      {S : ℕ → ProperImmersedSurfaceSlice M E} {Λ : Measure E} [Λ.Regular] {C : ℝ} {B : ℝ → ℝ},
      HasIntegralGaussianBlowup μ y T ν W A θ τ P d →
      HasGaussianBlowupSelection F ρ y T k t S W (ν (-1)) Λ C B → d ≤ D →
      ∀ p ∈ (ν (-1)).support, ∀ {s : ℝ}, 0 < s → s * (‖p‖ + s) ≤ ε₀ →
        Λ (closedBall p s) < ENNReal.ofReal (ε₀^2) →
        ∃ m : ℕ, 0 < m ∧ m ≤ ⌈gaussianBallGrowthConstant * |D| + 1⌉₊ ∧
          ∃ V : Fin m → Measure (SurfaceVarifoldPoint E),
            HasLocalUnitSheets W θ p (c*s) η V ∧ HasMaterialSheetLimits S p (c*s) V := by
  let N := ⌈gaussianBallGrowthConstant * |D| + 1⌉₊
  obtain ⟨κ, hκ, hmacro⟩ := exists_macro_sheet_threshold N hη
  have hk := hκ.1
  obtain ⟨δ, hd, hquant⟩ := exists_unit_annulus_quantization N (half_pos hk)
  let σ := min (κ/2) (δ/2)
  have hs : 0 < σ := lt_min (half_pos hk) (half_pos hd)
  have hsk : σ ≤ κ/2 := min_le_left ..
  have hsd : σ < δ := (min_le_right ..).trans_lt (half_lt_self hd)
  obtain ⟨c, hc, e, he, hwindow⟩ :=
    exists_gaussian_area_ratio_window (D := D) hs
      (show κ / 2 ∈ Ioo (0 : ℝ) 1 from ⟨half_pos hk, by linarith [hκ.2]⟩)
  let ε₀ := min e (min (Real.sqrt δ) (Real.sqrt κ))
  have he₀ : 0 < ε₀ := by unfold ε₀; positivity
  have he₂ : ε₀^2 ≤ min δ κ := by
    have hx : ε₀ ≤ Real.sqrt δ ∧ ε₀ ≤ Real.sqrt κ := le_min_iff.mp (min_le_right ..)
    exact le_min ((pow_le_pow_left₀ he₀.le hx.1 2).trans_eq (Real.sq_sqrt hd.le))
      ((pow_le_pow_left₀ he₀.le hx.2 2).trans_eq (Real.sq_sqrt hk.le))
  let q := min (κ*c/2) (1/2)
  have hq : 0 < q := by unfold q; positivity
  refine ⟨q, ⟨hq, (min_le_right ..).trans_lt (by norm_num)⟩, ε₀, he₀, ?_⟩
  intro E _ _ _ _ _ M _ _ _ _ _ _ _ _ μ ν y T d W A θ τ P F ρ k t S Λ hΛ C B h hsel hdD p hp s hs₀ hsize henergy
  obtain ⟨u, hcu, hu, b, hb, hbN, hmass⟩ := hwindow h hdD p hp hs₀
    (hsize.trans (min_le_left ..))
  let a := u / 2
  have ha : 0 < a := half_pos ((mul_pos hc hs₀).trans_le hcu)
  have hlarge : 2 * a ≤ s := by unfold a; linarith
  have hW : surfaceVarifoldMass W = ν (-1) := h.2.2.2.1
  let : W.Regular := h.2.1
  have hθ := h.2.2.2.2.2.2.1
  have hratio (r) (hr : r ∈ Icc (κ*a) (4*a)) :
      Real.pi * (b - σ) * r^2 < (surfaceVarifoldMass W).real (ball p r) ∧
      (surfaceVarifoldMass W).real (closedBall p r) < Real.pi * (b + σ) * r^2 := by
    rw [hW]
    apply hmass
    unfold a at hr
    constructor <;> linarith only [hr.1, hr.2]
  have hdef := hsel.1.unit_defect
  obtain ⟨_, _, _, hsm, hv, _, hcurv, _⟩ := hsel.1
  have hsmooth (j) := (hsm j).2.2.2.2.1
  let : ∀ j, IsFiniteMeasureOnCompacts (S j).curvatureEnergyMeasure :=
    fun j ↦ (S j).isFiniteMeasureOnCompacts_curvatureEnergyMeasure
  have hev := hcurv.eventually_measure_compact_lt (isCompact_closedBall p (2*a))
    ((measure_mono (closedBall_subset_closedBall hlarge)).trans_lt henergy)
  obtain ⟨j, hj, hunit⟩ := (hev.and (eventually_unit_annulus_bounds hv ha hκ.2 hsd
    (show σ ≤ b by linarith [hκ.2]) hratio)).exists
  obtain ⟨hZ, h3, hE⟩ := zoom_control (S j) (hsmooth j) p ha
  have hE' : ((S j).parabolicZoom p ha).curvatureEnergyMeasure.real (closedBall 0 2) < δ :=
    hE.trans_lt ((ENNReal.toReal_lt_of_lt_ofReal hj).trans_le (he₂.trans (min_le_left ..)))
  obtain ⟨m, hmN, hm⟩ := hquant _ hZ h3 b (by linarith) hbN hE' hunit
  obtain ⟨hl, hu'⟩ := abs_lt.mp hm
  have hm0 : 0 < m := by
    by_contra! hm'
    have : (m : ℝ) ≤ 0 := by exact_mod_cast hm'
    linarith [hκ.2]
  have hmrat (r) (hr : r ∈ Icc (κ*a) (2*a)) :
      Real.pi * ((m : ℝ) - κ) * r^2 < (surfaceVarifoldMass W).real (ball p r) ∧
      (surfaceVarifoldMass W).real (closedBall p r) < Real.pi * ((m : ℝ) + κ) * r^2 := by
    obtain ⟨hlow, hupp⟩ := hratio r ⟨hr.1, by linarith [hr.2]⟩
    exact ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by linarith only [hl, hsk]) Real.pi_nonneg) (sq_nonneg _)) hlow,
      hupp.trans_le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by linarith only [hu', hsk]) Real.pi_nonneg) (sq_nonneg _))⟩
  obtain ⟨V, hV, hlim⟩ := hmacro hm0 hmN ha hθ hsmooth hv hdef
    (hev.mono fun _ hi ↦ hi.trans_le (ENNReal.ofReal_le_ofReal (he₂.trans (min_le_right ..)))) hmrat
  have hqs : q*s ≤ κ*a := by
    apply (mul_le_mul_of_nonneg_right (min_le_left _ _) hs₀.le).trans
    unfold a
    linarith only [mul_le_mul_of_nonneg_left hcu hk.le]
  exact ⟨m, hm0, hmN, V, hV.mono (mul_pos hq hs₀) hqs le_rfl, hlim.mono hqs⟩

/-- Forget the common subsequence when only the geometry of the limiting
sheets is needed. -/
public theorem exists_prescribed_unit_sheet_threshold (D : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ c ∈ Ioo (0 : ℝ) 1, ∃ ε₀ > (0 : ℝ),
    ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M]
      [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
      [SecondCountableTopology M] [IsManifold IP ∞ M] [Nonempty M]
      {μ ν : ℝ → Measure E} {y : E} {T d : ℝ} {W : Measure (SurfaceVarifoldPoint E)}
      {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E} {P : ℝ → E → SurfacePlane E}
      {F : ℝ × M → E} {ρ : ℝ → Measure M} {k t : ℕ → ℝ}
      {S : ℕ → ProperImmersedSurfaceSlice M E} {Λ : Measure E} [Λ.Regular] {C : ℝ} {B : ℝ → ℝ},
      HasIntegralGaussianBlowup μ y T ν W A θ τ P d →
      HasGaussianBlowupSelection F ρ y T k t S W (ν (-1)) Λ C B → d ≤ D →
      ∀ p ∈ (ν (-1)).support, ∀ {s : ℝ}, 0 < s → s * (‖p‖ + s) ≤ ε₀ →
        Λ (closedBall p s) < ENNReal.ofReal (ε₀^2) →
        ∃ m : ℕ, 0 < m ∧ m ≤ ⌈gaussianBallGrowthConstant * |D| + 1⌉₊ ∧
          ∃ V : Fin m → Measure (SurfaceVarifoldPoint E), HasLocalUnitSheets W θ p (c*s) η V := by
  obtain ⟨c, hc, ε₀, he, hr⟩ :=
    exists_prescribed_unit_sheet_threshold_with_limits D hη
  refine ⟨c, hc, ε₀, he, ?_⟩
  intro E _ _ _ _ _ M _ _ _ _ _ _ _ _ μ ν y T d W A θ τ P F ρ k t S Λ _ C B h hsel hd p hp s hs hsm henergy
  obtain ⟨m, hm, hN, V, hV, _⟩ := hr h hsel hd p hp hs hsm henergy
  exact ⟨m, hm, hN, V, hV⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The outer radius in (23) controls the shrinker drift on the input ball. -/
public theorem norm_add_lt_of_closedBall_subset_ball [Nontrivial E] {p : E} {s R : ℝ}
    (hs : 0 < s) (hsub : closedBall p s ⊆ ball 0 R) : ‖p‖ + s < R := by
  by_cases hp : p = 0
  · subst p
    obtain ⟨x, hx⟩ := exists_norm_eq E hs.le
    have hx' := mem_ball.mp (hsub (show x ∈ closedBall (0 : E) s by
      rw [mem_closedBall, dist_zero_right, hx]))
    simpa only [norm_zero, zero_add, dist_zero_right, hx] using hx'
  have hn : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hmem : (1 + s / ‖p‖) • p ∈ closedBall p s := by
    rw [mem_closedBall, dist_eq_norm, add_smul, one_smul, add_sub_cancel_left,
      norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hn.ne']
  have h := mem_ball.mp (hsub hmem)
  rwa [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul,
    div_mul_cancel₀ _ hn.ne'] at h

end LeanGeometry.Ilmanen1995
