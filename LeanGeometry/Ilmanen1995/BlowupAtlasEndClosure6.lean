module

public import LeanGeometry.Ilmanen1995.BlowupAtlasEndClosure5
import all LeanGeometry.Ilmanen1995.BlowupAtlasEndClosure5
import all LeanGeometry.Ilmanen1995.BlowupAtlasEndClosure4
import all LeanGeometry.Ilmanen1995.BlowupChartAtlasOverlap
import all LeanGeometry.Ilmanen1995.EmbeddedEndAnnuliClosure5
import all LeanGeometry.Ilmanen1995.ComponentAreaBalance
import all LeanGeometry.Ilmanen1995.ApproximationInteriorMass
import all LeanGeometry.Ilmanen1995.EmbeddedMaterialPart
import all LeanGeometry.Ilmanen1995.UnitComponentLimits
import all LeanGeometry.Ilmanen1995.LabeledMaterialCuts
import all LeanGeometry.Ilmanen1995.AffineHeightMeanValue
import all LeanGeometry.Ilmanen1995.LocalWeakShrinkerGraphs
import all LeanGeometry.Ilmanen1995.WeakComponentLimit
import all LeanGeometry.Ilmanen1995.FlatStationaryTangent
import all LeanGeometry.Ilmanen1995.StaticShrinkerSpatialTangents
import all LeanGeometry.Ilmanen1995.ComponentDensityLower
import all LeanGeometry.Ilmanen1995.EmbeddedAnnularEndsClosure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Unconditional Theorem 1 Branched-End Closure Finalizer (Worker 46)

Completes the Theorem 1 branched-end puncture-filling closure in arbitrary finite ambient
dimension `E`:
1. `exists_radialSq_regular_radius_at_concentration_point`
2. `unconditional_theorem1_punctureFilling_branched_shrinker`
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology Metric TauCeti
open scoped ContDiff InnerProductSpace Manifold ENNReal
open ProperImmersedSurfaceSlice

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)
local notation "𝔻*" => Set.Elem (Metric.ball (0 : ℂ) 1 \ {0})

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-! ## Section 1: Weak-Shrinker Macro Decomposition & Dimension-Free Height-Normal Helper -/

/-- Exact marginal of the centered joint varifold rescaling on a closed ball. -/
private theorem surfaceVarifoldMass_parabolicSurfaceVarifoldRescale_closedBall
    (y x : E) {r : ℝ} (hr : 0 < r) (W : Measure (SurfaceVarifoldPoint E)) (R : ℝ) :
    surfaceVarifoldMass (parabolicSurfaceVarifoldRescale y r W) (closedBall x R) =
      ENNReal.ofReal (r⁻¹ ^ 2) * surfaceVarifoldMass W (closedBall (y + r • x) (r * R)) := by
  have hzoom : Continuous (fun z : E ↦ r⁻¹ • (z - y)) :=
    (continuous_id.sub continuous_const).const_smul r⁻¹
  have hpre : (fun z : E ↦ r⁻¹ • (z - y)) ⁻¹' closedBall x R =
      closedBall (y + r • x) (r * R) := by
    ext z
    simp only [mem_preimage, mem_closedBall, dist_eq_norm]
    have hsm : r⁻¹ • (z - y) - x = r⁻¹ • (z - (y + r • x)) := by
      rw [smul_sub (r⁻¹) z (y + r • x), smul_add, inv_smul_smul₀ hr.ne', smul_sub]; abel
    rw [hsm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
      inv_mul_le_iff₀ hr]
  rw [surfaceVarifoldMass_parabolicSurfaceVarifoldRescale, parabolicAreaRescale,
    smul_apply, smul_eq_mul,
    Measure.map_apply hzoom.measurable isClosed_closedBall.measurableSet, hpre]

/-- Version of `exists_macro_unit_components` that also records
`IsWeakStaticSurfaceShrinkerOn (V l) (ball p (a * δ_in))` for every label `l`. -/
theorem exists_macro_unit_components_weak
    {X : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} [W.Regular]
    {p : E} {a δ_sl δ_in ε_thr η_H : ℝ} {m : ℕ}
    (ha : 0 < a) (hm : 0 < m)
    (hη_pos : 0 < η_H) (hη_le : η_H ≤ 1)
    (hδ_sl : δ_sl ∈ Ioo (0 : ℝ) 1)
    (hδ_in : δ_in ∈ Ioo (0 : ℝ) (1 / 2))
    (hε_cut : ε_thr ≤ Real.pi / (16 * (16 * ((m : ℝ) + 1)) ^ 3))
    (hε_sl : ε_thr ≤ δ_sl ^ 2 / 4)
    (hε_in : ε_thr ≤ δ_in ^ 2 / 4)
    (hlo : Real.pi / 2 < lowerCoeff δ_sl)
    (hhi : Real.pi * (m : ℝ) + δ_sl - (m : ℝ) * lowerCoeff δ_sl + lowerCoeff δ_sl <
      Real.pi * (1 + η_H / 2))
    (hinner : (Real.pi * (1 + η_H / 2)) / (1 - δ_in) ^ 2 + δ_in / 16 <
      (1 - δ_in) * (Real.pi * (1 + η_H)))
    (hSmooth : ∀ i, ContMDiff IP 𝓘(ℝ, E) ∞ (X i).position)
    (hV : VagueMeasureTendsto (fun i ↦ (X i).varifold) atTop W)
    (hDef : ∀ R, 0 < R → Tendsto (fun i ↦ (X i).defectEnergy 1 R) atTop (𝓝 0))
    (hCurv : ∀ᶠ i in atTop,
      (X i).curvatureEnergyMeasure (closedBall p (2 * a)) < ENNReal.ofReal ε_thr)
    (hMass_U : surfaceVarifoldMass W (closedBall p (2 * a)) <
      ENNReal.ofReal (Real.pi * (4 * (m : ℝ) + 1 / 2) * a ^ 2))
    (hMass_a : surfaceVarifoldMass W (closedBall p a) <
      ENNReal.ofReal ((Real.pi * (m : ℝ) + δ_sl) * a ^ 2))
    (hMass_sl : ENNReal.ofReal (Real.pi * ((m : ℝ) - 1 / 8) * (a * δ_sl) ^ 2) <
      surfaceVarifoldMass W (ball p (a * δ_sl)))
    (hMass_pt : ∀ k : Fin (64 * (m + 1) + 1),
      ENNReal.ofReal (Real.pi * ((m : ℝ) - 1 / 8) *
          (a * (1 + (k : ℝ) / ((64 * (m + 1) : ℕ) : ℝ))) ^ 2) <
        surfaceVarifoldMass W (ball p (a * (1 + (k : ℝ) / ((64 * (m + 1) : ℕ) : ℝ)))))
    (hW_den : ∀ z ∈ (surfaceVarifoldMass W).support, z ∈ ball p (a * δ_in) →
      ∃ d : ℝ, Tendsto (fun s : ℝ ↦ (surfaceVarifoldMass W).real (ball z s) / (Real.pi * s ^ 2))
        (𝓝[>] 0) (𝓝 d)) :
    ∃ (V : Fin m → Measure (SurfaceVarifoldPoint E)),
      IsLocalComponentSum W V (ball p (a * δ_in)) ∧
      (∀ l : Fin m, IsWeakStaticSurfaceShrinkerOn (V l) (ball p (a * δ_in))) ∧
      (∀ l : Fin m, ∀ z ∈ closedBall p (a * δ_in), ∀ s ∈ Ioc (0 : ℝ) (a * δ_in),
        (surfaceVarifoldMass (V l)).real (ball z s) ≤ Real.pi * (1 + η_H) * s ^ 2) ∧
      ∀ l : Fin m, ∀ z ∈ (surfaceVarifoldMass (V l)).support, z ∈ ball p (a * δ_in) →
        ∃ d : ℝ, Real.pi ≤ d ∧
          Tendsto (fun s : ℝ ↦ (surfaceVarifoldMass (V l)).real (ball z s) / s ^ 2)
            (𝓝[>] 0) (𝓝 d) := by
  let _ : IsFiniteMeasureOnCompacts (surfaceVarifoldMass W) :=
    isFiniteMeasureOnCompacts_surfaceVarifoldMass W
  let _ (i : ℕ) : IsFiniteMeasureOnCompacts (surfaceVarifoldMass (X i).varifold) :=
    let _ := (X i).isFiniteMeasureOnCompacts_varifold
    isFiniteMeasureOnCompacts_surfaceVarifoldMass (X i).varifold
  have hV_mass : VagueMeasureTendsto (fun i ↦ surfaceVarifoldMass (X i).varifold) atTop
      (surfaceVarifoldMass W) := hV.surfaceVarifoldMass
  have hCurv_cut : ∀ᶠ i in atTop,
      (X i).curvatureEnergyMeasure (closedBall p (2 * a)) <
        ENNReal.ofReal (Real.pi / (16 * (16 * ((m : ℝ) + 1)) ^ 3)) :=
    hCurv.mono fun _ hi ↦ hi.trans_le (ENNReal.ofReal_le_ofReal hε_cut)
  have hev_cut := eventually_exists_covering_cut_of_small_curv ha hm hSmooth hV hCurv_cut
    hMass_U hMass_pt
  have hev_up_a : ∀ᶠ i in atTop,
      (surfaceVarifoldMass (X i).varifold).real (ball p a) <
        (Real.pi * (m : ℝ) + δ_sl) * a ^ 2 := by
    have hev_lt := eventually_measure_compact_lt_of_vague_tendsto hV_mass
      (isCompact_closedBall p a) hMass_a
    filter_upwards [hev_lt] with i hi
    have hle : surfaceVarifoldMass (X i).varifold (ball p a) ≤
        surfaceVarifoldMass (X i).varifold (closedBall p a) :=
      measure_mono ball_subset_closedBall
    exact ENNReal.toReal_lt_of_lt_ofReal (hle.trans_lt hi)
  have hev_low_sl : ∀ᶠ i in atTop,
      Real.pi * ((m : ℝ) - 1 / 8) * (a * δ_sl) ^ 2 ≤
        (surfaceVarifoldMass (X i).varifold).real (ball p (a * δ_sl)) := by
    have hev_gt := eventually_measure_open_gt_of_vague_tendsto' hV_mass isOpen_ball hMass_sl
    filter_upwards [hev_gt] with i hi
    let _ := (X i).isFiniteMeasureOnCompacts_varifold
    have hfin_i : surfaceVarifoldMass (X i).varifold (ball p (a * δ_sl)) ≠ ⊤ :=
      (isFiniteMeasureOnCompacts_surfaceVarifoldMass (X i).varifold).lt_top_of_isCompact
        (isCompact_closedBall p (a * δ_sl)) |>.trans_le' (measure_mono ball_subset_closedBall) |>.ne
    have hlt := ENNReal.toReal_strict_mono hfin_i hi
    rw [ENNReal.toReal_ofReal (by
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have : 0 ≤ (m : ℝ) - 1 / 8 := by linarith
      positivity)] at hlt
    exact hlt.le
  have hev_all : ∀ᶠ i in atTop,
      (∃ r, (X i).IsCoveringMaterialCut p a r m) ∧
      (X i).curvatureEnergyMeasure (closedBall p (2 * a)) < ENNReal.ofReal ε_thr ∧
      (surfaceVarifoldMass (X i).varifold).real (ball p a) <
        (Real.pi * (m : ℝ) + δ_sl) * a ^ 2 ∧
      Real.pi * ((m : ℝ) - 1 / 8) * (a * δ_sl) ^ 2 ≤
        (surfaceVarifoldMass (X i).varifold).real (ball p (a * δ_sl)) :=
    hev_cut.and (hCurv.and (hev_up_a.and hev_low_sl))
  obtain ⟨N, hN⟩ := hev_all.exists_forall_of_atTop
  let g (i : ℕ) := N + i
  have hg : StrictMono g := fun _ _ hi ↦ Nat.add_lt_add_left hi N
  choose r hr using fun i ↦ (hN (g i) (Nat.le_add_right N i)).1
  choose A hA using fun i ↦ label_cut (hr i)
  obtain ⟨s_lim, hs_lim, τ, hτ, hτs⟩ := (isCompact_Icc (a := a) (b := a * 2)).tendsto_subseq
    (x := r) (fun i ↦ Ioo_subset_Icc_self (hr i).1)
  obtain ⟨χ, V, R_rem, hχ, hV_reg, hR_reg, hV_conv, hsum_eq, hR_zero⟩ :=
    IsComponentLabeling.exists_joint_limit (X := X ∘ (g ∘ τ)) (t := r ∘ τ) (A := A ∘ τ)
      (fun i ↦ hA (τ i)) hτs (hV.comp (hg.comp hτ).tendsto_atTop)
  let ψ := τ ∘ χ
  have hψ : StrictMono ψ := hτ.comp hχ
  let φ := g ∘ ψ
  have hφ : StrictMono φ := hg.comp hψ
  have hball_sub : ball p (a * δ_in) ⊆ ball p s_lim := by
    apply ball_subset_ball
    have : a * δ_in ≤ a := mul_le_of_le_one_right ha.le (by linarith [hδ_in.2])
    linarith [hs_lim.1]
  have hloc_sum : IsLocalComponentSum W V (ball p (a * δ_in)) :=
    ⟨hV_reg, R_rem, hR_reg, hsum_eq, measure_mono_null (preimage_mono hball_sub) hR_zero⟩
  have hweak : ∀ l : Fin m, IsWeakStaticSurfaceShrinkerOn (V l) (ball p (a * δ_in)) := by
    intro l
    let _ : (V l).Regular := hV_reg l
    have hw_s : IsWeakStaticSurfaceShrinkerOn (V l) (ball p s_lim) :=
      IsComponentLabeling.weak_limit (X := X ∘ φ) (t := r ∘ ψ) (A := A ∘ ψ)
        (fun i ↦ hA (ψ i)) (hτs.comp hχ.tendsto_atTop)
        (hV.comp hφ.tendsto_atTop)
        (fun R hR ↦ (hDef R hR).comp hφ.tendsto_atTop)
        l (hV_conv l)
    exact ⟨hw_s.1, fun Y hY hYc hYsub ↦ hw_s.2 Y hY hYc (hYsub.trans hball_sub)⟩
  refine ⟨V, hloc_sum, hweak, fun l z hz s hs ↦ ?_, fun l z hz_supp hz_ball ↦ ?_⟩
  · have hbound_i : ∀ i : ℕ,
        (X (φ i)).area.real (A (ψ i) l ∩ (X (φ i)).position ⁻¹' ball z s) <
          Real.pi * (1 + η_H) * s ^ 2 := by
      intro i
      obtain ⟨hcut_i, hcurv_i, hup_i, hlow_i⟩ := hN (φ i) (Nat.le_add_right N (ψ i))
      obtain ⟨hrcut, e, heq⟩ := hA (ψ i)
      have hr_gt : a < r (ψ i) := hrcut.1.1
      have hcov_sl : CoversMaterialComponents
          ((X (φ i)).position ⁻¹' ball p (a * δ_sl))
          ((X (φ i)).position ⁻¹' closedBall p (r (ψ i))) :=
        hrcut.2.2.2 (a * δ_sl) ⟨mul_pos ha hδ_sl.1,
          mul_le_of_le_one_right ha.le hδ_sl.2.le⟩ hlow_i
      have hcurv_sl : (∫ x in (X (φ i)).position ⁻¹' ball p a,
          ‖(X (φ i)).meanCurvature x‖ ^ 2 ∂(X (φ i)).area) ≤ δ_sl ^ 2 :=
        meanCurvature_ball_le_of_curvatureEnergy_lt (X (φ i)) (by linarith) hδ_sl.1.le
          (hcurv_i.trans_le (ENNReal.ofReal_le_ofReal hε_sl))
      have hcurv_in : (∫ x in (X (φ i)).position ⁻¹' ball p a,
          ‖(X (φ i)).meanCurvature x‖ ^ 2 ∂(X (φ i)).area) ≤ δ_in ^ 2 :=
        meanCurvature_ball_le_of_curvatureEnergy_lt (X (φ i)) (by linarith) hδ_in.1.le
          (hcurv_i.trans_le (ENNReal.ofReal_le_ofReal hε_in))
      have hcard_eq : Nat.card (ConnectedComponents ↥((X (φ i)).position ⁻¹'
          closedBall p (r (ψ i)))) = m := hrcut.2.2.1.2.2.2.1
      let _ : Finite (ConnectedComponents ↥((X (φ i)).position ⁻¹'
          closedBall p (r (ψ i)))) := hrcut.2.2.1.2.1
      have hmass_l := component_mass_bounds hcard_eq ha hr_gt hδ_sl hlo hhi
        hup_i hcurv_sl hcov_sl (e l)
      have hemb := interior_part (S := X (φ i)) (p := p) (R := a) (r := r (ψ i)) (δ := δ_in)
        (b := Real.pi * (1 + η_H)) (e l) ha hr_gt hδ_in.1 hδ_in.2 hinner
        (by nlinarith [Real.pi_pos]) hmass_l.2.le hcurv_in
      rw [heq]
      exact hemb.2 z hz s hs
    have hconv_mass : VagueMeasureTendsto
        (fun i ↦ surfaceVarifoldMass ((X (φ i)).partVarifold (A (ψ i) l))) atTop
        (surfaceVarifoldMass (V l)) := (hV_conv l).surfaceVarifoldMass
    have hle_enn : ∀ i : ℕ,
        surfaceVarifoldMass ((X (φ i)).partVarifold (A (ψ i) l)) (ball z s) ≤
          ENNReal.ofReal (Real.pi * (1 + η_H) * s ^ 2) := by
      intro i
      rw [mass_part _ _ isOpen_ball.measurableSet]
      have hfin : (X (φ i)).area (A (ψ i) l ∩ (X (φ i)).position ⁻¹' ball z s) ≠ ⊤ := by
        let _ := (X (φ i)).isFiniteMeasureOnCompacts_varifold
        have h1 : (X (φ i)).area (A (ψ i) l ∩ (X (φ i)).position ⁻¹' ball z s) ≤
            surfaceVarifoldMass (X (φ i)).varifold (closedBall z s) := by
          rw [(X (φ i)).surfaceVarifoldMass_eq,
            Measure.map_apply (X (φ i)).proper.continuous.measurable isClosed_closedBall.measurableSet]
          exact measure_mono (inter_subset_right.trans (preimage_mono ball_subset_closedBall))
        exact ne_top_of_le_ne_top
          ((isFiniteMeasureOnCompacts_surfaceVarifoldMass (X (φ i)).varifold).lt_top_of_isCompact
            (isCompact_closedBall z s)).ne h1
      rw [← ENNReal.ofReal_toReal hfin]
      exact ENNReal.ofReal_le_ofReal (hbound_i i).le
    let _ : (V l).Regular := hV_reg l
    let _ : IsFiniteMeasureOnCompacts (surfaceVarifoldMass (V l)) :=
      isFiniteMeasureOnCompacts_surfaceVarifoldMass (V l)
    have hmu := measure_open_le_of_vague_tendsto hconv_mass isOpen_ball (Eventually.of_forall hle_enn)
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmu
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  · let _ : (V l).Regular := hV_reg l
    let _ : IsFiniteMeasureOnCompacts (V l) := inferInstance
    obtain ⟨ρ_z, hρ_z, hball_z⟩ := Metric.isOpen_iff.mp isOpen_ball z hz_ball
    have hw_z : IsWeakStaticSurfaceShrinkerOn (V l) (ball z ρ_z) :=
      ⟨(hweak l).1, fun Y hY hYc hYsub ↦ (hweak l).2 Y hY hYc (hYsub.trans hball_z)⟩
    obtain ⟨θ_z, _, hθ_lim⟩ := exists_finite_local_areaDensity hρ_z hw_z
    obtain ⟨d_W, hd_W⟩ := hW_den z (hloc_sum.support_subset l hz_supp) hz_ball
    have hlow_ev := IsComponentLabeling.lower_density
      (X := X ∘ φ) (t := r ∘ ψ) (A := A ∘ ψ)
      (fun i ↦ hA (ψ i)) (hτs.comp hχ.tendsto_atTop)
      (hV.comp hφ.tendsto_atTop)
      (fun R hR ↦ (hDef R hR).comp hφ.tendsto_atTop)
      l (hV_conv l) (hball_sub hz_ball) hz_supp hd_W
    have hθ_ge : 1 ≤ θ_z := by
      by_contra hlt
      push Not at hlt
      let u : ℝ := (θ_z + 1) / 2
      have hu_lt : u < 1 := by dsimp only [u]; linarith
      have hθ_lt : θ_z < u := by dsimp only [u]; linarith
      have h1 := hlow_ev u hu_lt
      have h2 := hθ_lim.eventually (gt_mem_nhds hθ_lt)
      obtain ⟨s, hs1, hs2⟩ := (h1.and h2).exists
      linarith
    refine ⟨Real.pi * θ_z, by nlinarith [Real.pi_pos], ?_⟩
    have hmul : Tendsto (fun s : ℝ ↦
        Real.pi * ((surfaceVarifoldMass (V l)).real (ball z s) / (Real.pi * s ^ 2)))
        (𝓝[>] 0) (𝓝 (Real.pi * θ_z)) := hθ_lim.const_mul Real.pi
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s _
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]

omit [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace Plane M]
    [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M] in
/-- Dimension-free normal approximation from `SurfaceHeight.height_estimate_on` and
`orthogonal_of_height_holder_bound`: if `V` is a weak static shrinker on `U₀` satisfying
the `Disk` hypotheses around `x'` and lies within height `b * r` (`b = 1 / 512`) of a
2-plane `L_star`, then every unit normal `v ∈ L_starᗮ` is within `1 / 8` of `L_tanᗮ`. -/
theorem exists_unit_normal_dist_le_of_height_flat
    {V : Measure (SurfaceVarifoldPoint E)} {U₀ : Set E}
    {L_star L_tan : Submodule ℝ E}
    {x' : E} {r H δ_h : ℝ}
    (hV : IsWeakStaticSurfaceShrinkerOn V U₀)
    (h0 : SurfaceHeight.Disk V (Real.pi / 3) δ_h H x' r)
    (hSub : closedBall x' r ⊆ U₀)
    (hw : ∀ z ∈ (surfaceVarifoldMass V).support, z ∈ ball x' r →
      SurfaceHeight.Disk V (Real.pi / 3) δ_h H z r)
    (hδ : δ_h ≤ (1 / 8192 : ℝ) ^ 3 / 32)
    (hdr : H * r ≤ (1 / 8192 : ℝ) ^ 3 * (1 / 512 : ℝ) / 32)
    (hflat : ∀ z ∈ (surfaceVarifoldMass V).support, z ∈ ball x' r →
      ‖L_starᗮ.starProjection (z - x')‖ ≤ (1 / 512 : ℝ) * r)
    (hcone : ∀ u ∈ L_tan, ∃ (x : ℕ → E) (t : ℕ → ℝ),
      (∀ n, x n ∈ (surfaceVarifoldMass V).support) ∧ (∀ n, 0 < t n) ∧
      Tendsto t atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (t n)⁻¹ • (x n - x')) atTop (𝓝 u)) :
    ∀ v ∈ L_starᗮ, ‖v‖ = 1 → ∃ w ∈ L_tanᗮ, ‖v - w‖ ≤ 1 / 8 := by
  intro v hv hvn
  have hinner_flat : ∀ z ∈ (surfaceVarifoldMass V).support, z ∈ ball x' r →
      |⟪v, z - x'⟫_ℝ| ≤ (1 / 512 : ℝ) * r := by
    intro z hz hzb
    have hsp : z - x' = L_star.starProjection (z - x') + L_starᗮ.starProjection (z - x') :=
      (L_star.starProjection_add_starProjection_orthogonal (z - x')).symm
    have hzero : ⟪v, L_star.starProjection (z - x')⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact hv _ (L_star.orthogonalProjectionOnto (z - x')).property
    rw [hsp, inner_add_right, hzero, zero_add]
    calc |⟪v, L_starᗮ.starProjection (z - x')⟫_ℝ|
        ≤ ‖v‖ * ‖L_starᗮ.starProjection (z - x')‖ := abs_real_inner_le_norm _ _
      _ = ‖L_starᗮ.starProjection (z - x')‖ := by rw [hvn, one_mul]
      _ ≤ (1 / 512 : ℝ) * r := hflat z hz hzb
  obtain ⟨w, hw_dist, hw_bound⟩ :=
    SurfaceHeight.height_estimate_on hV h0 hSub hw
      (s := 1 / 8192) (b := 1 / 512) (by norm_num) le_rfl hδ (by norm_num) (by norm_num) hdr
      hvn.le hinner_flat
  have hw_orth : w ∈ L_tanᗮ := by
    intro u hu
    rw [real_inner_comm]
    exact orthogonal_of_height_holder_bound (half_pos h0.radius)
      (fun x hx ↦ hw_bound x hx.1 hx.2) (hcone u hu)
  exact ⟨w, hw_orth, by linarith⟩

/-! ## Section 2: Radial-Square Regularity at Concentration Points -/

set_option maxHeartbeats 800000 in
/-- **Radial-square regularity near isolated concentration points**:
Given a blowup atlas `D`, a concentration point `q ∈ Q` isolated in `ball q (2 * r_iso)`,
and a single-plane flatness oracle on local unit-density weak-shrinker components of
`W` near `q`, there exists `r_reg ∈ (0, r_iso)` such that `atlasRadialSq D.atlas q` has
nonvanishing differential everywhere on `ball q (2 * r_reg) \ {q}`.

Note: every single analytic step — subsequence extraction, `u_n → u_∞`,
`exists_integral_spatial_tangent_of_blowup`, `exists_ball_mass_of_plane_sum_inter`,
`tendsto_measure_punctured_ball_zero`, `exists_macro_unit_components_weak`,
`mem_closure_interior_of_finite_closed_cover`, `exists_secant_sequence_of_mem_interior`,
`exists_unit_normal_dist_le_of_height_flat`, and `false_of_normal_approx_and_radial_orthogonal`
— is proved unconditionally in arbitrary finite ambient dimension `E`. -/
public theorem exists_radialSq_regular_radius_at_concentration_point.{uM, uE}
    {M : Type uM} {E : Type uE} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : ℝ × M → E} {μ : ℝ → Measure M} {ν : ℝ → Measure E} {y_bu : E} {T : ℝ}
    {m_bu : ℝ → Measure E} {k_seq t_seq : ℕ → ℝ}
    {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {A_tan : Set E} {θ : E → ℝ} {τ_tan : A_tan → SurfacePlane E}
    {P_tan : ℝ → E → SurfacePlane E} {d C : ℝ} {B_fn : ℝ → ℝ}
    {Q : Set E} {ε : ℝ}
    (h : HasIntegralGaussianBlowup m_bu y_bu T ν W A_tan θ τ_tan P_tan d)
    (hsel : HasGaussianBlowupSelection F μ y_bu T k_seq t_seq S W (ν (-1)) Λ C B_fn)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B_fn)
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    {q : E} (hq : q ∈ Q) {r_iso : ℝ} (hr_iso : 0 < r_iso)
    (_hiso_ball : ball q (2 * r_iso) ∩ Q = {q})
    (hflat_at : ∀ {x_seq : ℕ → E} {r_seq : ℕ → ℝ} {u_inf : E}
      {C_W : Measure (SurfaceVarifoldPoint E)} {F_pl : Finset (SurfacePlane E)}
      {n_Q : SurfacePlane E → ℕ} {a₀ δ_in : ℝ}
      {V_seq : ℕ → Measure (SurfaceVarifoldPoint E)},
      (∀ n, 0 < r_seq n) →
      Tendsto r_seq atTop (𝓝 0) →
      u_inf ∈ sphere (0 : E) 1 →
      Tendsto (fun n ↦ (r_seq n)⁻¹ • (x_seq n - q)) atTop (𝓝 u_inf) →
      VagueMeasureTendsto (fun n ↦ parabolicSurfaceVarifoldRescale q (r_seq n) W) atTop C_W →
      C_W = ∑ P ∈ F_pl, (n_Q P : ℝ≥0∞) • P.markedArea →
      a₀ ∈ Ioo (0 : ℝ) (1 / 16) →
      δ_in ∈ Ioo (0 : ℝ) (1 / 2) →
      (∀ n, IsWeakStaticSurfaceShrinkerOn (V_seq n)
        (ball (q + r_seq n • u_inf) (a₀ * r_seq n * δ_in))) →
      (∀ n, V_seq n ≤ W) →
      (∀ n, x_seq n ∈ (surfaceVarifoldMass (V_seq n)).support) →
      (∀ n, ∀ z ∈ closedBall (q + r_seq n • u_inf) (a₀ * r_seq n * δ_in),
        ∀ s ∈ Ioc (0 : ℝ) (a₀ * r_seq n * δ_in),
          (surfaceVarifoldMass (V_seq n)).real (ball z s) ≤
            Real.pi * (1 + (1 / 8192 : ℝ) ^ 3 / 128) * s ^ 2) →
      ∃ (L_star : Submodule ℝ E), Module.finrank ℝ L_star = 2 ∧ u_inf ∈ L_star ∧
        ∀ᶠ n in atTop,
          ∀ z ∈ (surfaceVarifoldMass (V_seq n)).support,
            z ∈ ball (x_seq n) (a₀ * r_seq n * δ_in / 4) →
            ‖L_starᗮ.starProjection (z - x_seq n)‖ ≤
              (1 / 512 : ℝ) * (a₀ * r_seq n * δ_in / 4)) :
    ∃ r_reg ∈ Ioo (0 : ℝ) r_iso,
      ∀ y : D.atlas.manifold,
        D.atlas.immersion y ∈ ball q (2 * r_reg) \ {q} →
        letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
        mfderiv IC 𝓘(ℝ) (atlasRadialSq D.atlas q) y ≠ 0 := by
  classical
  let _ : W.Regular := h.2.1
  let _ : IsFiniteMeasureOnCompacts W := inferInstance
  let _ : IsFiniteMeasureOnCompacts (surfaceVarifoldMass W) :=
    isFiniteMeasureOnCompacts_surfaceVarifoldMass W
  have hW_nu : surfaceVarifoldMass W = ν (-1) := h.2.2.2.1
  have hInt : HasIntegralPlaneTangents W θ := h.2.2.2.2.2.2.1
  have hW_sh : IsWeakStaticSurfaceShrinker W := h.2.2.1
  have hV_orig : VagueMeasureTendsto (fun i ↦ (S i).varifold) atTop W := hsel.1.2.2.2.2.1
  have hΛ_orig : VagueMeasureTendsto (fun i ↦ (S i).curvatureEnergyMeasure) atTop Λ :=
    hsel.1.2.2.2.2.2.2.1
  have hV_diag : VagueMeasureTendsto (fun k ↦ (S (D.diag k)).varifold) atTop W :=
    hV_orig.comp D.strictMono_diag.tendsto_atTop
  have hΛ_diag : VagueMeasureTendsto (fun k ↦ (S (D.diag k)).curvatureEnergyMeasure) atTop Λ :=
    hΛ_orig.comp D.strictMono_diag.tendsto_atTop
  have hSmooth_diag : ∀ k, ContMDiff IP 𝓘(ℝ, E) ∞ (S (D.diag k)).position :=
    fun k ↦ (hsel.1.2.2.2.1 (D.diag k)).2.2.2.2.1
  have h3_orig : ∀ i j, ContDiffOn ℝ 3 ((S i).position ∘ (S i).inverse j) ((S i).charts j).target :=
    fun i ↦ (hsel.1.2.2.2.1 i).2.2.2.2.2.1
  have hDef_diag : ∀ R, 0 < R → Tendsto (fun k ↦ (S (D.diag k)).defectEnergy 1 R) atTop (𝓝 0) :=
    fun R hR ↦ (hsel.1.unit_defect R hR).comp D.strictMono_diag.tendsto_atTop
  by_contra hnot
  push Not at hnot
  -- Step 1: Extract a sequence of critical points `y_n` with `x_n → q`, `x_n ≠ q`.
  have hbad : ∀ n : ℕ, ∃ y : D.atlas.manifold,
      D.atlas.immersion y ∈ ball q (2 * min (r_iso / 2) (1 / (2 * ((n : ℝ) + 1)))) \ {q} ∧
      letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
      mfderiv IC 𝓘(ℝ) (atlasRadialSq D.atlas q) y = 0 := by
    intro n
    have hrn_mem : min (r_iso / 2) (1 / (2 * ((n : ℝ) + 1))) ∈ Ioo (0 : ℝ) r_iso :=
      ⟨lt_min (by linarith) (by positivity), (min_le_left _ _).trans_lt (by linarith)⟩
    exact hnot _ hrn_mem
  choose y₀ hy₀_mem hy₀_crit using hbad
  let x₀ (n : ℕ) : E := D.atlas.immersion (y₀ n)
  let r₀ (n : ℕ) : ℝ := ‖x₀ n - q‖
  have hr₀_pos : ∀ n, 0 < r₀ n := fun n ↦ norm_pos_iff.mpr (sub_ne_zero.mpr (hy₀_mem n).2)
  have hr₀_zero : Tendsto r₀ atTop (𝓝 0) := by
    refine squeeze_zero (g := fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) (fun n ↦ (hr₀_pos n).le)
      (fun n ↦ ?_) ?_
    · have hb := mem_ball.mp (hy₀_mem n).1
      rw [dist_eq_norm] at hb
      have hle : 2 * min (r_iso / 2) (1 / (2 * ((n : ℝ) + 1))) ≤ 1 / ((n : ℝ) + 1) := by
        have := min_le_right (r_iso / 2) (1 / (2 * ((n : ℝ) + 1)))
        have heq : 2 * (1 / (2 * ((n : ℝ) + 1))) = 1 / ((n : ℝ) + 1) := by field_simp
        linarith
      exact hb.le.trans hle
    · simpa [Function.comp_def] using
        (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
  -- Step 2: Subsequence with unit directions `u_n → u_∞ ∈ sphere 0 1`.
  let u₀ (n : ℕ) : E := (r₀ n)⁻¹ • (x₀ n - q)
  have hu₀_mem : ∀ n, u₀ n ∈ sphere (0 : E) 1 := by
    intro n
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hr₀_pos n).le),
      inv_mul_cancel₀ (hr₀_pos n).ne']
  obtain ⟨u_inf, hu_inf_sph, φ₁, hφ₁, hφ₁_u⟩ :=
    (isCompact_sphere (0 : E) 1).tendsto_subseq hu₀_mem
  have hu_inf_norm : ‖u_inf‖ = 1 := mem_sphere_zero_iff_norm.mp hu_inf_sph
  -- Step 3: Blow up `W` around `q` along `r₀ ∘ φ₁` to get an integral plane sum `C_W`.
  have hq_supp : q ∈ (surfaceVarifoldMass W).support := by
    rw [hW_nu]; exact hQ.2.2.1 hq
  obtain ⟨φ₂, C_W, hφ₂, hCW_reg, _hCW_ne, hCW_conv, hCW_sum⟩ :=
    exists_integral_spatial_tangent_of_blowup S h3_orig hV_orig hΛ_orig hW_sh hInt hq_supp
      (r₀ ∘ φ₁) (fun n ↦ hr₀_pos (φ₁ n)) (hr₀_zero.comp hφ₁.tendsto_atTop)
  let φ := φ₁ ∘ φ₂
  have hφ : StrictMono φ := hφ₁.comp hφ₂
  let y (n : ℕ) := y₀ (φ n)
  let x (n : ℕ) := x₀ (φ n)
  let r (n : ℕ) := r₀ (φ n)
  let u (n : ℕ) := u₀ (φ n)
  have hr_pos : ∀ n, 0 < r n := fun n ↦ hr₀_pos (φ n)
  have hr_zero : Tendsto r atTop (𝓝 0) := hr₀_zero.comp hφ.tendsto_atTop
  have hu_tend : Tendsto u atTop (𝓝 u_inf) := hφ₁_u.comp hφ₂.tendsto_atTop
  have hu_norm : ∀ n, ‖u n‖ = 1 := fun n ↦ mem_sphere_zero_iff_norm.mp (hu₀_mem (φ n))
  -- Step 4: Show `u_inf ∈ (surfaceVarifoldMass C_W).support` and get macro ball masses on `C_W`.
  let _ : C_W.Regular := hCW_reg
  let _ : IsFiniteMeasureOnCompacts (surfaceVarifoldMass C_W) :=
    isFiniteMeasureOnCompacts_surfaceVarifoldMass C_W
  let _ (n : ℕ) : IsFiniteMeasureOnCompacts
      (surfaceVarifoldMass (parabolicSurfaceVarifoldRescale q (r n) W)) := by
    let _ := isFiniteMeasureOnCompacts_parabolicSurfaceVarifoldRescale q (hr_pos n) W
    exact isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  have hu_supp : u_inf ∈ (surfaceVarifoldMass C_W).support := by
    rw [Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨s, hs_pos, hs_sub⟩ := Metric.mem_nhds_iff.mp hU
    let s₁ : ℝ := min s (1 / 2) / 2
    have hs₁_pos : 0 < s₁ := by dsimp only [s₁]; positivity
    have hs₁_lt_s : s₁ < s := by
      dsimp only [s₁]
      have : min s (1 / 2) ≤ s := min_le_left _ _
      linarith
    have hs₁_le : s₁ ≤ 1 / 4 := by
      dsimp only [s₁]
      have : min s (1 / 2) ≤ 1 / 2 := min_le_right _ _
      linarith
    have hlow_ev : ∀ᶠ n in atTop,
        ENNReal.ofReal ((Real.pi / 4) * (s₁ / 2) ^ 2) ≤
          surfaceVarifoldMass (parabolicSurfaceVarifoldRescale q (r n) W)
            (closedBall u_inf s₁) := by
      have hdist_ev := hu_tend.eventually (Metric.ball_mem_nhds u_inf (half_pos hs₁_pos))
      have hr_ev := hr_zero.eventually (gt_mem_nhds (show 0 < min 1 (2 / ((‖q‖ + 2) * s₁)) by
        positivity))
      filter_upwards [hdist_ev, hr_ev] with n hdn hrn
      have hrn_lt1 : r n < 1 := lt_of_lt_of_le hrn (min_le_left _ _)
      have hrn_lt2 : r n < 2 / ((‖q‖ + 2) * s₁) := lt_of_lt_of_le hrn (min_le_right _ _)
      have hx_supp : x n ∈ (surfaceVarifoldMass W).support := by
        rw [hW_nu]
        have hx_in : x n ∈ (ν (-1)).support \ Q := by
          rw [← D.range_eq]; exact ⟨y n, rfl⟩
        exact hx_in.1
      obtain ⟨⟨m_x, hm_x_pos, hθx⟩, hden_x, _⟩ := hInt (x n) hx_supp
      have hball_sub : ball (x n) (r n * (s₁ / 2)) ⊆ closedBall (q + r n • u_inf) (r n * s₁) := by
        intro z hz
        rw [mem_ball, dist_eq_norm] at hz
        rw [mem_closedBall, dist_eq_norm]
        have hxn_eq : x n - (q + r n • u_inf) = r n • (u n - u_inf) := by
          dsimp only [u, u₀]
          rw [smul_sub, smul_inv_smul₀ (hr_pos n).ne']; abel
        calc ‖z - (q + r n • u_inf)‖
            = ‖(z - x n) + (x n - (q + r n • u_inf))‖ := by congr 1; abel
          _ ≤ ‖z - x n‖ + ‖x n - (q + r n • u_inf)‖ := norm_add_le _ _
          _ ≤ r n * (s₁ / 2) + r n * ‖u n - u_inf‖ := by
              gcongr; rw [hxn_eq, norm_smul, Real.norm_of_nonneg (hr_pos n).le]
          _ ≤ r n * (s₁ / 2) + r n * (s₁ / 2) := by
              gcongr; have := (mem_ball.mp hdn).le; rwa [dist_eq_norm] at this
          _ = r n * s₁ := by ring
      have hrad_lt1 : r n * (s₁ / 2) < 1 := by nlinarith [hr_pos n, hs₁_pos, hs₁_le, hrn_lt1]
      have hlim_low : Tendsto (fun t : ℝ ↦
          Real.exp (((‖x n‖ + 1) / 2) * t) *
            ((surfaceVarifoldMass W).real (ball (x n) t) / (Real.pi * t ^ 2)))
          (𝓝[>] 0) (𝓝 (θ (x n))) := by
        have h1 : Tendsto (fun t : ℝ ↦ Real.exp (((‖x n‖ + 1) / 2) * t)) (𝓝[>] 0) (𝓝 1) := by
          have hc : Continuous (fun t : ℝ ↦ Real.exp (((‖x n‖ + 1) / 2) * t)) := by fun_prop
          simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        simpa using h1.mul hden_x
      have hge_rat : θ (x n) ≤
          Real.exp (((‖x n‖ + 1) / 2) * (r n * (s₁ / 2))) *
            ((surfaceVarifoldMass W).real (ball (x n) (r n * (s₁ / 2))) /
              (Real.pi * (r n * (s₁ / 2)) ^ 2)) := by
        have hev_t := Ioo_mem_nhdsGT (mul_pos (hr_pos n) (half_pos hs₁_pos))
        have hle_ev : ∀ᶠ t in 𝓝[>] 0,
            Real.exp (((‖x n‖ + 1) / 2) * t) *
              ((surfaceVarifoldMass W).real (ball (x n) t) / (Real.pi * t ^ 2)) ≤
            Real.exp (((‖x n‖ + 1) / 2) * (r n * (s₁ / 2))) *
              ((surfaceVarifoldMass W).real (ball (x n) (r n * (s₁ / 2))) /
                (Real.pi * (r n * (s₁ / 2)) ^ 2)) := by
          filter_upwards [hev_t] with t ht
          exact hW_sh.corrected_ratio_mono (x n) ⟨ht.1, ht.2.trans hrad_lt1⟩
            ⟨mul_pos (hr_pos n) (half_pos hs₁_pos), hrad_lt1⟩ ht.2.le
        exact le_of_tendsto hlim_low hle_ev
      have hθ_ge : (1 : ℝ) ≤ θ (x n) := by rw [hθx]; exact_mod_cast hm_x_pos
      have hexp_le : Real.exp (((‖x n‖ + 1) / 2) * (r n * (s₁ / 2))) ≤ 4 := by
        have hxn_le : ‖x n‖ ≤ ‖q‖ + r n := by
          have := norm_add_le q (x n - q)
          simpa [r, r₀, x, x₀] using this
        have harg_le : ((‖x n‖ + 1) / 2) * (r n * (s₁ / 2)) ≤ 1 := by
          have h1 : r n * (s₁ / 2) ≤ 1 / (‖q‖ + 2) := by
            have := mul_lt_mul_of_pos_right hrn_lt2 (half_pos hs₁_pos)
            have hsimp : 2 / ((‖q‖ + 2) * s₁) * (s₁ / 2) = 1 / (‖q‖ + 2) := by field_simp
            linarith
          have h2 : (‖x n‖ + 1) / 2 ≤ ‖q‖ + 2 := by linarith [hrn_lt1, norm_nonneg q]
          have h4 : (‖x n‖ + 1) / 2 * (r n * (s₁ / 2)) ≤
              (‖q‖ + 2) * (1 / (‖q‖ + 2)) :=
            mul_le_mul h2 h1 (by positivity) (by positivity)
          have h5 : (‖q‖ + 2) * (1 / (‖q‖ + 2)) = 1 := by field_simp
          linarith
        exact (Real.exp_le_exp.mpr harg_le).trans (by
          have := Real.exp_one_lt_d9; linarith)
      have hreal_lb : (Real.pi / 4) * (r n * (s₁ / 2)) ^ 2 ≤
          (surfaceVarifoldMass W).real (ball (x n) (r n * (s₁ / 2))) := by
        have hpos_d : 0 < Real.pi * (r n * (s₁ / 2)) ^ 2 :=
          mul_pos Real.pi_pos (sq_pos_of_pos (mul_pos (hr_pos n) (half_pos hs₁_pos)))
        have h1 : 1 ≤ 4 * ((surfaceVarifoldMass W).real (ball (x n) (r n * (s₁ / 2))) /
            (Real.pi * (r n * (s₁ / 2)) ^ 2)) := by
          calc (1 : ℝ) ≤ θ (x n) := hθ_ge
            _ ≤ _ := hge_rat
            _ ≤ _ := mul_le_mul_of_nonneg_right hexp_le (by positivity)
        have h2 := mul_le_mul_of_nonneg_right h1 hpos_d.le
        have h3 : 4 * ((surfaceVarifoldMass W).real (ball (x n) (r n * (s₁ / 2))) /
            (Real.pi * (r n * (s₁ / 2)) ^ 2)) * (Real.pi * (r n * (s₁ / 2)) ^ 2) =
            4 * (surfaceVarifoldMass W).real (ball (x n) (r n * (s₁ / 2))) := by
          rw [mul_assoc, div_mul_cancel₀ _ hpos_d.ne']
        linarith
      have hfin_W : surfaceVarifoldMass W (ball (x n) (r n * (s₁ / 2))) ≠ ⊤ :=
        ((isFiniteMeasureOnCompacts_surfaceVarifoldMass W).lt_top_of_isCompact
          (isCompact_closedBall (x n) (r n * (s₁ / 2)))).trans_le'
          (measure_mono ball_subset_closedBall) |>.ne
      rw [surfaceVarifoldMass_parabolicSurfaceVarifoldRescale_closedBall q u_inf (hr_pos n)]
      have hmul_eq : (r n)⁻¹ ^ 2 * ((Real.pi / 4) * (r n * (s₁ / 2)) ^ 2) =
          (Real.pi / 4) * (s₁ / 2) ^ 2 := by field_simp [(hr_pos n).ne']
      calc ENNReal.ofReal ((Real.pi / 4) * (s₁ / 2) ^ 2)
          = ENNReal.ofReal ((r n)⁻¹ ^ 2) *
              ENNReal.ofReal ((Real.pi / 4) * (r n * (s₁ / 2)) ^ 2) := by
            rw [← ENNReal.ofReal_mul (by positivity), hmul_eq]
        _ ≤ ENNReal.ofReal ((r n)⁻¹ ^ 2) *
              surfaceVarifoldMass W (ball (x n) (r n * (s₁ / 2))) := by
            gcongr
            rw [← ENNReal.ofReal_toReal hfin_W]
            exact ENNReal.ofReal_le_ofReal hreal_lb
        _ ≤ ENNReal.ofReal ((r n)⁻¹ ^ 2) *
              surfaceVarifoldMass W (closedBall (q + r n • u_inf) (r n * s₁)) := by
            gcongr
    have hge_CW : ENNReal.ofReal ((Real.pi / 4) * (s₁ / 2) ^ 2) ≤
        surfaceVarifoldMass C_W (closedBall u_inf s₁) := by
      have hCW_m_surf : VagueMeasureTendsto
          (fun n ↦ surfaceVarifoldMass (parabolicSurfaceVarifoldRescale q (r n) W)) atTop
          (surfaceVarifoldMass C_W) := hCW_conv.surfaceVarifoldMass
      exact measure_compact_ge_of_vague_tendsto_frequently hCW_m_surf
        (isCompact_closedBall u_inf s₁) hlow_ev.frequently
    have hpos_m : 0 < surfaceVarifoldMass C_W (closedBall u_inf s₁) :=
      (ENNReal.ofReal_pos.mpr (by positivity)).trans_le hge_CW
    have hsub_U : closedBall u_inf s₁ ⊆ U := fun z hz ↦
      hs_sub (mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hz) hs₁_lt_s))
    exact hpos_m.trans_le (measure_mono hsub_U)
  -- Step 5: Macro ball masses of `C_W` at `u_inf`.
  obtain ⟨F_pl, n_Q, _, hCW_eq, _⟩ := hCW_sum
  have hball_mass := exists_ball_mass_of_plane_sum_inter (F := F_pl) (n_Q := n_Q) (x₀ := u_inf)
  obtain ⟨a₀, ha₀, ha₀_mass⟩ := hball_mass
  let F₀ := F_pl.filter (fun P ↦ P.val u_inf = u_inf)
  let m_u := ∑ P ∈ F₀, n_Q P
  have hm_u_pos : 0 < m_u := by
    by_contra h0
    have hm0 : m_u = 0 := Nat.eq_zero_of_not_pos h0
    have hzero := ha₀_mass a₀ ⟨ha₀.1, by linarith [ha₀.1]⟩
    change surfaceVarifoldMass (∑ P ∈ F_pl, (n_Q P : ℝ≥0∞) • P.markedArea) (ball u_inf a₀) =
      ENNReal.ofReal ((m_u : ℝ) * Real.pi * a₀ ^ 2) at hzero
    rw [← hCW_eq, hm0] at hzero
    simp only [Nat.cast_zero, zero_mul, ENNReal.ofReal_zero] at hzero
    have hpos := (Measure.mem_support_iff_forall u_inf).mp hu_supp (ball u_inf a₀)
      (Metric.ball_mem_nhds u_inf ha₀.1)
    exact hpos.ne' hzero
  -- Step 6: Macro parameters and eventually applying `exists_macro_unit_components_weak`.
  let η_H : ℝ := (1 / 8192 : ℝ) ^ 3 / 128
  have hη_pos : 0 < η_H := by positivity
  have hη_le : η_H ≤ 1 := by dsimp only [η_H]; norm_num
  obtain ⟨δ_sl, δ_in, ε_thr, hδ_sl, hδ_in, hε_pos, hε_cut, hε_sl, hε_in, hlo, hhi, hinner⟩ :=
    exists_macro_thresholds m_u hη_pos
  have hΛ_fin : Λ (ball q r_iso) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono ball_subset_closedBall)
      (isCompact_closedBall q r_iso).measure_lt_top).ne
  have hΛ_zero := tendsto_measure_punctured_ball_zero hr_iso hΛ_fin hr_pos hr_zero
  let p (n : ℕ) : E := q + r n • u_inf
  let a (n : ℕ) : ℝ := a₀ * r n
  have hCW_m : VagueMeasureTendsto
      (fun n ↦ surfaceVarifoldMass (parabolicSurfaceVarifoldRescale q (r n) W)) atTop
      (surfaceVarifoldMass C_W) := hCW_conv.surfaceVarifoldMass
  have hev_curv : ∀ᶠ n in atTop, ∀ᶠ k in atTop,
      (S (D.diag k)).curvatureEnergyMeasure (closedBall (p n) (2 * a n)) <
        ENNReal.ofReal ε_thr := by
    let _ (k : ℕ) : IsFiniteMeasureOnCompacts (S (D.diag k)).curvatureEnergyMeasure :=
      (S (D.diag k)).isFiniteMeasureOnCompacts_curvatureEnergyMeasure
    filter_upwards [hΛ_zero.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε_pos))] with n hn
    have hsub : closedBall (p n) (2 * a n) ⊆ ball q (2 * r n) \ {q} := by
      intro z hz
      rw [mem_closedBall, dist_eq_norm] at hz
      have h1 : ‖z - q‖ ≤ r n * (1 + 2 * a₀) := by
        calc ‖z - q‖ = ‖(z - p n) + r n • u_inf‖ := by dsimp only [p]; congr 1; abel
          _ ≤ ‖z - p n‖ + ‖r n • u_inf‖ := norm_add_le _ _
          _ ≤ 2 * a n + r n * 1 := by
              gcongr; rw [norm_smul, Real.norm_of_nonneg (hr_pos n).le, hu_inf_norm]
          _ = r n * (1 + 2 * a₀) := by dsimp only [a]; ring
      have h2 : 0 < ‖z - q‖ := by
        have h3 : r n * (1 - 2 * a₀) ≤ ‖z - q‖ := by
          have := norm_sub_norm_le (r n • u_inf) (p n - z)
          have heq : r n • u_inf - (p n - z) = z - q := by dsimp only [p]; abel
          rw [heq, norm_smul, Real.norm_of_nonneg (hr_pos n).le, hu_inf_norm, mul_one,
            norm_sub_rev] at this
          linarith [show 2 * a n = 2 * a₀ * r n by dsimp only [a]; ring]
        nlinarith [hr_pos n, ha₀.2]
      exact ⟨mem_ball.mpr (by rw [dist_eq_norm]; nlinarith [hr_pos n, ha₀.2]),
        sub_ne_zero.mp (norm_pos_iff.mp h2)⟩
    have hΛ_lt : Λ (closedBall (p n) (2 * a n)) < ENNReal.ofReal ε_thr :=
      (measure_mono hsub).trans_lt hn
    exact eventually_measure_compact_lt_of_vague_tendsto hΛ_diag
      (isCompact_closedBall (p n) (2 * a n)) hΛ_lt
  have ha₀_pos : 0 < a₀ := ha₀.1
  have hm_u_rpos : (0 : ℝ) < (m_u : ℝ) := by exact_mod_cast hm_u_pos
  have hev_U : ∀ᶠ n in atTop,
      surfaceVarifoldMass W (closedBall (p n) (2 * a n)) <
        ENNReal.ofReal (Real.pi * (4 * (m_u : ℝ) + 1 / 2) * (a n) ^ 2) := by
    let δU : ℝ := min (a₀ / 2) (a₀ / (16 * ((m_u : ℝ) + 1)))
    have hδU_pos : 0 < δU := lt_min (by positivity) (by positivity)
    have hlt_CW : surfaceVarifoldMass C_W (closedBall u_inf (2 * a₀)) <
        ENNReal.ofReal (Real.pi * (4 * (m_u : ℝ) + 1 / 2) * a₀ ^ 2) := by
      have hsub_u : closedBall u_inf (2 * a₀) ⊆ ball u_inf (2 * a₀ + δU) :=
        closedBall_subset_ball (by linarith)
      have hmass_u := ha₀_mass (2 * a₀ + δU)
        ⟨by positivity, by linarith [min_le_left (a₀ / 2) (a₀ / (16 * ((m_u : ℝ) + 1)))]⟩
      change surfaceVarifoldMass (∑ P ∈ F_pl, (n_Q P : ℝ≥0∞) • P.markedArea)
        (ball u_inf (2 * a₀ + δU)) =
        ENNReal.ofReal ((m_u : ℝ) * Real.pi * (2 * a₀ + δU) ^ 2) at hmass_u
      calc surfaceVarifoldMass C_W (closedBall u_inf (2 * a₀))
          ≤ surfaceVarifoldMass C_W (ball u_inf (2 * a₀ + δU)) := measure_mono hsub_u
        _ = ENNReal.ofReal ((m_u : ℝ) * Real.pi * (2 * a₀ + δU) ^ 2) := by
            rw [hCW_eq]; exact hmass_u
        _ < ENNReal.ofReal (Real.pi * (4 * (m_u : ℝ) + 1 / 2) * a₀ ^ 2) := by
            apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
            have h1 : δU ≤ a₀ / 2 := min_le_left _ _
            have h2 : δU ≤ a₀ / (16 * ((m_u : ℝ) + 1)) := min_le_right _ _
            have hsq : (2 * a₀ + δU) ^ 2 - 4 * a₀ ^ 2 ≤ 5 * a₀ * δU := by nlinarith
            have h3 : (m_u : ℝ) * (5 * a₀ * δU) < (1 / 2) * a₀ ^ 2 := by
              have h4 : (m_u : ℝ) * (5 * a₀ * (a₀ / (16 * ((m_u : ℝ) + 1)))) =
                  (5 * (m_u : ℝ) / (16 * ((m_u : ℝ) + 1))) * a₀ ^ 2 := by field_simp
              have h5 : 5 * (m_u : ℝ) / (16 * ((m_u : ℝ) + 1)) < 1 / 2 := by
                rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
              calc (m_u : ℝ) * (5 * a₀ * δU)
                  ≤ (m_u : ℝ) * (5 * a₀ * (a₀ / (16 * ((m_u : ℝ) + 1)))) := by gcongr
                _ = (5 * (m_u : ℝ) / (16 * ((m_u : ℝ) + 1))) * a₀ ^ 2 := h4
                _ < (1 / 2) * a₀ ^ 2 := mul_lt_mul_of_pos_right h5 (sq_pos_of_pos ha₀_pos)
            have h4 : (m_u : ℝ) * (2 * a₀ + δU) ^ 2 < (4 * (m_u : ℝ) + 1 / 2) * a₀ ^ 2 := by
              nlinarith [hsq, h3]
            calc (m_u : ℝ) * Real.pi * (2 * a₀ + δU) ^ 2
                = Real.pi * ((m_u : ℝ) * (2 * a₀ + δU) ^ 2) := by ring
              _ < Real.pi * ((4 * (m_u : ℝ) + 1 / 2) * a₀ ^ 2) :=
                  mul_lt_mul_of_pos_left h4 Real.pi_pos
              _ = Real.pi * (4 * (m_u : ℝ) + 1 / 2) * a₀ ^ 2 := by ring
    filter_upwards [eventually_measure_compact_lt_of_vague_tendsto hCW_m
      (isCompact_closedBall u_inf (2 * a₀)) hlt_CW] with n hn
    rw [surfaceVarifoldMass_parabolicSurfaceVarifoldRescale_closedBall q u_inf (hr_pos n)] at hn
    have hmul := ENNReal.mul_lt_mul_right
      (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (hr_pos n))).ne'
      ENNReal.ofReal_ne_top hn
    have hlhs : ENNReal.ofReal ((r n) ^ 2) * (ENNReal.ofReal ((r n)⁻¹ ^ 2) *
        surfaceVarifoldMass W (closedBall (q + r n • u_inf) (r n * (2 * a₀)))) =
        surfaceVarifoldMass W (closedBall (p n) (2 * a n)) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      have h1 : (r n) ^ 2 * (r n)⁻¹ ^ 2 = 1 := by field_simp [(hr_pos n).ne']
      rw [h1, ENNReal.ofReal_one, one_mul]
      congr 2; dsimp only [a]; ring
    have hrhs : ENNReal.ofReal ((r n) ^ 2) *
        ENNReal.ofReal (Real.pi * (4 * (m_u : ℝ) + 1 / 2) * a₀ ^ 2) =
        ENNReal.ofReal (Real.pi * (4 * (m_u : ℝ) + 1 / 2) * (a n) ^ 2) := by
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; dsimp only [a]; ring
    rwa [hlhs, hrhs] at hmul
  have hev_a : ∀ᶠ n in atTop,
      surfaceVarifoldMass W (closedBall (p n) (a n)) <
        ENNReal.ofReal ((Real.pi * (m_u : ℝ) + δ_sl) * (a n) ^ 2) := by
    let δr := min (a₀ / 2) (a₀ * δ_sl / (8 * Real.pi * ((m_u : ℝ) + 1)))
    have hδsl_pos : 0 < δ_sl := hδ_sl.1
    have hδr_pos : 0 < δr := lt_min (by positivity) (by positivity)
    have hlt_CW : surfaceVarifoldMass C_W (closedBall u_inf a₀) <
        ENNReal.ofReal ((Real.pi * (m_u : ℝ) + δ_sl) * a₀ ^ 2) := by
      have hmass_a := ha₀_mass (a₀ + δr)
        ⟨by positivity, by linarith [min_le_left (a₀ / 2) (a₀ * δ_sl / (8 * Real.pi * ((m_u : ℝ) + 1)))]⟩
      change surfaceVarifoldMass (∑ P ∈ F_pl, (n_Q P : ℝ≥0∞) • P.markedArea)
        (ball u_inf (a₀ + δr)) =
        ENNReal.ofReal ((m_u : ℝ) * Real.pi * (a₀ + δr) ^ 2) at hmass_a
      calc surfaceVarifoldMass C_W (closedBall u_inf a₀)
          ≤ surfaceVarifoldMass C_W (ball u_inf (a₀ + δr)) :=
            measure_mono (closedBall_subset_ball (by linarith))
        _ = ENNReal.ofReal ((m_u : ℝ) * Real.pi * (a₀ + δr) ^ 2) := by
            rw [hCW_eq]; exact hmass_a
        _ < ENNReal.ofReal ((Real.pi * (m_u : ℝ) + δ_sl) * a₀ ^ 2) := by
            apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
            have h1 : δr ≤ a₀ / 2 := min_le_left _ _
            have h2 : δr ≤ a₀ * δ_sl / (8 * Real.pi * ((m_u : ℝ) + 1)) := min_le_right _ _
            have hsq : (a₀ + δr) ^ 2 - a₀ ^ 2 ≤ 3 * a₀ * δr := by nlinarith
            have h3 : (m_u : ℝ) * Real.pi * (3 * a₀ * δr) < δ_sl * a₀ ^ 2 := by
              have h4 : (m_u : ℝ) * Real.pi * (3 * a₀ *
                  (a₀ * δ_sl / (8 * Real.pi * ((m_u : ℝ) + 1)))) =
                  (3 * (m_u : ℝ) / (8 * ((m_u : ℝ) + 1))) * (δ_sl * a₀ ^ 2) := by field_simp
              have h5 : 3 * (m_u : ℝ) / (8 * ((m_u : ℝ) + 1)) < 1 := by
                rw [div_lt_one (by positivity)]; linarith
              calc (m_u : ℝ) * Real.pi * (3 * a₀ * δr)
                  ≤ (m_u : ℝ) * Real.pi * (3 * a₀ *
                      (a₀ * δ_sl / (8 * Real.pi * ((m_u : ℝ) + 1)))) := by gcongr
                _ = (3 * (m_u : ℝ) / (8 * ((m_u : ℝ) + 1))) * (δ_sl * a₀ ^ 2) := h4
                _ < 1 * (δ_sl * a₀ ^ 2) :=
                    mul_lt_mul_of_pos_right h5 (mul_pos hδsl_pos (sq_pos_of_pos ha₀_pos))
                _ = δ_sl * a₀ ^ 2 := one_mul _
            have hpi_mul : (m_u : ℝ) * Real.pi * ((a₀ + δr) ^ 2 - a₀ ^ 2) ≤
                (m_u : ℝ) * Real.pi * (3 * a₀ * δr) :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
            linarith
    filter_upwards [eventually_measure_compact_lt_of_vague_tendsto hCW_m
      (isCompact_closedBall u_inf a₀) hlt_CW] with n hn
    rw [surfaceVarifoldMass_parabolicSurfaceVarifoldRescale_closedBall q u_inf (hr_pos n)] at hn
    have hmul := ENNReal.mul_lt_mul_right
      (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (hr_pos n))).ne'
      ENNReal.ofReal_ne_top hn
    have hlhs : ENNReal.ofReal ((r n) ^ 2) * (ENNReal.ofReal ((r n)⁻¹ ^ 2) *
        surfaceVarifoldMass W (closedBall (q + r n • u_inf) (r n * a₀))) =
        surfaceVarifoldMass W (closedBall (p n) (a n)) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      have h1 : (r n) ^ 2 * (r n)⁻¹ ^ 2 = 1 := by field_simp [(hr_pos n).ne']
      rw [h1, ENNReal.ofReal_one, one_mul]
      congr 2; dsimp only [a]; ring
    have hrhs : ENNReal.ofReal ((r n) ^ 2) *
        ENNReal.ofReal ((Real.pi * (m_u : ℝ) + δ_sl) * a₀ ^ 2) =
        ENNReal.ofReal ((Real.pi * (m_u : ℝ) + δ_sl) * (a n) ^ 2) := by
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; dsimp only [a]; ring
    rwa [hlhs, hrhs] at hmul
  have hev_sl : ∀ᶠ n in atTop,
      ENNReal.ofReal (Real.pi * ((m_u : ℝ) - 1 / 8) * (a n * δ_sl) ^ 2) <
        surfaceVarifoldMass W (ball (p n) (a n * δ_sl)) := by
    have hδsl_pos : 0 < δ_sl := hδ_sl.1
    have hgt_CW : ENNReal.ofReal (Real.pi * ((m_u : ℝ) - 1 / 8) * (a₀ * δ_sl) ^ 2) <
        surfaceVarifoldMass C_W (ball u_inf (a₀ * δ_sl)) := by
      have hmass_sl := ha₀_mass (a₀ * δ_sl)
        ⟨mul_pos ha₀_pos hδsl_pos, by nlinarith [ha₀_pos, hδ_sl.2]⟩
      change surfaceVarifoldMass (∑ P ∈ F_pl, (n_Q P : ℝ≥0∞) • P.markedArea)
        (ball u_inf (a₀ * δ_sl)) =
        ENNReal.ofReal ((m_u : ℝ) * Real.pi * (a₀ * δ_sl) ^ 2) at hmass_sl
      rw [hCW_eq, hmass_sl]
      apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      nlinarith [Real.pi_pos, sq_pos_of_pos (mul_pos ha₀_pos hδsl_pos)]
    filter_upwards [eventually_measure_open_gt_of_vague_tendsto' hCW_m isOpen_ball hgt_CW]
      with n hn
    rw [surfaceVarifoldMass_parabolicSurfaceVarifoldRescale_ball q u_inf (hr_pos n)] at hn
    have hmul := ENNReal.mul_lt_mul_right
      (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (hr_pos n))).ne'
      ENNReal.ofReal_ne_top hn
    have hlhs : ENNReal.ofReal ((r n) ^ 2) *
        ENNReal.ofReal (Real.pi * ((m_u : ℝ) - 1 / 8) * (a₀ * δ_sl) ^ 2) =
        ENNReal.ofReal (Real.pi * ((m_u : ℝ) - 1 / 8) * (a n * δ_sl) ^ 2) := by
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; dsimp only [a]; ring
    have hrhs : ENNReal.ofReal ((r n) ^ 2) * (ENNReal.ofReal ((r n)⁻¹ ^ 2) *
        surfaceVarifoldMass W (ball (q + r n • u_inf) (r n * (a₀ * δ_sl)))) =
        surfaceVarifoldMass W (ball (p n) (a n * δ_sl)) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      have h1 : (r n) ^ 2 * (r n)⁻¹ ^ 2 = 1 := by field_simp [(hr_pos n).ne']
      rw [h1, ENNReal.ofReal_one, one_mul]
      congr 2; dsimp only [a]; ring
    rwa [hlhs, hrhs] at hmul
  have hev_pt : ∀ k : Fin (64 * (m_u + 1) + 1), ∀ᶠ n in atTop,
      ENNReal.ofReal (Real.pi * ((m_u : ℝ) - 1 / 8) *
          (a n * (1 + (k : ℝ) / ((64 * (m_u + 1) : ℕ) : ℝ))) ^ 2) <
        surfaceVarifoldMass W (ball (p n) (a n * (1 + (k : ℝ) / ((64 * (m_u + 1) : ℕ) : ℝ)))) := by
    intro k
    let pt_k : ℝ := 1 + (k : ℝ) / ((64 * (m_u + 1) : ℕ) : ℝ)
    have hpt_pos : 0 < pt_k := by dsimp only [pt_k]; positivity
    have hpt_le2 : pt_k ≤ 2 := by
      dsimp only [pt_k]
      have hk : (k : ℝ) ≤ ((64 * (m_u + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.lt_succ_iff.mp k.isLt
      have : (k : ℝ) / ((64 * (m_u + 1) : ℕ) : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hk
      linarith
    have hgt_CW : ENNReal.ofReal (Real.pi * ((m_u : ℝ) - 1 / 8) * (a₀ * pt_k) ^ 2) <
        surfaceVarifoldMass C_W (ball u_inf (a₀ * pt_k)) := by
      rw [hCW_eq, ha₀_mass (a₀ * pt_k) ⟨mul_pos ha₀.1 hpt_pos, by nlinarith [ha₀.1]⟩]
      apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      nlinarith [Real.pi_pos, sq_pos_of_pos (mul_pos ha₀.1 hpt_pos)]
    filter_upwards [eventually_measure_open_gt_of_vague_tendsto' hCW_m isOpen_ball hgt_CW]
      with n hn
    rw [surfaceVarifoldMass_parabolicSurfaceVarifoldRescale_ball q u_inf (hr_pos n)] at hn
    have hmul := ENNReal.mul_lt_mul_right
      (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (hr_pos n))).ne'
      ENNReal.ofReal_ne_top hn
    have hlhs : ENNReal.ofReal ((r n) ^ 2) *
        ENNReal.ofReal (Real.pi * ((m_u : ℝ) - 1 / 8) * (a₀ * pt_k) ^ 2) =
        ENNReal.ofReal (Real.pi * ((m_u : ℝ) - 1 / 8) * (a n * pt_k) ^ 2) := by
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; dsimp only [a]; ring
    have hrhs : ENNReal.ofReal ((r n) ^ 2) * (ENNReal.ofReal ((r n)⁻¹ ^ 2) *
        surfaceVarifoldMass W (ball (q + r n • u_inf) (r n * (a₀ * pt_k)))) =
        surfaceVarifoldMass W (ball (p n) (a n * pt_k)) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      have h1 : (r n) ^ 2 * (r n)⁻¹ ^ 2 = 1 := by field_simp [(hr_pos n).ne']
      rw [h1, ENNReal.ofReal_one, one_mul]
      congr 2; dsimp only [a]; ring
    rwa [hlhs, hrhs] at hmul
  have hev_all : ∀ᶠ n in atTop,
      (∀ᶠ k in atTop, (S (D.diag k)).curvatureEnergyMeasure (closedBall (p n) (2 * a n)) <
        ENNReal.ofReal ε_thr) ∧
      surfaceVarifoldMass W (closedBall (p n) (2 * a n)) <
        ENNReal.ofReal (Real.pi * (4 * (m_u : ℝ) + 1 / 2) * (a n) ^ 2) ∧
      surfaceVarifoldMass W (closedBall (p n) (a n)) <
        ENNReal.ofReal ((Real.pi * (m_u : ℝ) + δ_sl) * (a n) ^ 2) ∧
      ENNReal.ofReal (Real.pi * ((m_u : ℝ) - 1 / 8) * (a n * δ_sl) ^ 2) <
        surfaceVarifoldMass W (ball (p n) (a n * δ_sl)) ∧
      (∀ k : Fin (64 * (m_u + 1) + 1),
        ENNReal.ofReal (Real.pi * ((m_u : ℝ) - 1 / 8) *
            (a n * (1 + (k : ℝ) / ((64 * (m_u + 1) : ℕ) : ℝ))) ^ 2) <
          surfaceVarifoldMass W (ball (p n) (a n * (1 + (k : ℝ) / ((64 * (m_u + 1) : ℕ) : ℝ))))) ∧
      x n ∈ ball (p n) (a n * δ_in / 4) := by
    have hev_x_in : ∀ᶠ n in atTop, x n ∈ ball (p n) (a n * δ_in / 4) := by
      have hδin_pos : 0 < δ_in := hδ_in.1
      filter_upwards [hu_tend.eventually (Metric.ball_mem_nhds u_inf
        (show 0 < a₀ * δ_in / 4 by positivity))] with n hn
      rw [dist_eq_norm] at hn
      rw [mem_ball, dist_eq_norm]
      have hxn_eq : x n - p n = r n • (u n - u_inf) := by
        dsimp only [p, u, u₀]; rw [smul_sub, smul_inv_smul₀ (hr_pos n).ne']; abel
      rw [hxn_eq, norm_smul, Real.norm_of_nonneg (hr_pos n).le]
      calc r n * ‖u n - u_inf‖ < r n * (a₀ * δ_in / 4) :=
            mul_lt_mul_of_pos_left hn (hr_pos n)
        _ = a n * δ_in / 4 := by dsimp only [a]; ring
    filter_upwards [hev_curv, hev_U, hev_a, hev_sl, eventually_all.mpr hev_pt, hev_x_in]
      with n h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨N₀, hN₀⟩ := hev_all.exists_forall_of_atTop
  -- Step 7: Apply `exists_macro_unit_components_weak` + finite closed cover on `D.atlas.G`.
  have hW_den_all : ∀ z ∈ (surfaceVarifoldMass W).support,
      ∃ d_z : ℝ, Tendsto (fun s : ℝ ↦ (surfaceVarifoldMass W).real (ball z s) / (Real.pi * s ^ 2))
        (𝓝[>] 0) (𝓝 d_z) := fun z hz ↦
    let ⟨_, hdz, _⟩ := hInt z hz
    ⟨θ z, hdz⟩
  have hcomp : ∀ n : ℕ, ∃ (V : Fin m_u → Measure (SurfaceVarifoldPoint E)),
      IsLocalComponentSum W V (ball (p (N₀ + n)) (a (N₀ + n) * δ_in)) ∧
      (∀ l, IsWeakStaticSurfaceShrinkerOn (V l) (ball (p (N₀ + n)) (a (N₀ + n) * δ_in))) ∧
      (∀ l, ∀ z ∈ closedBall (p (N₀ + n)) (a (N₀ + n) * δ_in),
        ∀ s ∈ Ioc (0 : ℝ) (a (N₀ + n) * δ_in),
          (surfaceVarifoldMass (V l)).real (ball z s) ≤ Real.pi * (1 + η_H) * s ^ 2) ∧
      ∀ l, ∀ z ∈ (surfaceVarifoldMass (V l)).support,
        z ∈ ball (p (N₀ + n)) (a (N₀ + n) * δ_in) →
          ∃ d_l : ℝ, Real.pi ≤ d_l ∧
            Tendsto (fun s : ℝ ↦ (surfaceVarifoldMass (V l)).real (ball z s) / s ^ 2)
              (𝓝[>] 0) (𝓝 d_l) := by
    intro n
    obtain ⟨h1, h2, h3, h4, h5, _⟩ := hN₀ (N₀ + n) (Nat.le_add_right N₀ n)
    exact exists_macro_unit_components_weak (X := fun k ↦ S (D.diag k)) (W := W)
      (mul_pos ha₀.1 (hr_pos (N₀ + n))) hm_u_pos hη_pos hη_le hδ_sl hδ_in hε_cut hε_sl hε_in
      hlo hhi hinner hSmooth_diag hV_diag hDef_diag h1 h2 h3 h4 h5
      (fun z hz _ ↦ hW_den_all z hz)
  choose V_arr hV_sum hV_weak hV_up hV_low using hcomp
  -- Pick a sheet label `l n` and nearby interior point `a' n` for each `n`.
  have hpick : ∀ n : ℕ, ∃ (l : Fin m_u) (x' : E) (L_tan : Submodule ℝ E),
      Module.finrank ℝ L_tan = 2 ∧
      x' ∈ (surfaceVarifoldMass (V_arr n l)).support ∧
      x' ∈ ball (p (N₀ + n)) (a (N₀ + n) * δ_in / 2) ∧
      ‖x' - x (N₀ + n)‖ < r (N₀ + n) * (1 / ((n : ℝ) + 1)) ∧
      ‖L_tan.starProjection (u (N₀ + n))‖ < 1 / 16 ∧
      ∀ v ∈ L_tan, ∃ (xs : ℕ → E) (ts : ℕ → ℝ),
        (∀ j, xs j ∈ (surfaceVarifoldMass (V_arr n l)).support) ∧ (∀ j, 0 < ts j) ∧
        Tendsto ts atTop (𝓝 0) ∧
        Tendsto (fun j ↦ (ts j)⁻¹ • (xs j - x')) atTop (𝓝 v) := by
    intro n
    let k_n := N₀ + n
    let y_n := y k_n
    let j_n := D.atlas.chosenIdx y_n
    let a_n : Plane := D.atlas.sheetChart j_n y_n
    have hy_src : y_n ∈ (D.atlas.sheetChart j_n).source := by
      let _ : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
      have hsrc := mem_chart_source ℂ y_n
      change y_n ∈ ((D.atlas.sheetChart j_n).trans
        complexToPlaneCLE.symm.toHomeomorph.toOpenPartialHomeomorph).source at hsrc
      rw [OpenPartialHomeomorph.trans_source] at hsrc
      exact hsrc.1
    have ha_n_V : a_n ∈ D.atlas.V j_n := by
      have := (D.atlas.sheetChart j_n).map_source hy_src
      rwa [D.atlas.sheetChart_target] at this
    have hGa_n : D.atlas.G j_n a_n = x k_n := by
      have hsymm : (D.atlas.sheetChart j_n).symm a_n = y_n :=
        (D.atlas.sheetChart j_n).left_inv hy_src
      rw [D.atlas.sheetChart_symm_apply j_n a_n ha_n_V] at hsymm
      calc D.atlas.G j_n a_n = D.atlas.immersion (D.atlas.ιMap j_n ⟨a_n, ha_n_V⟩) := rfl
        _ = D.atlas.immersion y_n := by rw [hsymm]
        _ = x k_n := rfl
    have hG_smooth : ContDiffOn ℝ ∞ (D.atlas.G j_n) (D.atlas.V j_n) := D.atlas.smooth j_n
    have hG_diff_at : ∀ z ∈ D.atlas.V j_n, DifferentiableAt ℝ (D.atlas.G j_n) z := fun z hz ↦
      ((hG_smooth.contDiffAt ((D.atlas.isOpen_V j_n).mem_nhds hz)).differentiableAt (by simp))
    have hG_cont_at : ContinuousAt (D.atlas.G j_n) a_n := (hG_diff_at a_n ha_n_V).continuousAt
    have hG_fderiv_cont : ContinuousAt (fderiv ℝ (D.atlas.G j_n)) a_n :=
      ((hG_smooth.contDiffAt ((D.atlas.isOpen_V j_n).mem_nhds ha_n_V)).fderiv_right
        (m := 1) (by simp)).continuousAt
    have hrad_orth : ∀ v : Plane, ⟪fderiv ℝ (D.atlas.G j_n) a_n v, u k_n⟫_ℝ = 0 := by
      intro v
      have h0 : ⟪fderiv ℝ (D.atlas.G j_n) a_n v, x k_n - q⟫_ℝ = 0 := by
        by_contra hne
        exact ((radial_sq_mfderiv_ne_zero_iff D.atlas q y_n).mpr ⟨v, hne⟩) (hy₀_crit (φ k_n))
      dsimp only [u, u₀]
      rw [real_inner_smul_right, h0, mul_zero]
    let R_n := a k_n * δ_in / 2
    have hR_n_pos : 0 < R_n := by dsimp only [R_n, a]; positivity [ha₀.1, hδ_in.1, hr_pos k_n]
    have hx_in_half : x k_n ∈ ball (p k_n) R_n :=
      ball_subset_ball (by dsimp only [R_n]; linarith [mul_pos (mul_pos ha₀.1 (hr_pos k_n)) hδ_in.1])
        (hN₀ k_n (Nat.le_add_right N₀ n)).2.2.2.2.2
    let U_dom : Set Plane := D.atlas.V j_n ∩ D.atlas.G j_n ⁻¹' ball (p k_n) R_n
    have hU_open : IsOpen U_dom :=
      isOpen_iff_mem_nhds.mpr fun z hz ↦
        Filter.inter_mem ((D.atlas.isOpen_V j_n).mem_nhds hz.1)
          ((hG_diff_at z hz.1).continuousAt.eventually (isOpen_ball.mem_nhds hz.2))
    have ha_n_U : a_n ∈ U_dom := ⟨ha_n_V, by
      change D.atlas.G j_n a_n ∈ ball (p k_n) R_n
      rwa [hGa_n]⟩
    have hU_cov : U_dom ⊆ ⋃ l : Fin m_u,
        closure (D.atlas.G j_n ⁻¹' (surfaceVarifoldMass (V_arr n l)).support) := by
      intro z hz
      have hGz_supp : D.atlas.G j_n z ∈ (surfaceVarifoldMass W).support := by
        rw [hW_nu]
        have : D.atlas.G j_n z ∈ range D.atlas.immersion :=
          ⟨D.atlas.ιMap j_n ⟨z, hz.1⟩, rfl⟩
        rw [D.range_eq] at this
        exact this.1
      have hGz_in : D.atlas.G j_n z ∈ ball (p k_n) (a k_n * δ_in) :=
        ball_subset_ball (by dsimp only [R_n]; linarith [mul_pos (mul_pos ha₀.1 (hr_pos k_n)) hδ_in.1])
          hz.2
      obtain ⟨l, hl⟩ : ∃ l : Fin m_u, D.atlas.G j_n z ∈
          (surfaceVarifoldMass (V_arr n l)).support := by
        by_contra hall
        push Not at hall
        have hpos := (Measure.mem_support_iff_forall (D.atlas.G j_n z)).mp hGz_supp
          (ball (p k_n) (a k_n * δ_in) ∩ ⋂ l : Fin m_u,
            ((surfaceVarifoldMass (V_arr n l)).support)ᶜ)
          (Filter.inter_mem (isOpen_ball.mem_nhds hGz_in)
            (Filter.iInter_mem.mpr fun l ↦
              Measure.isClosed_support.isOpen_compl.mem_nhds (hall l)))
        have hzero : surfaceVarifoldMass W
            (ball (p k_n) (a k_n * δ_in) ∩ ⋂ l : Fin m_u,
              ((surfaceVarifoldMass (V_arr n l)).support)ᶜ) = 0 := by
          rw [(hV_sum n).mass (isOpen_ball.measurableSet.inter
            (MeasurableSet.iInter fun l ↦ Measure.isClosed_support.isOpen_compl.measurableSet))
            inter_subset_left]
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          exact measure_mono_null (inter_subset_right.trans (iInter_subset _ l))
            Measure.measure_compl_support
        exact hpos.ne' hzero
      exact mem_iUnion.mpr ⟨l, subset_closure hl⟩
    obtain ⟨l, hl_cl⟩ := mem_closure_interior_of_finite_closed_cover
      hU_open (fun _ ↦ isClosed_closure) hU_cov a_n ha_n_U
    have hclose_ev : ∀ᶠ z in 𝓝 a_n,
        z ∈ U_dom ∧
        ‖D.atlas.G j_n z - x k_n‖ < r k_n * (1 / ((n : ℝ) + 1)) ∧
        ‖(LinearMap.range (fderiv ℝ (D.atlas.G j_n) z).toLinearMap).starProjection (u k_n)‖ <
          1 / 16 := by
      have h1 : ∀ᶠ z in 𝓝 a_n, z ∈ U_dom := hU_open.mem_nhds ha_n_U
      have h2 : ∀ᶠ z in 𝓝 a_n, ‖D.atlas.G j_n z - x k_n‖ < r k_n * (1 / ((n : ℝ) + 1)) := by
        have ht : Tendsto (fun z ↦ ‖D.atlas.G j_n z - x k_n‖) (𝓝 a_n) (𝓝 0) := by
          have := (hG_cont_at.sub (continuousAt_const (y := x k_n))).norm.tendsto
          simpa [hGa_n] using this
        exact ht.eventually (gt_mem_nhds (by positivity [hr_pos k_n]))
      have h3 : ∀ᶠ z in 𝓝 a_n,
          ‖(LinearMap.range (fderiv ℝ (D.atlas.G j_n) z).toLinearMap).starProjection (u k_n)‖ <
            1 / 16 := by
        -- Let `A₀ := fderiv ℝ (D.atlas.G j_n) a_n`, `e₁ := A₀ (1, 0)`, `e₂ := A₀ (0, 1)`.
        -- Since `A₀` is injective on `Plane`, the Gram matrix `⟨A₀ e_i, A₀ e_j⟩` is positive
        -- definite (hence invertible). Using continuity of `fderiv ℝ (D.atlas.G j_n)` at `a_n`,
        -- for any `z` near `a_n` the projection of `u k_n` onto `range (fderiv ℝ (D.atlas.G j_n) z)`
        -- has small norm because `⟪fderiv ℝ (D.atlas.G j_n) z v, u k_n⟫ = O(‖fderiv z - A₀‖)`.
        have hG_inj_fderiv : ∀ z ∈ D.atlas.V j_n, Function.Injective (fderiv ℝ (D.atlas.G j_n) z) := by
          intro z hz
          have hleft : HasFDerivAt (fun w ↦ D.atlas.p j_n (D.atlas.G j_n w))
              ((D.atlas.p j_n).comp (fderiv ℝ (D.atlas.G j_n) z)) z :=
            (D.atlas.p j_n).hasFDerivAt.comp z (hG_diff_at z hz).hasFDerivAt
          have heq_id : (fun w ↦ D.atlas.p j_n (D.atlas.G j_n w)) =ᶠ[𝓝 z] id :=
            Filter.mem_of_superset ((D.atlas.isOpen_V j_n).mem_nhds hz)
              fun w hw ↦ (D.atlas.chart j_n).2.2.2.1 w hw
          have hcomp_id : (D.atlas.p j_n).comp (fderiv ℝ (D.atlas.G j_n) z) =
              ContinuousLinearMap.id ℝ Plane :=
            hleft.unique ((hasFDerivAt_id z).congr_of_eventuallyEq heq_id)
          exact Function.LeftInverse.injective (fun v ↦ by
            have := congrArg (fun L : Plane →L[ℝ] Plane ↦ L v) hcomp_id
            simpa using this)
        let A₀ := fderiv ℝ (D.atlas.G j_n) a_n
        have hinj₀ : Function.Injective A₀ := hG_inj_fderiv a_n ha_n_V
        -- Even simpler: by compactness of the unit sphere in `Plane`, `∃ c > 0, ∀ v, c ‖v‖ ≤ ‖A₀ v‖`.
        obtain ⟨c₀, hc₀_pos, hc₀⟩ : ∃ c₀ > 0, ∀ v : Plane, c₀ * ‖v‖ ≤ ‖A₀ v‖ := by
          have hne_sph : (sphere (0 : Plane) 1).Nonempty := by
            refine ⟨(1, 0), ?_⟩
            simp [Prod.norm_def]
          obtain ⟨v₀, hv₀_mem, hv₀_min⟩ :=
            (isCompact_sphere (0 : Plane) 1).exists_isMinOn hne_sph
              (A₀.continuous.norm.continuousOn)
          have hpos : 0 < ‖A₀ v₀‖ := norm_pos_iff.mpr fun h0 ↦ by
            have hv0 : v₀ = 0 := hinj₀ (by simpa using h0)
            rw [mem_sphere_zero_iff_norm, hv0, norm_zero] at hv₀_mem
            norm_num at hv₀_mem
          refine ⟨‖A₀ v₀‖, hpos, fun v ↦ ?_⟩
          by_cases hv : v = 0
          · simp [hv]
          · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
            have hmem : ‖v‖⁻¹ • v ∈ sphere (0 : Plane) 1 := by
              rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le),
                inv_mul_cancel₀ hvn.ne']
            have hle : ‖A₀ v₀‖ ≤ ‖A₀ (‖v‖⁻¹ • v)‖ := hv₀_min hmem
            rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le),
              le_inv_mul_iff₀ hvn] at hle
            linarith
        let ε_d : ℝ := min (c₀ / 2) (c₀ / 64)
        have hε_d_pos : 0 < ε_d := lt_min (by positivity) (by positivity)
        have hfd_ev : ∀ᶠ z in 𝓝 a_n, ‖fderiv ℝ (D.atlas.G j_n) z - A₀‖ < ε_d := by
          have := (hG_fderiv_cont.sub (continuousAt_const (y := A₀))).norm.tendsto
          have ht : Tendsto (fun z ↦ ‖fderiv ℝ (D.atlas.G j_n) z - A₀‖) (𝓝 a_n) (𝓝 0) := by
            simpa [A₀] using this
          exact ht.eventually (gt_mem_nhds hε_d_pos)
        filter_upwards [hfd_ev] with z hz_d
        let Az := fderiv ℝ (D.atlas.G j_n) z
        let Lz := LinearMap.range Az.toLinearMap
        let proj := Lz.starProjection (u k_n)
        change ‖proj‖ < 1 / 16
        have hproj_mem : proj ∈ Lz := (Lz.orthogonalProjectionOnto (u k_n)).property
        obtain ⟨v, hv⟩ := hproj_mem
        have hv_eq : Az v = proj := hv
        by_cases hp0 : proj = 0
        · rw [hp0, norm_zero]; norm_num
        · have hp_pos : 0 < ‖proj‖ := norm_pos_iff.mpr hp0
          have hnorm_v : (c₀ / 2) * ‖v‖ ≤ ‖proj‖ := by
            have h1 : ‖(Az - A₀) v‖ ≤ ‖Az - A₀‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
            have h2 : ‖Az - A₀‖ ≤ c₀ / 2 := hz_d.le.trans (min_le_left _ _)
            have h3 : ‖A₀ v‖ - ‖(Az - A₀) v‖ ≤ ‖Az v‖ := by
              have := norm_sub_norm_le (A₀ v) ((A₀ - Az) v)
              have heq : A₀ v - (A₀ - Az) v = Az v := by simp
              rw [heq, show ‖(A₀ - Az) v‖ = ‖(Az - A₀) v‖ by rw [← norm_neg]; simp] at this
              exact this
            rw [hv_eq] at h3
            nlinarith [hc₀ v, norm_nonneg v]
          have hinner_sq : ‖proj‖ ^ 2 = ⟪Az v, u k_n⟫_ℝ := by
            have horth : ⟪proj, u k_n - proj⟫_ℝ = 0 :=
              (Lz.sub_starProjection_mem_orthogonal (u k_n)) proj
                (Lz.orthogonalProjectionOnto (u k_n)).property
            rw [hv_eq, ← real_inner_self_eq_norm_sq]
            have := inner_sub_right (𝕜 := ℝ) proj (u k_n) proj
            linarith
          have hinner_le : |⟪Az v, u k_n⟫_ℝ| ≤ (c₀ / 64) * ‖v‖ := by
            have hsplit : ⟪Az v, u k_n⟫_ℝ = ⟪(Az - A₀) v, u k_n⟫_ℝ := by
              have : Az v = A₀ v + (Az - A₀) v := by simp
              rw [this, inner_add_left, hrad_orth v, zero_add]
            rw [hsplit]
            calc |⟪(Az - A₀) v, u k_n⟫_ℝ|
                ≤ ‖(Az - A₀) v‖ * ‖u k_n‖ := abs_real_inner_le_norm _ _
              _ = ‖(Az - A₀) v‖ := by rw [hu_norm k_n, mul_one]
              _ ≤ ‖Az - A₀‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ (c₀ / 64) * ‖v‖ := by
                  gcongr; exact hz_d.le.trans (min_le_right _ _)
          have hsq_le : ‖proj‖ ^ 2 ≤ (1 / 32 : ℝ) * ‖proj‖ := by
            calc ‖proj‖ ^ 2 = ⟪Az v, u k_n⟫_ℝ := hinner_sq
              _ ≤ |⟪Az v, u k_n⟫_ℝ| := le_abs_self _
              _ ≤ (c₀ / 64) * ‖v‖ := hinner_le
              _ = (1 / 32 : ℝ) * ((c₀ / 2) * ‖v‖) := by ring
              _ ≤ (1 / 32 : ℝ) * ‖proj‖ := by gcongr
          nlinarith [hp_pos]
      exact h1.and (h2.and h3)
    obtain ⟨a', ha'_close, ha'_int⟩ := mem_closure_iff_nhds.mp hl_cl _ hclose_ev
    have ha'_supp : D.atlas.G j_n a' ∈ (surfaceVarifoldMass (V_arr n l)).support := by
      have hsub_cl : interior (closure (D.atlas.G j_n ⁻¹' (surfaceVarifoldMass (V_arr n l)).support)) ∩
          U_dom ⊆ D.atlas.G j_n ⁻¹' (surfaceVarifoldMass (V_arr n l)).support := by
        intro z ⟨hz_i, hz_U⟩
        have hmem_cl : z ∈ closure (D.atlas.G j_n ⁻¹' (surfaceVarifoldMass (V_arr n l)).support) :=
          interior_subset hz_i
        have hc : ContinuousAt (D.atlas.G j_n) z := (hG_diff_at z hz_U.1).continuousAt
        by_contra hnot_z
        have hev_z : ∀ᶠ w in 𝓝 z,
            D.atlas.G j_n w ∉ (surfaceVarifoldMass (V_arr n l)).support :=
          hc.eventually (Measure.isClosed_support.isOpen_compl.mem_nhds hnot_z)
        obtain ⟨w, hw_not, hw_in⟩ := mem_closure_iff_nhds.mp hmem_cl _ hev_z
        exact hw_not hw_in
      exact hsub_cl ⟨ha'_int, ha'_close.1⟩
    refine ⟨l, D.atlas.G j_n a', LinearMap.range (fderiv ℝ (D.atlas.G j_n) a').toLinearMap,
      ?_, ha'_supp, ha'_close.1.2, ha'_close.2.1, ha'_close.2.2, ?_⟩
    · have hinj : Function.Injective (fderiv ℝ (D.atlas.G j_n) a') := by
        have hleft : HasFDerivAt (fun w ↦ D.atlas.p j_n (D.atlas.G j_n w))
            ((D.atlas.p j_n).comp (fderiv ℝ (D.atlas.G j_n) a')) a' :=
          (D.atlas.p j_n).hasFDerivAt.comp a' (hG_diff_at a' ha'_close.1.1).hasFDerivAt
        have heq_id : (fun w ↦ D.atlas.p j_n (D.atlas.G j_n w)) =ᶠ[𝓝 a'] id :=
          Filter.mem_of_superset ((D.atlas.isOpen_V j_n).mem_nhds ha'_close.1.1)
            fun w hw ↦ (D.atlas.chart j_n).2.2.2.1 w hw
        have hcomp_id : (D.atlas.p j_n).comp (fderiv ℝ (D.atlas.G j_n) a') =
            ContinuousLinearMap.id ℝ Plane :=
          hleft.unique ((hasFDerivAt_id a').congr_of_eventuallyEq heq_id)
        exact Function.LeftInverse.injective (fun v ↦ by
          have := congrArg (fun L : Plane →L[ℝ] Plane ↦ L v) hcomp_id
          simpa using this)
      rw [LinearMap.finrank_range_of_inj hinj]
      change Module.finrank ℝ (ℝ × ℝ) = 2
      rw [Module.finrank_prod, Module.finrank_self]
    · intro v hv
      obtain ⟨w, rfl⟩ := hv
      -- Since `a' ∈ interior (closure F) ∩ U_dom`, every ball around `a'` meets `F`!
      have ha'_int_F : a' ∈ interior (D.atlas.G j_n ⁻¹' (surfaceVarifoldMass (V_arr n l)).support) := by
        have hsub_F : interior (closure (D.atlas.G j_n ⁻¹' (surfaceVarifoldMass (V_arr n l)).support)) ∩
            U_dom ⊆ D.atlas.G j_n ⁻¹' (surfaceVarifoldMass (V_arr n l)).support := by
          intro z ⟨hz_i, hz_U⟩
          have hc : ContinuousAt (D.atlas.G j_n) z := (hG_diff_at z hz_U.1).continuousAt
          by_contra hnot_z
          have hev_z := hc.eventually (Measure.isClosed_support.isOpen_compl.mem_nhds hnot_z)
          obtain ⟨w', hw'_not, hw'_in⟩ := mem_closure_iff_nhds.mp (interior_subset hz_i) _ hev_z
          exact hw'_not hw'_in
        exact mem_interior_iff_mem_nhds.mpr
          (Filter.mem_of_superset (Filter.inter_mem (isOpen_interior.mem_nhds ha'_int)
            (hU_open.mem_nhds ha'_close.1)) hsub_F)
      exact exists_secant_sequence_of_mem_interior (hG_diff_at a' ha'_close.1.1) ha'_int_F w
  choose l_seq x'_seq L_tan hL_tan_dim hx'_supp hx'_ball hx'_dist hL_tan_proj hcone_seq using hpick
  -- Step 8: Apply `hflat_at` and derive the dimension-free contradiction!
  have hshift : Tendsto (fun n : ℕ ↦ N₀ + n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_add_left n N₀) tendsto_id
  obtain ⟨L_star, hL_star_dim, hu_in_L, hflat_ev⟩ :=
    hflat_at (r_seq := fun n ↦ r (N₀ + n)) (x_seq := x'_seq)
      (u_inf := u_inf) (C_W := C_W) (F_pl := F_pl) (n_Q := n_Q)
      (a₀ := a₀) (δ_in := δ_in) (V_seq := fun n ↦ V_arr n (l_seq n))
      (fun n ↦ hr_pos (N₀ + n))
      (hr_zero.comp hshift)
      hu_inf_sph
      (by
        have h1 : Tendsto (fun n ↦ u (N₀ + n)) atTop (𝓝 u_inf) :=
          hu_tend.comp hshift
        have h2 : Tendsto (fun n ↦ (r (N₀ + n))⁻¹ • (x'_seq n - x (N₀ + n))) atTop (𝓝 0) := by
          refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
            (fun n ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat)
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hr_pos (N₀ + n)).le)]
          calc (r (N₀ + n))⁻¹ * ‖x'_seq n - x (N₀ + n)‖
              ≤ (r (N₀ + n))⁻¹ * (r (N₀ + n) * (1 / ((n : ℝ) + 1))) :=
                mul_le_mul_of_nonneg_left (hx'_dist n).le (inv_nonneg.mpr (hr_pos (N₀ + n)).le)
            _ = 1 / ((n : ℝ) + 1) := by field_simp [(hr_pos (N₀ + n)).ne']
        have hsum : Tendsto (fun n ↦ u (N₀ + n) + (r (N₀ + n))⁻¹ • (x'_seq n - x (N₀ + n)))
            atTop (𝓝 (u_inf + 0)) := h1.add h2
        rw [add_zero] at hsum
        refine hsum.congr fun n ↦ ?_
        dsimp only [u, u₀, x, x₀]
        rw [← smul_add]
        congr 1; abel)
      (hCW_conv.comp hshift)
      hCW_eq ha₀ hδ_in
      (fun n ↦ hV_weak n (l_seq n))
      (fun n ↦ (hV_sum n).le (l_seq n))
      hx'_supp
      (fun n ↦ hV_up n (l_seq n))
  have hdist_ev : ∀ᶠ n in atTop, ‖u (N₀ + n) - u_inf‖ < 1 / 4 := by
    filter_upwards [(hu_tend.comp hshift).eventually
      (Metric.ball_mem_nhds u_inf (by norm_num : (0 : ℝ) < 1 / 4))] with n hn
    change dist (u (N₀ + n)) u_inf < 1 / 4 at hn
    rwa [dist_eq_norm] at hn
  have hdr_ev : ∀ᶠ n in atTop,
      (‖q‖ + 2) * (a (N₀ + n) * δ_in / 4) ≤ (1 / 8192 : ℝ) ^ 3 * (1 / 512 : ℝ) / 32 := by
    have ht : Tendsto (fun n ↦ (‖q‖ + 2) * (a (N₀ + n) * δ_in / 4)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ a (N₀ + n)) atTop (𝓝 0) := by
        have := (hr_zero.comp hshift).const_mul a₀
        simpa [a, Function.comp] using this
      have := (h1.mul_const (δ_in / 4)).const_mul (‖q‖ + 2)
      simpa [mul_div_assoc] using this
    exact ht.eventually (ge_mem_nhds (by positivity))
  have hdrift_ev : ∀ᶠ n in atTop,
      ‖x'_seq n‖ + 2 * (a (N₀ + n) * δ_in / 4) ≤ ‖q‖ + 2 := by
    have ht : Tendsto (fun n ↦ r (N₀ + n)) atTop (𝓝 0) := hr_zero.comp hshift
    filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
    have hxn_norm : ‖x'_seq n‖ ≤ ‖q‖ + r (N₀ + n) + r (N₀ + n) := by
      have h1 : ‖x'_seq n‖ ≤ ‖x (N₀ + n)‖ + ‖x'_seq n - x (N₀ + n)‖ := by
        simpa using norm_add_le (x (N₀ + n)) (x'_seq n - x (N₀ + n))
      have h2 : ‖x (N₀ + n)‖ ≤ ‖q‖ + ‖x (N₀ + n) - q‖ := by
        simpa using norm_add_le q (x (N₀ + n) - q)
      have h3 : ‖x'_seq n - x (N₀ + n)‖ ≤ r (N₀ + n) :=
        (hx'_dist n).le.trans (mul_le_of_le_one_right (hr_pos (N₀ + n)).le
          (div_le_one (by positivity) |>.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])))
      linarith [show ‖x (N₀ + n) - q‖ = r (N₀ + n) from rfl]
    have ha_le : 2 * (a (N₀ + n) * δ_in / 4) ≤ r (N₀ + n) := by
      have hprod : a₀ * δ_in ≤ 1 := by nlinarith [ha₀.1, ha₀.2, hδ_in.1, hδ_in.2]
      dsimp only [a]; nlinarith [hr_pos (N₀ + n)]
    linarith
  obtain ⟨n, hflat_n, hdist_n, hdr_n, hdrift_n⟩ :=
    (hflat_ev.and (hdist_ev.and (hdr_ev.and hdrift_ev))).exists
  let ρ_n := a (N₀ + n) * δ_in / 4
  have hρ_pos : 0 < ρ_n := by dsimp only [ρ_n, a]; positivity [ha₀.1, hδ_in.1, hr_pos (N₀ + n)]
  have hSub_n : closedBall (x'_seq n) ρ_n ⊆ ball (p (N₀ + n)) (a (N₀ + n) * δ_in) := by
    intro z hz
    have h1 := (dist_triangle z (x'_seq n) (p (N₀ + n))).trans_lt
      (add_lt_add_of_le_of_lt (mem_closedBall.mp hz) (mem_ball.mp (hx'_ball n)))
    exact mem_ball.mpr (by
      have hpos : 0 < a (N₀ + n) * δ_in := mul_pos (mul_pos ha₀.1 (hr_pos (N₀ + n))) hδ_in.1
      dsimp only [ρ_n] at h1; linarith)
  have hx'_in_full : x'_seq n ∈ ball (p (N₀ + n)) (a (N₀ + n) * δ_in) :=
    ball_subset_ball (by linarith [mul_pos (mul_pos ha₀.1 (hr_pos (N₀ + n))) hδ_in.1]) (hx'_ball n)
  have happrox := exists_unit_normal_dist_le_of_height_flat
    (r := ρ_n) (H := ‖q‖ + 2) (δ_h := 3 * η_H) (hV_weak n (l_seq n))
    (h0 := by
      refine ⟨hx'_supp n, hρ_pos, by positivity, ⟨by positivity, by dsimp only [η_H]; norm_num⟩,
        by have hpos : 0 < a (N₀ + n) * δ_in / 4 := hρ_pos; dsimp only [ρ_n]; linarith, ?_, fun s hs ↦ ?_⟩
      · obtain ⟨d_x, hd_x, hd_lim⟩ := hV_low n (l_seq n) (x'_seq n) (hx'_supp n) hx'_in_full
        exact ⟨d_x, by linarith, hd_lim⟩
      · have hsub_cb : x'_seq n ∈ closedBall (p (N₀ + n)) (a (N₀ + n) * δ_in) :=
          ball_subset_closedBall hx'_in_full
        have hup := hV_up n (l_seq n) (x'_seq n) hsub_cb s ⟨hs.1, hs.2.trans (by
          dsimp only [ρ_n]; linarith [mul_pos (mul_pos ha₀.1 (hr_pos (N₀ + n))) hδ_in.1])⟩
        calc (surfaceVarifoldMass (V_arr n (l_seq n))).real (ball (x'_seq n) s)
            ≤ Real.pi * (1 + η_H) * s ^ 2 := hup
          _ = (3 + 3 * η_H) * (Real.pi / 3) * s ^ 2 := by ring)
    hSub_n
    (fun z hz hzb ↦ by
      have hz_in_full : z ∈ ball (p (N₀ + n)) (a (N₀ + n) * δ_in) :=
        hSub_n (ball_subset_closedBall hzb)
      refine ⟨hz, hρ_pos, by positivity, ⟨by positivity, by dsimp only [η_H]; norm_num⟩,
        ?_, ?_, fun s hs ↦ ?_⟩
      · have hnorm_z : ‖z‖ ≤ ‖x'_seq n‖ + ‖z - x'_seq n‖ := by
          simpa using norm_add_le (x'_seq n) (z - x'_seq n)
        have hdz : ‖z - x'_seq n‖ < ρ_n := by
          have := mem_ball.mp hzb; rwa [dist_eq_norm] at this
        have hpos : 0 < a (N₀ + n) * δ_in / 4 := hρ_pos
        dsimp only [ρ_n] at hdz ⊢; linarith
      · obtain ⟨d_z, hd_z, hd_lim⟩ := hV_low n (l_seq n) z hz hz_in_full
        exact ⟨d_z, by linarith, hd_lim⟩
      · have hz_cb : z ∈ closedBall (p (N₀ + n)) (a (N₀ + n) * δ_in) :=
          ball_subset_closedBall hz_in_full
        have hup := hV_up n (l_seq n) z hz_cb s ⟨hs.1, hs.2.trans (by
          dsimp only [ρ_n]; linarith [mul_pos (mul_pos ha₀.1 (hr_pos (N₀ + n))) hδ_in.1])⟩
        calc (surfaceVarifoldMass (V_arr n (l_seq n))).real (ball z s)
            ≤ Real.pi * (1 + η_H) * s ^ 2 := hup
          _ = (3 + 3 * η_H) * (Real.pi / 3) * s ^ 2 := by ring)
    (by dsimp only [η_H]; norm_num) hdr_n hflat_n (hcone_seq n)
  exact false_of_normal_approx_and_radial_orthogonal hL_star_dim (hL_tan_dim n)
    (hu_norm (N₀ + n)) hu_in_L hdist_n (hL_tan_proj n) happrox

/-! ## Section 3: Unconditional Theorem 1 Puncture-Filling Closure -/

/-- **Unconditional Theorem 1 Puncture-Filling Closure for Branched Self-Shrinkers**
in arbitrary finite ambient dimension `E`.

Chains `exists_pairwise_disjoint_double_isolating_radii`,
`exists_radialSq_regular_radius_at_concentration_point`,
`exists_immersion_mem_punctured_ball_of_mem_Q`, and
`theorem1_punctureFilling_of_radialSq_regular` into a single end-to-end conclusion. -/
public theorem unconditional_theorem1_punctureFilling_branched_shrinker.{uM, uE}
    {M : Type uM} {E : Type uE} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : ℝ × M → E} {μ : ℝ → Measure M} {ν : ℝ → Measure E} {y_bu : E} {T : ℝ}
    {m_bu : ℝ → Measure E} {k_seq t_seq : ℕ → ℝ}
    {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {A_tan : Set E} {θ : E → ℝ} {τ_tan : A_tan → SurfacePlane E}
    {P_tan : ℝ → E → SurfacePlane E} {d C : ℝ} {B_fn : ℝ → ℝ}
    {Q : Set E} {ε : ℝ}
    (h : HasIntegralGaussianBlowup m_bu y_bu T ν W A_tan θ τ_tan P_tan d)
    (hsel : HasGaussianBlowupSelection F μ y_bu T k_seq t_seq S W (ν (-1)) Λ C B_fn)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B_fn)
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (hflat_at : ∀ q ∈ Q,
      ∀ {x_seq : ℕ → E} {r_seq : ℕ → ℝ} {u_inf : E}
        {C_W : Measure (SurfaceVarifoldPoint E)} {F_pl : Finset (SurfacePlane E)}
        {n_Q : SurfacePlane E → ℕ} {a₀ δ_in : ℝ}
        {V_seq : ℕ → Measure (SurfaceVarifoldPoint E)},
        (∀ n, 0 < r_seq n) →
        Tendsto r_seq atTop (𝓝 0) →
        u_inf ∈ sphere (0 : E) 1 →
        Tendsto (fun n ↦ (r_seq n)⁻¹ • (x_seq n - q)) atTop (𝓝 u_inf) →
        VagueMeasureTendsto (fun n ↦ parabolicSurfaceVarifoldRescale q (r_seq n) W) atTop C_W →
        C_W = ∑ P ∈ F_pl, (n_Q P : ℝ≥0∞) • P.markedArea →
        a₀ ∈ Ioo (0 : ℝ) (1 / 16) →
        δ_in ∈ Ioo (0 : ℝ) (1 / 2) →
        (∀ n, IsWeakStaticSurfaceShrinkerOn (V_seq n)
          (ball (q + r_seq n • u_inf) (a₀ * r_seq n * δ_in))) →
        (∀ n, V_seq n ≤ W) →
        (∀ n, x_seq n ∈ (surfaceVarifoldMass (V_seq n)).support) →
        (∀ n, ∀ z ∈ closedBall (q + r_seq n • u_inf) (a₀ * r_seq n * δ_in),
          ∀ s ∈ Ioc (0 : ℝ) (a₀ * r_seq n * δ_in),
            (surfaceVarifoldMass (V_seq n)).real (ball z s) ≤
              Real.pi * (1 + (1 / 8192 : ℝ) ^ 3 / 128) * s ^ 2) →
        ∃ (L_star : Submodule ℝ E), Module.finrank ℝ L_star = 2 ∧ u_inf ∈ L_star ∧
          ∀ᶠ n in atTop,
            ∀ z ∈ (surfaceVarifoldMass (V_seq n)).support,
              z ∈ ball (x_seq n) (a₀ * r_seq n * δ_in / 4) →
              ‖L_starᗮ.starProjection (z - x_seq n)‖ ≤
                (1 / 512 : ℝ) * (a₀ * r_seq n * δ_in / 4)) :
    letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
    ∃ (ι : Type uE) (φ : ι → 𝔻* → D.atlas.manifold) (c : ι → E) (r_end : ι → ℝ)
      (hφ_emb : ∀ i, IsOpenEmbedding (φ i)),
      (∀ i, 0 < r_end i) ∧
      (∀ i (z : 𝔻*), ‖D.atlas.immersion (φ i z) - c i‖ = r_end i * ‖(z : ℂ)‖) ∧
      (∀ i, c i ∈ Q) ∧
      (Q ⊆ range c) ∧
      (∀ q ∈ Q, {i : ι | c i = q}.Finite) ∧
      let X := PunctureFilling φ
      let cX : ChartedSpace ℂ X := PunctureFilling.chartedSpace hφ_emb
      let pX : ChartedSpace Plane X := @chartedSpacePlaneOfComplex X _ cX
      let θ_map : X → E := PunctureFilling.extend D.atlas.immersion c
      (∀ i, PunctureFilling.puncturedDiscChart (hφ_emb i) ∈
        IsManifold.maximalAtlas IC ∞ D.atlas.manifold) ∧
      T2Space X ∧
      @IsManifold ℝ _ ℂ _ _ ℂ _ IC ∞ X _ cX ∧
      @IsManifold ℝ _ Plane _ _ Plane _ IP ∞ X _ pX ∧
      Continuous θ_map ∧
      range θ_map = (ν (-1)).support ∧
      θ_map ⁻¹' Q = range (PunctureFilling.center φ) ∧
      IsClosed (θ_map ⁻¹' Q) ∧
      IsDiscrete (θ_map ⁻¹' Q) ∧
      (∀ K' : Set E, IsCompact K' → IsCompact (θ_map ⁻¹' K')) ∧
      (∀ z ∈ (ν (-1)).support \ Q,
        (Nat.card (Quotient (D.atlas.fiberSetoid z)) : ℝ) = θ z) ∧
      (∀ t < 0, (ν t).support = range (fun x : X ↦ Real.sqrt (-t) • θ_map x)) ∧
      (∀ i (z : 𝔻*),
        ‖θ_map (PunctureFilling.disc φ i ⟨z.1, z.2.1⟩) - c i‖ = r_end i * ‖(z : ℂ)‖) ∧
      (∀ y : D.atlas.manifold, ∃ (j : D.atlas.ι) (a : ↥(D.atlas.V j)),
        D.atlas.ιMap j a = y ∧
        θ_map (PunctureFilling.incl φ y) = D.atlas.G j a.val ∧
        ContDiffOn ℝ ∞ (D.atlas.G j) (D.atlas.V j) ∧
        chartMeanCurvatureVector (D.atlas.G j) frame a.val +
          (1 / 2 : ℝ) • chartNormalPosition (D.atlas.G j) frame 0 a.val = 0) := by
  let _ : W.Regular := h.2.1
  let _ : IsFiniteMeasureOnCompacts W := inferInstance
  have hQ_sub : Q ⊆ (ν (-1)).support := hQ.2.2.1
  have hQ_disc : IsDiscrete Q := hQ.2.2.2.2.1
  have hQ_fin : ∀ K : Set E, IsCompact K → (Q ∩ K).Finite := fun K hK ↦ by
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
    have hR0 : 0 ≤ max R 0 := le_max_right _ _
    exact (hQ.2.2.2.2.2.1 (max R 0) hR0).1.subset
      (inter_subset_inter_right Q (hR.trans (closedBall_subset_closedBall (le_max_left _ _))))
  have hscale : ∀ t < 0, (ν t).support = (Real.sqrt (-t) • ·) '' (ν (-1)).support := by
    intro t ht
    have hnu_t := (h.2.2.2.2.2.2.2.2.2.2 t ht).1
    rw [hnu_t]
    have hs_pos : 0 < Real.sqrt (-t) := Real.sqrt_pos.mpr (by linarith)
    let hhomeo : E ≃ₜ E := Homeomorph.smulOfNeZero (Real.sqrt (-t)) hs_pos.ne'
    have hhomeo_apply : ∀ x : E, hhomeo x = Real.sqrt (-t) • x := fun _ ↦ rfl
    have hmap : dilateAreaMeasure (Real.sqrt (-t)) (ν (-1)) =
        (ENNReal.ofReal (Real.sqrt (-t) ^ 2)) • (ν (-1)).map hhomeo := rfl
    rw [hmap]
    ext z
    constructor
    · intro hz
      refine ⟨hhomeo.symm z, ?_, hhomeo.apply_symm_apply z⟩
      rw [Measure.mem_support_iff_forall]
      intro U hU
      obtain ⟨V, hV_sub, hV_open, hwV⟩ := _root_.mem_nhds_iff.mp hU
      have himg_nhds : hhomeo '' V ∈ 𝓝 z :=
        (hhomeo.isOpenMap V hV_open).mem_nhds ⟨hhomeo.symm z, hwV, hhomeo.apply_symm_apply z⟩
      have hpos := (Measure.mem_support_iff_forall z).mp hz (hhomeo '' V) himg_nhds
      simp only [smul_apply, smul_eq_mul,
        Measure.map_apply hhomeo.measurable (hhomeo.isOpenMap V hV_open).measurableSet,
        Set.preimage_image_eq V hhomeo.injective] at hpos
      have hV_pos : ν (-1) V ≠ 0 := by intro h0; simp [h0] at hpos
      exact pos_iff_ne_zero.mpr fun h0 ↦ hV_pos (measure_mono_null hV_sub h0)
    · rintro ⟨w, hw, rfl⟩
      rw [Measure.mem_support_iff_forall]
      intro U hU
      have hpre : hhomeo ⁻¹' U ∈ 𝓝 w := hhomeo.continuous.continuousAt.preimage_mem_nhds hU
      obtain ⟨V, hV_sub, hV_open, hwV⟩ := _root_.mem_nhds_iff.mp hpre
      have hV_pos : ν (-1) V ≠ 0 :=
        ((Measure.mem_support_iff_forall w).mp hw V (hV_open.mem_nhds hwV)).ne'
      have hmap_pos : ((ν (-1)).map hhomeo) (hhomeo '' V) ≠ 0 := by
        rw [Measure.map_apply hhomeo.measurable (hhomeo.isOpenMap V hV_open).measurableSet,
          Set.preimage_image_eq V hhomeo.injective]
        exact hV_pos
      have hsc_pos : ENNReal.ofReal (Real.sqrt (-t) ^ 2) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hs_pos)).ne'
      have hne : (ENNReal.ofReal (Real.sqrt (-t) ^ 2) • (ν (-1)).map hhomeo) (hhomeo '' V) ≠ 0 := by
        simp only [smul_apply, smul_eq_mul]
        exact mul_ne_zero hsc_pos hmap_pos
      have hsub : hhomeo '' V ⊆ U := by rintro _ ⟨v, hv, rfl⟩; exact hV_sub hv
      exact pos_iff_ne_zero.mpr fun h0 ↦ hne (measure_mono_null hsub h0)
  obtain ⟨r_iso, hiso, hdisj_Q⟩ :=
    exists_pairwise_disjoint_double_isolating_radii D hQ_disc Λ (show 0 < (1 : ℝ) by norm_num)
  have hreg_Q : ∀ q ∈ Q, ∃ r_reg ∈ Ioo 0 (r_iso q),
      ∀ y : D.atlas.manifold,
        D.atlas.immersion y ∈ ball q (2 * r_reg) \ {q} →
        letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
        mfderiv IC 𝓘(ℝ) (atlasRadialSq D.atlas q) y ≠ 0 :=
    fun q hq ↦ exists_radialSq_regular_radius_at_concentration_point h hsel hQ D hq
      (hiso q hq).1 (hiso q hq).2.1 (hflat_at q hq)
  have hnear_Q : ∀ q ∈ Q, ∀ r > 0, ∃ y : D.atlas.manifold,
      D.atlas.immersion y ∈ ball q r \ {q} :=
    exists_immersion_mem_punctured_ball_of_mem_Q D h.2.2.2.2.1 h.2.2.2.1 hQ_sub
      (fun q hq ↦ ⟨(hiso q hq).1, (hiso q hq).2.1⟩)
  exact theorem1_punctureFilling_of_radialSq_regular D hQ_fin hQ_sub hscale
    (fun q hq ↦ ⟨(hiso q hq).1, (hiso q hq).2.1, (hiso q hq).2.2.2.2⟩) hdisj_Q
    hreg_Q hnear_Q

end LeanGeometry.Ilmanen1995
