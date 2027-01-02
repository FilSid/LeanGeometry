module

public import LeanGeometry.Ilmanen1995.MaterialSheetLimits
import all LeanGeometry.Ilmanen1995.BlowupAtlasMacroComponents
import all LeanGeometry.Ilmanen1995.ComponentAreaBalance
import all LeanGeometry.Ilmanen1995.EmbeddedMaterialPart
import all LeanGeometry.Ilmanen1995.LabeledMaterialCuts
import all LeanGeometry.Ilmanen1995.ComponentMassLimit
import LeanGeometry.Ilmanen1995.EmbeddedAnnularEndComponents
import LeanGeometry.Ilmanen1995.VagueCurvatureBudget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Joint cut limits behind macroscopic unit components

Retain the common material labels of the extraction in
`BlowupAtlasWeakMacroComponents`. In particular, convergence against the
position and plane is available on the very same extracted components.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set Topology ProperImmersedSurfaceSlice
open scoped ContDiff ENNReal Manifold
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (ℝ × ℝ) M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

theorem exists_macro_unit_components_with_limits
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
      HasMaterialSheetLimits X p (a * δ_in) V ∧
      IsLocalComponentSum W V (ball p (a * δ_in)) ∧
      (∀ l : Fin m, IsWeakStaticSurfaceShrinkerOn (V l) (ball p (a * δ_in))) ∧
      (∀ l : Fin m, ∀ z ∈ closedBall p (a * δ_in), ∀ s ∈ Ioc (0 : ℝ) (a * δ_in),
        (surfaceVarifoldMass (V l)).real (ball z s) ≤ Real.pi * (1 + η_H) * s ^ 2) ∧
      ∀ l : Fin m, ∀ z ∈ (surfaceVarifoldMass (V l)).support, z ∈ ball p (a * δ_in) →
        ∃ d : ℝ, Real.pi ≤ d ∧
          Tendsto (fun s : ℝ ↦ (surfaceVarifoldMass (V l)).real (ball z s) / s ^ 2)
            (𝓝[>] 0) (𝓝 d) := by
  let := isFiniteMeasureOnCompacts_surfaceVarifoldMass W
  let : ∀ i, IsFiniteMeasureOnCompacts (surfaceVarifoldMass (X i).varifold) := fun i ↦ by
    let := (X i).isFiniteMeasureOnCompacts_varifold
    exact isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  have hcut := eventually_exists_covering_cut_of_small_curv ha hm hSmooth hV
    (hCurv.mono fun _ hi ↦ hi.trans_le (ENNReal.ofReal_le_ofReal hε_cut)) hMass_U hMass_pt
  have hupper := hV.surfaceVarifoldMass.eventually_measure_compact_lt
    (isCompact_closedBall p a) hMass_a
  have hlower := hV.surfaceVarifoldMass.eventually_lt_measure_open isOpen_ball hMass_sl
  have hall : ∀ᶠ i in atTop,
      (∃ r, (X i).IsCoveringMaterialCut p a r m) ∧
      (X i).curvatureEnergyMeasure (closedBall p (2 * a)) < ENNReal.ofReal ε_thr ∧
      (surfaceVarifoldMass (X i).varifold).real (ball p a) <
        (Real.pi * (m : ℝ) + δ_sl) * a ^ 2 ∧
      Real.pi * ((m : ℝ) - 1 / 8) * (a * δ_sl) ^ 2 ≤
        (surfaceVarifoldMass (X i).varifold).real (ball p (a * δ_sl)) := by
    filter_upwards [hcut, hCurv, hupper, hlower] with i hi hc hu hl
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hm' : 0 ≤ (m : ℝ) - 1 / 8 := by linarith
    exact ⟨hi, hc, ENNReal.toReal_lt_of_lt_ofReal
      ((measure_mono ball_subset_closedBall).trans_lt hu),
      ((ENNReal.ofReal_lt_iff_lt_toReal (by positivity) measure_ball_lt_top.ne).mp hl).le⟩
  obtain ⟨N, hN⟩ := hall.exists_forall_of_atTop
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
  have hlim : HasMaterialSheetLimits X p (a * δ_in) V := by
    refine ⟨φ, A ∘ ψ, hφ, ?_, hV_conv⟩
    intro n j
    have hl := hA (ψ n)
    refine ⟨hl.closed_part j, ?_⟩
    have hs : a * δ_in ≤ r (ψ n) :=
      (mul_le_of_le_one_right ha.le (by linarith [hδ_in.2])).trans hl.1.1.1.le
    have ho := (hl.open_part j).inter
      ((isOpen_ball (x := p) (ε := a * δ_in)).preimage (X (g (ψ n))).proper.continuous)
    rw [inter_assoc, inter_eq_self_of_subset_right (preimage_mono (ball_subset_ball hs))] at ho
    exact ho
  refine ⟨V, hlim, hloc_sum, hweak, fun l z hz s hs ↦ ?_, fun l z hz_supp hz_ball ↦ ?_⟩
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
    let := hV_reg l
    exact upper_part (X := X ∘ φ) (A := A ∘ ψ) l (hV_conv l) (by positivity)
      (Eventually.of_forall hbound_i)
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
      by_contra! hlt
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

end LeanGeometry.Ilmanen1995
