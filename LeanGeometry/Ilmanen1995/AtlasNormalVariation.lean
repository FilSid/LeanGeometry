module

public import LeanGeometry.Ilmanen1995.AtlasSliceWinding
import LeanGeometry.Ilmanen1995.MaterialCurveTangentVariation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Tilt along material paths on the limiting atlas

Ilmanen (1995), Lemma 12, p. 26. Compare the tangent planes at two ends
of a smooth arc by its length and the pointwise curvature bound. The arc
may run through arbitrarily many different charts. Apply this estimate to
the initial tangent plane of each sufficiently short spherical traversal.
-/

namespace LeanGeometry.Ilmanen1995.EmbeddedShrinkerChartAtlas

open Filter Function MeasureTheory Set Topology
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "basis" => Module.Basis.finTwoProd ℝ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : EmbeddedShrinkerChartAtlas E) {γ : ℝ → A.manifold} {C s a : ℝ} {q : E}

public theorem normal_projection_chart (x y : A.manifold)
    (hy : y ∈ (chartAt Plane x).source) :
    let F := A.G (A.chosenIdx x)
    let z := chartAt Plane x y
    A.immersion y = F z ∧
      (TauCeti.normalSubspace IP A.immersion y).starProjection =
        ContinuousLinearMap.id ℝ E - chartRangeProjection F z := by
  intro F z
  let i := A.chosenIdx x
  have hz : z ∈ A.V i := by
    rw [← A.sheetChart_target i]
    exact (chartAt Plane x).map_source hy
  have he : (A.immersion ∘ (extChartAt IP x).symm) =ᶠ[𝓝 z] F := by
    filter_upwards [(A.isOpen_V i).mem_nhds hz] with w hw
    exact atlas_immersion_comp_sheetChart_symm A i hw
  have hd : DifferentiableAt ℝ F z :=
    ((A.smooth i).contDiffAt ((A.isOpen_V i).mem_nhds hz)).differentiableAt (by simp)
  have hn := TauCeti.normalSubspace_eq_of_mem_source (I := IP) (x := x) (y := y)
    (f := A.immersion) (by rwa [extChartAt_source]) (hd.congr_of_eventuallyEq he)
  change TauCeti.normalSubspace IP A.immersion y =
    (fderiv ℝ (A.immersion ∘ (extChartAt IP x).symm) z).rangeᗮ at hn
  rw [he.fderiv_eq] at hn
  constructor
  · rw [← he.eq_of_nhds]
    exact congrArg A.immersion ((chartAt Plane x).left_inv hy).symm
  · rw [congrArg (fun K : Submodule ℝ E ↦ K.starProjection) hn,
      Submodule.starProjection_orthogonal]
    rfl

private theorem normal_projection_deriv (hγ : ContMDiff IR IP ∞ γ) (t : ℝ) :
    let N := fun u ↦ (TauCeti.normalSubspace IP A.immersion (γ u)).starProjection
    let i := A.chosenIdx (γ t)
    DifferentiableAt ℝ N t ∧ ‖deriv N t‖ ≤
      8 * Real.sqrt (chartSecondFundamentalSq (A.G i) basis (A.sheetChart i (γ t))) *
        ‖deriv (A.immersion ∘ γ) t‖ := by
  intro N i
  let F := A.G i
  let ψ := chartAt Plane (γ t) ∘ γ
  have hd : ContMDiffAt IP IP ∞ (extChartAt IP (γ t)) (γ t) := contMDiffAt_extChartAt
  have hψ : DifferentiableAt ℝ ψ t :=
    (contMDiffAt_iff_contDiffAt.mp (hd.comp t (hγ t))).differentiableAt (by simp)
  have hz : ψ t ∈ A.V i := by
    rw [← A.sheetChart_target i]
    exact (chartAt Plane (γ t)).map_source (mem_chart_source Plane (γ t))
  have hl : ∀ᶠ u in 𝓝 t, γ u ∈ (chartAt Plane (γ t)).source :=
    hγ.continuous.continuousAt.eventually
      ((chartAt Plane (γ t)).open_source.mem_nhds (mem_chart_source Plane (γ t)))
  have he : (A.immersion ∘ γ) =ᶠ[𝓝 t] F ∘ ψ :=
    hl.mono fun _ hu ↦ (A.normal_projection_chart _ _ hu).1
  have hn : N =ᶠ[𝓝 t] fun u ↦ ContinuousLinearMap.id ℝ E - (chartRangeProjection F ∘ ψ) u :=
    hl.mono fun _ hu ↦ (A.normal_projection_chart _ _ hu).2
  obtain ⟨hp, hb⟩ := norm_deriv_chartRangeProjection_comp_le_curvature_speed
    (A.isOpen_V i) ((A.smooth i).of_le (by simp))
    (fun _ hw ↦ regular_immersion_fderiv_injective A i hw) hψ hz
  exact ⟨(hp.const_sub _).congr_of_eventuallyEq hn, by
    rw [hn.deriv_eq, (hp.hasDerivAt.const_sub _).deriv, norm_neg, he.deriv_eq]
    exact hb⟩

/-- Operator norm variation of the normal projection on an atlas curve.
No assumption that the whole path lies inside a single chart. -/
public theorem normalProjection_sub_le_length (hγ : ContMDiff IR IP ∞ γ)
    {u v : ℝ} (huv : u ≤ v)
    (hC : ∀ t ∈ Ioo u v, let i := A.chosenIdx (γ t)
      Real.sqrt (chartSecondFundamentalSq (A.G i) basis (A.sheetChart i (γ t))) ≤ C) :
    ‖(TauCeti.normalSubspace IP A.immersion (γ v)).starProjection -
      (TauCeti.normalSubspace IP A.immersion (γ u)).starProjection‖ ≤
      8 * C * ∫ t in u..v, ‖deriv (A.immersion ∘ γ) t‖ := by
  have hv := ((contMDiff_iff_contDiff.mp
    (A.contMDiff_immersion.comp hγ)).continuous_deriv (by simp)).norm
  have hh := A.normal_projection_deriv hγ
  rw [← intervalIntegral.integral_const_mul]
  exact norm_sub_le_integral_of_norm_deriv_le_of_le huv
    (fun t _ ↦ (hh t).1.continuousAt.continuousWithinAt)
    (fun t _ ↦ (hh t).1.differentiableWithinAt)
    (Eventually.of_forall fun t ht ↦ (hh t).2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hC t ht) (by norm_num)) (norm_nonneg _)))
    ((hv.const_mul _).intervalIntegrable u v)

/-- Choose isometric coordinates on the tangent plane at the base point. -/
public theorem exists_sliceProjection (y : A.manifold) :
    ∃ P : Submodule ℝ E, Pᗮ = TauCeti.normalSubspace IP A.immersion y ∧
      Nonempty (P ≃ₗᵢ[ℝ] ℂ) := by
  let L : Plane →L[ℝ] E := mfderiv IP 𝓘(ℝ, E) A.immersion y
  have hd : Module.finrank ℝ L.range = Module.finrank ℝ ℂ := by
    rw [LinearMap.finrank_range_of_inj (show Injective L.toLinearMap from
      A.injective_mfderiv_immersion y)]
    simp [Module.finrank_prod, Complex.finrank_real_complex]
  exact ⟨L.range, rfl, ⟨((stdOrthonormalBasis ℝ L.range).reindex (finCongr hd)).repr.trans
    (stdOrthonormalBasis ℝ ℂ).repr.symm⟩⟩

/-- For each level component choose the initial tangent plane. The
quantitative conclusion needs only small curvature times traversal length,
without any assumed comparison of different tangent spaces. -/
public theorem exists_winding_of_curvature_length (hW : A.HasLevelWindings q s a)
    (hC : 0 ≤ C)
    (hcurv : ∀ y : A.manifold, ‖A.immersion y - q‖ = s →
      let i := A.chosenIdx y
      Real.sqrt (chartSecondFundamentalSq (A.G i) basis (A.sheetChart i y)) ≤ C)
    (hs : 0 < s) (c : ConnectedComponents {y // atlasRadialSq A q y = s ^ 2 / 2}) :
    ∃ (γ : ℝ → A.manifold) (P : Submodule ℝ E) (e : P ≃ₗᵢ[ℝ] ℂ),
      ContMDiff IR IP ∞ γ ∧ Periodic γ (2 * Real.pi) ∧
      BijOn γ (Ioc 0 (2 * Real.pi)) (levelComponent c) ∧
      Pᗮ = TauCeti.normalSubspace IP A.immersion (γ 0) ∧
      let b := 8 * C * ∫ t in (0 : ℝ)..(2 * Real.pi), ‖deriv (A.immersion ∘ γ) t‖
      (∀ y ∈ levelComponent c,
        ‖Pᗮ.starProjection - (TauCeti.normalSubspace IP A.immersion y).starProjection‖ ≤ b) ∧
      ((a + b)^2 + b^2 ≤ 1 / 2 →
        ∃ k, HasSliceWinding A.immersion (levelComponent c) q (sliceProjection e) s
          (2 * Real.pi) (2 * ((a + b)^2 + b^2)) γ k) := by
  obtain ⟨γ, hγ, hper, hbij, hw⟩ := hW.2 c
  obtain ⟨P, hP, ⟨e⟩⟩ := A.exists_sliceProjection (γ 0)
  refine ⟨γ, P, e, hγ, hper, hbij, hP, ?_⟩
  intro b
  have hv := ((contMDiff_iff_contDiff.mp
    (A.contMDiff_immersion.comp hγ)).continuous_deriv (by simp)).norm
  have ht (y) (hy : y ∈ levelComponent c) :
      ‖Pᗮ.starProjection - (TauCeti.normalSubspace IP A.immersion y).starProjection‖ ≤ b := by
    obtain ⟨t, ht, rfl⟩ := hbij.surjOn hy
    have hh (u : ℝ) (hu : u ∈ Ioo 0 t) : ‖A.immersion (γ u) - q‖ = s := by
      obtain ⟨z, _, hz⟩ := hbij.mapsTo (show u ∈ Ioc 0 (2 * Real.pi) from
        ⟨hu.1, hu.2.le.trans ht.2⟩)
      rw [← hz]
      exact (sq_eq_sq₀ (norm_nonneg _) hs.le).mp
        ((div_left_inj₀ (by norm_num : (2:ℝ) ≠ 0)).mp z.property)
    rw [congrArg (fun K : Submodule ℝ E ↦ K.starProjection) hP, norm_sub_rev]
    refine (A.normalProjection_sub_le_length hγ ht.1.le
      (fun u hu ↦ hcurv _ (hh u hu))).trans ?_
    exact mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_interval le_rfl ht.1.le ht.2
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (hv.intervalIntegrable _ _)) (by positivity)
  exact ⟨ht, fun hb ↦ hw P e b hb ht⟩

/-- A level component cannot be a very short loop. If its length were
at most π times the radius, its tilt would be small, while one full turn
already requires more length than this. -/
public theorem exists_level_traversal_length_gt_pi_mul
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : EmbeddedShrinkerChartAtlas E) {C s a : ℝ} {q : E} (hW : A.HasLevelWindings q s a)
    (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hcurv : ∀ y : A.manifold, ‖A.immersion y - q‖ = s →
      let i := A.chosenIdx y
      Real.sqrt (chartSecondFundamentalSq (A.G i) basis (A.sheetChart i y)) ≤ C)
    (hs : 0 < s) (hsmall : a + 8 * C * (Real.pi * s) ≤ 1 / 4)
    (c : ConnectedComponents {y // atlasRadialSq A q y = s ^ 2 / 2}) :
    ∃ γ : ℝ → A.manifold, ContMDiff IR IP ∞ γ ∧ Periodic γ (2 * Real.pi) ∧
      BijOn γ (Ioc 0 (2 * Real.pi)) (levelComponent c) ∧
      Real.pi * s < ∫ t in (0 : ℝ)..(2 * Real.pi), ‖deriv (A.immersion ∘ γ) t‖ := by
  obtain ⟨γ, P, e, hγ, hp, hi, _, _, hw⟩ :=
    A.exists_winding_of_curvature_length hW hC hcurv hs c
  refine ⟨γ, hγ, hp, hi, ?_⟩
  by_contra! hle
  let L := ∫ t in (0 : ℝ)..(2 * Real.pi), ‖deriv (A.immersion ∘ γ) t‖
  have hL : 0 ≤ L := intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ norm_nonneg _
  let b := 8 * C * L
  have hb : 0 ≤ b := by unfold b; positivity
  have hs' : a + b ≤ 1 / 4 :=
    (add_le_add_right (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 8 * C)) a).trans hsmall
  have hsq : (a + b) ^ 2 + b ^ 2 ≤ 1 / 8 := by
    linarith only [pow_le_pow_left₀ (add_nonneg ha hb) hs' 2,
      pow_le_pow_left₀ hb (show b ≤ 1 / 4 by linarith) 2]
  obtain ⟨k, h⟩ := hw (hsq.trans (by norm_num))
  let W := s * (k.natAbs * (2 * Real.pi))
  have hk : 1 ≤ (k.natAbs : ℝ) := by exact_mod_cast h.positive
  have hW' : 2 * (Real.pi * s) ≤ W := by
    dsimp [W]
    linarith only [mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ Real.pi * s)]
  have hu : -(2 * ((a + b)^2 + b^2) * W) ≤ L - W := (abs_le.mp h.length).1
  have hb' := mul_le_mul_of_nonneg_right hsq (show 0 ≤ W by unfold W; positivity)
  change L ≤ _ at hle
  linarith only [hu, hb', hW', hle, show 0 < Real.pi * s by positivity]

end LeanGeometry.Ilmanen1995.EmbeddedShrinkerChartAtlas
