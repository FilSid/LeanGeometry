module

public import LeanGeometry.Ilmanen1995.PositiveDensityOfLowDefect
import LeanGeometry.Ilmanen1995.PrescribedZoomSpatialTangents
import LeanGeometry.Ilmanen1995.VagueCurvatureBudget
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Strong tangents of a low-defect limit

At a typical position–plane pair, each neighborhood of the mark controls
the mass of nearby sets up to an error of density zero. A secant outside
a fixed cone would then force positive nonradial mass in a spatial tangent.
The uniform lower area bound used at the moving endpoint comes from
the actual material slices.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]


/-- At almost every point of a submeasure, the ambient measure is
dominated by a multiple of the submeasure up to an error of density zero. -/
private theorem ae_domination_with_density_zero {μ σ : Measure E} [IsFiniteMeasureOnCompacts μ]
    (hle : σ ≤ μ) :
    ∀ᵐ x ∂σ, ∃ (n : ℕ) (B : Set E),
      (∀ A, MeasurableSet A → μ A ≤ (n : ℝ≥0∞) * σ A + μ (B ∩ A)) ∧
      Tendsto (fun r ↦ μ (B ∩ Metric.closedBall x r) / μ (Metric.closedBall x r))
        (𝓝[>] 0) (𝓝 0) := by
  let : IsFiniteMeasureOnCompacts σ := ⟨fun K hK ↦ (hle K).trans_lt hK.measure_lt_top⟩
  have hac := Measure.absolutelyContinuous_of_le hle
  let D (n : ℕ) := {z | (n : ℝ≥0∞)⁻¹ ≤ σ.rnDeriv μ z}
  have hm (n : ℕ) : MeasurableSet (D n) :=
    measurableSet_le measurable_const (Measure.measurable_rnDeriv _ _)
  have hd := ae_all_iff.2 fun n ↦ hac.ae_le
    (Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet μ (hm n).compl)
  filter_upwards [Measure.rnDeriv_pos hac, hd] with x hx hx'
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt (ENNReal.inv_ne_top.mpr hx.ne')
  have hn0 : (n : ℝ≥0∞) ≠ 0 := (bot_le.trans_lt hn).ne'
  refine ⟨n,(D n)ᶜ,?_,?_⟩
  · intro A hA
    have hlow : (n : ℝ≥0∞)⁻¹ * μ (A ∩ D n) ≤ σ A := by
      rw [← setLIntegral_const]
      exact (setLIntegral_mono' (hA.inter (hm n))
        (g := σ.rnDeriv μ) (fun _ hz ↦ hz.2)).trans
          ((Measure.setLIntegral_rnDeriv_le _).trans (measure_mono inter_subset_left))
    calc
      μ A = μ (A ∩ D n) + μ ((D n)ᶜ ∩ A) := by
        rw [inter_comm (D n)ᶜ, ← sdiff_eq, measure_inter_add_sdiff A (hm n)]
      _ ≤ _ := by
        have h := mul_le_mul_right hlow (n : ℝ≥0∞)
        rw [← mul_assoc, ENNReal.mul_inv_cancel hn0 (ENNReal.natCast_ne_top _), one_mul] at h
        exact add_le_add_left h _
  · have hxD : x ∈ D n := ENNReal.inv_le_iff_inv_le.mpr hn.le
    simpa only [indicator_of_notMem (show x ∉ (D n)ᶜ from not_not.mpr hxD)] using hx' n

private theorem ae_marked_area_domination (W : Measure (SurfaceVarifoldPoint E))
    [IsFiniteMeasureOnCompacts W] :
    ∀ᵐ q ∂W, ∀ U ∈ 𝓝 q.2, ∃ (n : ℕ) (B : Set E),
      (∀ A, MeasurableSet A → surfaceVarifoldMass W A ≤
        (n : ℝ≥0∞) * W (A ×ˢ U) + surfaceVarifoldMass W (B ∩ A)) ∧
      Tendsto (fun r ↦ surfaceVarifoldMass W (B ∩ Metric.closedBall q.1 r) /
        surfaceVarifoldMass W (Metric.closedBall q.1 r)) (𝓝[>] 0) (𝓝 0) := by
  let μ := surfaceVarifoldMass W
  let : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  have basis (U : TopologicalSpace.countableBasis (SurfacePlane E)) :
      ∀ᵐ q ∂W, q.2 ∈ (U : Set (SurfacePlane E)) → ∃ (n : ℕ) (B : Set E),
        (∀ A, MeasurableSet A → μ A ≤ (n : ℝ≥0∞) * W (A ×ˢ U.val) + μ (B ∩ A)) ∧
        Tendsto (fun r ↦ μ (B ∩ Metric.closedBall q.1 r) / μ (Metric.closedBall q.1 r))
          (𝓝[>] 0) (𝓝 0) := by
    let D := (Prod.snd : SurfaceVarifoldPoint E → SurfacePlane E) ⁻¹' U.val
    have hD : MeasurableSet D :=
      measurable_snd (TopologicalSpace.isOpen_of_mem_countableBasis U.property).measurableSet
    have hle : (W.restrict D).map Prod.fst ≤ μ :=
      Measure.map_mono Measure.restrict_le_self measurable_fst
    have h := ae_of_ae_map measurable_fst.aemeasurable (ae_domination_with_density_zero hle)
    refine (ae_restrict_iff' hD).mp ?_
    filter_upwards [h] with p hp
    obtain ⟨n,B,hB,hlim⟩ := hp
    refine ⟨n,B,fun A hA ↦ ?_,hlim⟩
    specialize hB A hA
    rw [Measure.map_apply measurable_fst hA, Measure.restrict_apply (measurable_fst hA)] at hB
    exact hB
  filter_upwards [ae_all_iff.2 basis] with q hq
  intro U hU
  obtain ⟨V,hV,hqV,hVU⟩ :=
    (TopologicalSpace.isBasis_countableBasis _).mem_nhds_iff.mp hU
  obtain ⟨n,B,hB,hlim⟩ := hq ⟨V,hV⟩ hqV
  refine ⟨n,B,fun A hA ↦ (hB A hA).trans ?_,hlim⟩
  exact add_le_add_left (mul_le_mul_right (measure_mono (prod_mono Subset.rfl hVU)) _) _

omit [SecondCountableTopology E] in
private theorem tendsto_rescaled_density_zero {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {x : E} (hx : x ∈ μ.support) {θ : ℝ}
    (hθ : Tendsto (fun r ↦ μ.real (Metric.ball x r) / (Real.pi * r^2))
      (𝓝[>] 0) (𝓝 θ))
    {B : Set E} (hB : Tendsto (fun r ↦ μ (B ∩ Metric.closedBall x r) /
      μ (Metric.closedBall x r)) (𝓝[>] 0) (𝓝 0))
    {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hz : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun i ↦ ENNReal.ofReal ((r i)⁻¹ ^ 2) *
      μ (B ∩ Metric.closedBall x (2 * r i))) atTop (𝓝 0) := by
  have hr' : Tendsto (fun i ↦ 2 * r i) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa using hz.const_mul 2
    exact .of_forall fun i ↦ mul_pos (by norm_num) (hr i)
  have hlim := ENNReal.tendsto_ofReal
    (tendsto_real_ball_parabolicAreaRescale_of_density μ x r hr hz hθ 3 (by norm_num))
  have h := ENNReal.Tendsto.mul (hB.comp hr') (.inr ENNReal.ofReal_ne_top)
    hlim (.inr ENNReal.zero_ne_top)
  rw [zero_mul] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ ↦ bot_le) (fun i ↦ ?_)
  let A := Metric.closedBall x (2 * r i)
  have hpos : 0 < μ A :=
    (Measure.mem_support_iff_forall _).mp hx _ (Metric.closedBall_mem_nhds _ (by have := hr i; positivity))
  have hf : μ A ≠ ∞ := measure_closedBall_lt_top.ne
  rw [measureReal_def, parabolicAreaRescale_ball x 0 (hr i), smul_zero, add_zero,
    ENNReal.ofReal_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)]
  have ha : A ⊆ Metric.ball x (r i * 3) :=
    Metric.closedBall_subset_ball (by linarith [hr i])
  change _ ≤ μ (B ∩ A) / μ A * (_ * μ (Metric.ball x (r i * 3)))
  rw [mul_left_comm]
  exact mul_le_mul_right (le_trans (ENNReal.div_mul_cancel hpos.ne' hf).symm.le
    (mul_le_mul_right (measure_mono ha) _)) _

omit [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
private theorem normal_change_le (P Q : SurfacePlane E) (u v : E) :
    ‖u - P.val u‖ ≤ ‖v - Q.val v‖ + ‖u - v‖ + dist Q P * ‖u‖ := by
  have h1 : ‖(u - Q.val u) - (v - Q.val v)‖ ≤ ‖u - v‖ := by
    rw [sub_sub_sub_comm, ← map_sub]
    exact norm_surfaceVarifoldNormalPosition_le (u - v,Q)
  have h2 : ‖(u - Q.val u) - (u - P.val u)‖ ≤ dist Q P * ‖u‖ := by
    rw [sub_sub_sub_cancel_left, norm_sub_rev, Subtype.dist_eq, dist_eq_norm]
    exact (Q.val-P.val).le_opNorm u
  refine (norm_le_norm_add_norm_sub (u-Q.val u) _).trans (add_le_add ?_ h2)
  rw [norm_sub_rev] at h1
  exact (norm_le_norm_add_norm_sub (v-Q.val v) _).trans (add_le_add le_rfl h1)

private def offRadial (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (δ : ℝ) : Set (SurfaceVarifoldPoint E) :=
  (Metric.closedBall 0 2 ×ˢ univ) ∩ {q | δ ≤ ‖surfaceVarifoldNormalPosition q‖}

omit [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
private theorem isCompact_offRadial (δ : ℝ) : IsCompact (offRadial E δ) :=
  ((isCompact_closedBall _ _).prod isCompact_univ).inter_right
    (isClosed_le continuous_const continuous_surfaceVarifoldNormalPosition.norm)

omit [SecondCountableTopology E] in
private theorem tendsto_offRadial_of_radial {W V : Measure (SurfaceVarifoldPoint E)}
    [IsFiniteMeasureOnCompacts W] [V.Regular] {x : E} {r : ℕ → ℝ} (hr : ∀ i, 0 < r i)
    (hconv : VagueMeasureTendsto (fun i ↦ parabolicSurfaceVarifoldRescale x (r i) W) atTop V)
    (hRad : ∀ᵐ q ∂V, q.2.val q.1 = q.1) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun i ↦ parabolicSurfaceVarifoldRescale x (r i) W (offRadial E δ))
      atTop (𝓝 0) := by
  let (i : ℕ) : IsFiniteMeasureOnCompacts (parabolicSurfaceVarifoldRescale x (r i) W) :=
    isFiniteMeasureOnCompacts_parabolicSurfaceVarifoldRescale x (hr i) W
  have h0 : V (offRadial E δ) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hRad] with q hq
    exact fun h ↦ hδ.not_ge (by simpa only [mem_ofPred_eq, surfaceVarifoldNormalPosition, hq, sub_self,
      norm_zero] using h.2)
  refine tendsto_order.mpr ⟨fun b hb ↦ (not_lt_of_ge bot_le hb).elim,fun b hb ↦ ?_⟩
  exact hconv.eventually_measure_compact_lt (isCompact_offRadial δ) (h0.trans_lt hb)

omit [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
private theorem ball_outside_cone_maps_offRadial {x z : E} {P : SurfacePlane E} {r δ : ℝ}
    (hr : 0 < r) (hz : ‖z-x‖ = r) (hδ : δ ≤ 1)
    (hbad : 3*δ*r ≤ ‖(z-x) - P.val (z-x)‖) :
    Metric.ball z (δ*r) ×ˢ Metric.ball P δ ⊆
      (fun q : SurfaceVarifoldPoint E ↦ (r⁻¹ • (q.1-x), q.2)) ⁻¹' offRadial E δ := by
  rintro ⟨y,Q⟩ ⟨hy,hQ⟩
  have ha : ‖y-z‖ < δ*r := by simpa [Metric.mem_ball, dist_eq_norm] using hy
  have hb : dist Q P < δ := hQ
  have hc : ‖y-x‖ ≤ 2*r := by
    have hd := mul_le_mul_of_nonneg_right hδ hr.le
    have h := dist_triangle y z x
    simp only [dist_eq_norm] at h
    linarith
  have hd := normal_change_le P Q (z-x) (y-x)
  rw [sub_sub_sub_cancel_right, norm_sub_rev z y, hz] at hd
  have he : δ*r ≤ ‖(y-x) - Q.val (y-x)‖ := by
    linarith [mul_lt_mul_of_pos_right hb hr]
  refine ⟨⟨?_, mem_univ _⟩,?_⟩
  · change r⁻¹ • (y-x) ∈ Metric.closedBall (0 : E) 2
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg
      (inv_nonneg.mpr hr.le), inv_mul_le_iff₀ hr, mul_comm]
    exact hc
  · change δ ≤ ‖r⁻¹ • (y-x) - Q.val (r⁻¹ • (y-x))‖
    rw [map_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
      le_inv_mul_iff₀ hr, mul_comm]
    exact he

omit [SecondCountableTopology E] in
private theorem rescaled_ball_mass_le_of_outside_cone {W : Measure (SurfaceVarifoldPoint E)}
    {x z : E} {P : SurfacePlane E} {r δ : ℝ} (hr : 0 < r) (hz : ‖z-x‖ = r)
    (hδ : δ ≤ 1) (hbad : 3*δ*r ≤ ‖(z-x) - P.val (z-x)‖) {n : ℕ} {B : Set E}
    (hdom : ∀ A, MeasurableSet A → surfaceVarifoldMass W A ≤
      (n : ℝ≥0∞) * W (A ×ˢ Metric.ball P δ) + surfaceVarifoldMass W (B ∩ A)) :
    ENNReal.ofReal (r⁻¹ ^ 2) * surfaceVarifoldMass W (Metric.ball z (δ*r)) ≤
      (n : ℝ≥0∞) * parabolicSurfaceVarifoldRescale x r W (offRadial E δ) +
      ENNReal.ofReal (r⁻¹ ^ 2) * surfaceVarifoldMass W (B ∩ Metric.closedBall x (2*r)) := by
  have hm : Measurable (fun q : SurfaceVarifoldPoint E ↦ (r⁻¹ • (q.1-x), q.2)) :=
    (measurable_const.smul (measurable_fst.sub_const x)).prodMk measurable_snd
  rw [parabolicSurfaceVarifoldRescale, smul_apply, smul_eq_mul,
    Measure.map_apply hm (isCompact_offRadial δ).isClosed.measurableSet]
  refine (mul_le_mul_right (hdom _ Metric.isOpen_ball.measurableSet) _).trans ?_
  rw [mul_add, mul_left_comm]
  refine add_le_add (mul_le_mul_right (mul_le_mul_right (measure_mono
    (ball_outside_cone_maps_offRadial hr hz hδ hbad)) _) _) ?_
  apply mul_le_mul_right (measure_mono (inter_subset_inter_right _ ?_)) _
  intro y hy
  rw [Metric.mem_closedBall]
  rw [← dist_eq_norm] at hz
  exact (dist_triangle y z x).trans (by
    linarith [Metric.mem_ball.mp hy, mul_le_mul_of_nonneg_right hδ hr.le])

/-- Every sufficiently short secant based at `x` and ending in `A`
lies in the prescribed cone about `P`. This includes all points of
the carrier in the cone estimate, even points of zero singleton mass. -/
@[expose] public def HasStrongSurfaceTangent (A : Set E) (x : E) (P : SurfacePlane E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ z in 𝓝 x, z ∈ A → ‖(z-x) - P.val (z-x)‖ ≤ ε * ‖z-x‖

local notation "Plane" => ℝ × ℝ

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [T2Space M] [SecondCountableTopology M] [BorelSpace M]
    [IsManifold 𝓘(ℝ,Plane) (↑(⊤ : ℕ∞)) M]

omit [SecondCountableTopology E] in
private theorem lower_rescaled_ball_of_vague_unit_defect
    (S : ℕ → ProperImmersedSurfaceSlice M E) (W : Measure (SurfaceVarifoldPoint E))
    [IsFiniteMeasureOnCompacts W]
    (hV : VagueMeasureTendsto (fun j ↦ (S j).varifold) atTop W)
    (hDef : ∀ R : ℝ, 0 < R →
      Tendsto (fun j ↦ (S j).defectLIntegral 1 R) atTop (𝓝 0))
    {z : E} (hz : z ∈ (surfaceVarifoldMass W).support) {r δ : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hsmall : δ*r ≤ 1) :
    ENNReal.ofReal (Real.pi / (128+(‖z‖+1)^2/2) * δ^2) ≤
      ENNReal.ofReal (r⁻¹ ^ 2) * surfaceVarifoldMass W (Metric.ball z (δ*r)) := by
  have h := ENNReal.ofReal_le_of_le_toReal
    (lower_ball_mass_of_vague_unit_defect S W hV hDef hz (mul_pos hδ hr) hsmall)
  refine le_trans ?_ (mul_le_mul_right h _)
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  apply le_of_eq
  congr 1
  field_simp

set_option maxHeartbeats 1000000 in
/-- At almost every point of the joint limit, the recorded plane controls
all secants of the spatial support. The limit need not be assumed rectifiable. -/
public theorem ae_strongSurfaceTangent_of_vague_unit_defect
    (S : ℕ → ProperImmersedSurfaceSlice M E) (W : Measure (SurfaceVarifoldPoint E))
    [IsFiniteMeasureOnCompacts W]
    (hV : VagueMeasureTendsto (fun j ↦ (S j).varifold) atTop W)
    (hDef : ∀ R : ℝ, 0 < R →
      Tendsto (fun j ↦ (S j).defectLIntegral 1 R) atTop (𝓝 0))
    (hW : IsWeakStaticSurfaceShrinker W) :
    ∀ᵐ q ∂W, HasStrongSurfaceTangent (surfaceVarifoldMass W).support q.1 q.2 := by
  let μ := surfaceVarifoldMass W
  let : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  have ha : ∀ᵐ q ∂W, q.1 ∈ μ.support :=
    ae_of_ae_map measurable_fst.aemeasurable (Measure.support_mem_ae (μ := μ))
  filter_upwards [ha,ae_marked_area_domination W] with q hx hdom
  obtain ⟨θ,_,hpos,hθ⟩ :=
    exists_positive_weakStaticShrinker_areaDensity_of_vague_unit_defect S W hV hDef hW hx
  intro ε hε
  by_contra hn
  have hfreq : ∃ᶠ z in 𝓝 q.1, z ∈ μ.support ∧ ε * ‖z-q.1‖ < ‖(z-q.1) - q.2.val (z-q.1)‖ :=
    (not_eventually.mp hn).mono fun _ hz ↦ by simpa only [not_imp,not_le] using hz
  obtain ⟨z,hz,hbad⟩ := exists_seq_forall_of_frequently hfreq
  let r (j : ℕ) := ‖z j - q.1‖
  have hr (j : ℕ) : 0 < r j := by
    apply norm_pos_iff.mpr
    intro he
    have h := (hbad j).2
    simp [he] at h
  have hzero : Tendsto r atTop (𝓝 0) := by simpa [r] using (hz.sub_const q.1).norm
  obtain ⟨φ,V,hφ,hreg,_,hconv,_,_,_,_,hRad,_⟩ :=
    exists_stationary_spatial_tangent_of_positive_density W hW q.1 r hr hzero hpos hθ
  let δ := min (ε / 3) 1
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨n,B,hB,herr⟩ := hdom _ (Metric.ball_mem_nhds q.2 hδ)
  have hleft : Tendsto (fun j ↦ ENNReal.ofReal
      (Real.pi / (128+(‖z (φ j)‖+1)^2/2) * δ^2)) atTop
        (𝓝 (ENNReal.ofReal (Real.pi / (128+(‖q.1‖+1)^2/2) * δ^2))) := by
    have hc : Continuous (fun y : E ↦ Real.pi / (128+(‖y‖+1)^2/2) * δ^2) :=
      (continuous_const.div (by fun_prop) (fun y ↦ by positivity)).mul continuous_const
    exact ENNReal.tendsto_ofReal (hc.continuousAt.tendsto.comp (hz.comp hφ.tendsto_atTop))
  have hc := tendsto_offRadial_of_radial (fun i ↦ hr (φ i)) hconv hRad hδ
  have he := tendsto_rescaled_density_zero hx hθ herr (fun i ↦ hr (φ i))
    (hzero.comp hφ.tendsto_atTop)
  have hright := (ENNReal.Tendsto.const_mul hc (.inr (ENNReal.natCast_ne_top n))).add he
  rw [mul_zero,zero_add] at hright
  apply (ENNReal.ofReal_pos.mpr (show 0 < Real.pi / (128+(‖q.1‖+1)^2/2) * δ^2 by
    positivity)).not_ge
  apply le_of_tendsto_of_tendsto hleft hright
  have hsmall := (hzero.comp hφ.tendsto_atTop).const_mul δ
  rw [mul_zero] at hsmall
  filter_upwards [hsmall.eventually_lt_const zero_lt_one] with j hj
  have hbd : 3*δ*r (φ j) ≤ ‖(z (φ j)-q.1) - q.2.val (z (φ j)-q.1)‖ :=
    (mul_le_mul_of_nonneg_right (by linarith [show δ ≤ ε/3 from min_le_left _ _])
      (hr (φ j)).le).trans (hbad (φ j)).2.le
  exact (lower_rescaled_ball_of_vague_unit_defect S W hV hDef (hbad (φ j)).1 (hr (φ j))
    hδ hj.le).trans (rescaled_ball_mass_le_of_outside_cone (hr (φ j)) rfl (min_le_right _ _) hbd hB)

end LeanGeometry.Ilmanen1995
