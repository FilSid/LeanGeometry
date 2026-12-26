module

public import LeanGeometry.Ilmanen1995.LocalWeakShrinkerGraphs
public import LeanGeometry.Ilmanen1995.SmoothShrinkerChart
public import LeanGeometry.Ilmanen1995.SmallTangentGraphs
public import LeanGeometry.Ilmanen1995.UnitComponentArea
import all LeanGeometry.Ilmanen1995.WeakShrinkerChart
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Crossing-safe marked chart measures and local `C^∞` shrinker graphs -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Strong tangent planes pass downward to subsets containing the base point. -/
public theorem HasStrongSurfaceTangent.mono {A B : Set E} {x : E} {P : SurfacePlane E}
    (h : HasStrongSurfaceTangent B x P) (hAB : A ⊆ B) :
    HasStrongSurfaceTangent A x P :=
  fun ε hε ↦ (h ε hε).mono fun _ hz hzA ↦ hz (hAB hzA)

/-- Pure-calculus uniqueness of the strong tangent plane at every parameter of
a `C¹` projected surface chart, requiring no ambient PDE or varifold structure. -/
public theorem IsProjectedSurfaceChart.unique_strong_tangent
    {A U : Set E} {p : E →L[ℝ] Plane} {V : Set Plane} {G : Plane → E}
    (h : IsProjectedSurfaceChart A U p V G) {a : Plane} (ha : a ∈ V)
    (Q : SurfacePlane E) :
    HasStrongSurfaceTangent A (G a) Q ↔
      Q = chartSurfacePlane G a (h.regular.2.2 a ha).2.2.2 := by
  refine ⟨fun hQ ↦ ?_, fun hEq ↦ hEq ▸ h.strong_tangent ha⟩
  obtain ⟨K, hK, hQproj⟩ := Q.property
  let T := Submodule.span ℝ (range (fun i ↦ fderiv ℝ G a (frame i)))
  have hTdim : Module.finrank ℝ T = 2 := by
    simpa only [T, Fintype.card_fin] using finrank_span_eq_card (h.regular.2.2 a ha).2.2.2
  have hRange : LinearMap.range (fderiv ℝ G a).toLinearMap ≤ K := by
    rintro _ ⟨u, rfl⟩
    apply Submodule.starProjection_eq_self_iff.mp
    rw [hQproj]
    have hDiff : HasFDerivAt G (fderiv ℝ G a) a :=
      (h.2.2.2.2.contDiffAt (h.2.1.mem_nhds ha)).differentiableAt_one.hasFDerivAt
    let γ (t : ℝ) := G (a + t • u)
    have hLin : HasDerivAt (fun t : ℝ ↦ a + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add a
    have hDiff0 : HasFDerivAt G (fderiv ℝ G a) (a + (0 : ℝ) • u) := by simpa using hDiff
    have hγ : HasDerivAt γ (fderiv ℝ G a u) 0 := hDiff0.comp_hasDerivAt (0 : ℝ) hLin
    have hSec : Tendsto (fun t : ℝ ↦ t⁻¹ • (γ t - G a)) (𝓝[>] 0) (𝓝 (fderiv ℝ G a u)) := by
      simpa [γ, slope_def_module] using hγ.tendsto_slope_zero_right
    have hγCont : Tendsto γ (𝓝[>] 0) (𝓝 (G a)) := by
      simpa [γ] using (hγ.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
    have hPath : ∀ᶠ t : ℝ in 𝓝[>] 0, a + t • u ∈ V :=
      (hLin.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).eventually
          (by simpa using h.2.1.mem_nhds ha)
    let w := fderiv ℝ G a u
    have hEps (ε : ℝ) (hε : 0 < ε) : ‖w - Q.val w‖ ≤ ε * ‖w‖ := by
      have hLHS : Tendsto (fun t : ℝ ↦ ‖t⁻¹ • (γ t - G a) - Q.val (t⁻¹ • (γ t - G a))‖)
          (𝓝[>] 0) (𝓝 ‖w - Q.val w‖) :=
        ((continuous_id.sub Q.val.continuous).norm.tendsto w).comp hSec
      have hRHS : Tendsto (fun t : ℝ ↦ ε * ‖t⁻¹ • (γ t - G a)‖)
          (𝓝[>] 0) (𝓝 (ε * ‖w‖)) :=
        ((continuous_const.mul continuous_norm).tendsto w).comp hSec
      refine le_of_tendsto_of_tendsto hLHS hRHS ?_
      filter_upwards [self_mem_nhdsWithin, hPath, hγCont.eventually (hQ ε hε)] with t ht htv hqt
      have ht' : 0 < t := ht
      have hmemA : γ t ∈ A := (h.regular.2.2 _ htv).1.1
      have h1 := mul_le_mul_of_nonneg_left (hqt hmemA) (inv_nonneg.mpr ht'.le)
      rw [map_smul, ← smul_sub, norm_smul, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr ht'.le)]
      linarith
    have hZero : ‖w - Q.val w‖ ≤ 0 := by
      have ht0 : Tendsto (fun ε : ℝ ↦ ε * ‖w‖) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_id.mono_left
          (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).mul_const ‖w‖
      refine ge_of_tendsto ht0 ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε using hEps ε hε
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp hZero)).symm
  have hTK : T ≤ K := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hRange ⟨frame i, rfl⟩)
  have hEq : T = K := Submodule.eq_of_le_of_finrank_eq hTK (hTdim.trans hK.symm)
  apply Subtype.ext
  change Q.val = T.starProjection
  rw [← hQproj, hEq]

variable [MeasurableSpace E] [BorelSpace E]

/-- Over a projected surface chart of a submeasure `Z`'s support, the marked
planes of `Z` agree almost everywhere with the chart's tangent planes, even if
the ambient measure `W` has crossings elsewhere in `U`. -/
public theorem HasSurfaceTangentGraph.ae_submeasure_projected_chart
    {W Z : Measure (SurfaceVarifoldPoint E)} {A U : Set E} {θ : E → ℝ}
    {τ : A → SurfacePlane E} {p : E →L[ℝ] Plane} {V : Set Plane} {G : Plane → E}
    (hg : HasSurfaceTangentGraph W A θ τ)
    (hl : Z.restrict (Prod.fst ⁻¹' U) ≤ W)
    (h : IsProjectedSurfaceChart (surfaceVarifoldMass Z).support U p V G) :
    ∀ᵐ q ∂Z.restrict (Prod.fst ⁻¹' U), ∃ a : V, q.1 = G a ∧
      q.2 = chartSurfacePlane G a (h.regular.2.2 a a.property).2.2.2 := by
  let Z₁ := Z.restrict (Prod.fst ⁻¹' U)
  have hZ₁ : Z₁ = ((surfaceVarifoldMass Z₁).comap (Subtype.val : A → E)).map
      (fun y ↦ (y.val, τ y)) := hg.submeasure_marked hl
  obtain ⟨_, hAm, _, hτ, _, _, _, _, _, _, _, ht, _⟩ := hg
  have hMassEq : surfaceVarifoldMass Z₁ = (surfaceVarifoldMass Z).restrict U :=
    (Measure.restrict_map measurable_fst h.1.measurableSet).symm
  have hSubSupp : (surfaceVarifoldMass Z).support ∩ U ⊆ (surfaceVarifoldMass W).support := by
    rintro x ⟨hxZ, hxU⟩
    rw [Metric.nhds_basis_ball.mem_measureSupport] at hxZ ⊢
    obtain ⟨r₀, hr₀, hr₀U⟩ := Metric.isOpen_iff.mp h.1 x hxU
    intro r hr
    have hm : 0 < surfaceVarifoldMass Z (Metric.ball x (min r r₀)) :=
      hxZ _ (lt_min hr hr₀)
    have hsub₁ : Metric.ball x (min r r₀) ⊆ U :=
      (Metric.ball_subset_ball (min_le_right _ _)).trans hr₀U
    have hsub₂ : Metric.ball x (min r r₀) ⊆ Metric.ball x r :=
      Metric.ball_subset_ball (min_le_left _ _)
    have hle : surfaceVarifoldMass Z (Metric.ball x (min r r₀)) ≤
        surfaceVarifoldMass W (Metric.ball x r) := by
      calc
        surfaceVarifoldMass Z (Metric.ball x (min r r₀))
          = (surfaceVarifoldMass Z).restrict U (Metric.ball x (min r r₀)) := by
            rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet,
              inter_eq_self_of_subset_left hsub₁]
        _ = surfaceVarifoldMass Z₁ (Metric.ball x (min r r₀)) := by rw [hMassEq]
        _ ≤ surfaceVarifoldMass W (Metric.ball x (min r r₀)) :=
            Measure.map_mono hl measurable_fst _
        _ ≤ surfaceVarifoldMass W (Metric.ball x r) := measure_mono hsub₂
    exact hm.trans_le hle
  have haeBase : ∀ᵐ x ∂surfaceVarifoldMass Z₁, x ∈ (surfaceVarifoldMass Z).support ∩ U := by
    rw [hMassEq]
    filter_upwards [ae_restrict_of_ae (Measure.support_mem_ae (μ := surfaceVarifoldMass Z)),
      ae_restrict_mem h.1.measurableSet] with x hxZ hxU using ⟨hxZ, hxU⟩
  have hemb := MeasurableEmbedding.subtype_coe hAm
  have haeA : ∀ᵐ b : A ∂(surfaceVarifoldMass Z₁).comap Subtype.val,
      b.val ∈ (surfaceVarifoldMass Z).support ∩ U := by
    rw [Filter.Eventually, mem_ae_iff, hemb.comap_apply]
    have hnull : surfaceVarifoldMass Z₁ ((surfaceVarifoldMass Z).support ∩ U)ᶜ = 0 :=
      mem_ae_iff.mp haeBase
    exact measure_mono_null (by
      rintro _ ⟨b, hb, rfl⟩
      exact hb) hnull
  have hf : Measurable (fun b : A ↦ (b.val, τ b)) := measurable_subtype_coe.prodMk hτ
  let : StandardBorelSpace A := hAm.standardBorel
  have hi : Injective (fun b : A ↦ (b.val, τ b)) :=
    fun _ _ hEq ↦ Subtype.ext (congrArg Prod.fst hEq)
  change ∀ᵐ q ∂Z₁, _
  rw [hZ₁, (hf.measurableEmbedding hi).ae_map_iff]
  filter_upwards [haeA] with b hb
  obtain ⟨hpb, hGb⟩ := h.regular.1 b.val hb
  refine ⟨⟨p b.val, hpb⟩, hGb.symm, ?_⟩
  have hTanW : HasStrongSurfaceTangent (surfaceVarifoldMass W).support b.val (τ b) :=
    ((ht b).1 (τ b)).mpr rfl
  have hTanU : HasStrongSurfaceTangent ((surfaceVarifoldMass Z).support ∩ U) b.val (τ b) :=
    HasStrongSurfaceTangent.mono hTanW hSubSupp
  have hTanZ : HasStrongSurfaceTangent (surfaceVarifoldMass Z).support (G (p b.val)) (τ b) := by
    intro ε hε
    rw [hGb]
    filter_upwards [hTanU ε hε, h.1.mem_nhds hb.2] with z hz hzU hzZ
    exact hz ⟨hzZ, hzU⟩
  exact (h.unique_strong_tangent hpb (τ b)).mp hTanZ

/-- Both unweighted spatial mass and full position–plane measure of a
submeasure `Z` over a projected chart of its support, assuming constant spatial
Hausdorff weight `d` on `U`. -/
public theorem HasSurfaceTangentGraph.submeasure_restrict_marked_chart
    {W Z : Measure (SurfaceVarifoldPoint E)} {A U : Set E} {θ : E → ℝ}
    {τ : A → SurfacePlane E} {p : E →L[ℝ] Plane} {V : Set Plane} {G : Plane → E}
    {d : ℝ}
    (hg : HasSurfaceTangentGraph W A θ τ)
    (hl : Z.restrict (Prod.fst ⁻¹' U) ≤ W)
    (h : IsProjectedSurfaceChart (surfaceVarifoldMass Z).support U p V G)
    (harea : (surfaceVarifoldMass Z).restrict U =
      ENNReal.ofReal d • (μHE[2] : Measure E).restrict ((surfaceVarifoldMass Z).support ∩ U)) :
    (surfaceVarifoldMass Z).restrict U = ENNReal.ofReal d •
      ((volume.withDensity (coareaAreaDensity G V)).restrict V).map G ∧
    Z.restrict (Prod.fst ⁻¹' U) = ENNReal.ofReal d •
      ((volume.withDensity (coareaAreaDensity G V)).comap (Subtype.val : V → Plane)).map
        h.marked := by
  have hMass : (surfaceVarifoldMass Z).restrict U = ENNReal.ofReal d •
      ((volume.withDensity (coareaAreaDensity G V)).restrict V).map G := by
    rw [harea, h.area]
  refine ⟨hMass, ?_⟩
  let ν := volume.withDensity (coareaAreaDensity G V)
  have hi : AEMeasurable G (ν.restrict V) :=
    h.2.2.2.2.continuousOn.aemeasurable h.2.1.measurableSet
  have hj := h.continuous_marked.measurable
  have he := MeasurableEmbedding.subtype_coe h.2.1.measurableSet
  ext S hs
  let B := Subtype.val '' (h.marked ⁻¹' S)
  have hb : MeasurableSet B := he.measurableSet_image.mpr (hj hs)
  have hs' : MeasurableSet (p ⁻¹' B) := p.measurable hb
  have heq : (G ⁻¹' (p ⁻¹' B)) ∩ V = B := by
    ext z
    constructor
    · rintro ⟨hz, hv⟩
      change p (G z) ∈ B at hz
      rwa [h.2.2.2.1 z hv] at hz
    · intro hz
      have hv : z ∈ V := by obtain ⟨a, _, rfl⟩ := hz; exact a.property
      exact ⟨show p (G z) ∈ B from (h.2.2.2.1 z hv).symm ▸ hz, hv⟩
  have hh : S =ᵐ[Z.restrict (Prod.fst ⁻¹' U)] Prod.fst ⁻¹' (p ⁻¹' B) := by
    filter_upwards [hg.ae_submeasure_projected_chart hl h] with q hq
    obtain ⟨a, ha, hm'⟩ := hq
    have eq : q = h.marked a := Prod.ext ha hm'
    change q ∈ S ↔ p q.1 ∈ B
    rw [ha, h.2.2.2.1 _ a.property, eq]
    refine ⟨fun hmem ↦ ⟨a, hmem, rfl⟩, ?_⟩
    rintro ⟨a', ha', ha''⟩
    exact (Subtype.ext ha'' : a' = a) ▸ (show h.marked a' ∈ S from ha')
  rw [measure_congr hh, ← Measure.map_apply measurable_fst hs',
    ← Measure.restrict_map measurable_fst h.1.measurableSet]
  change (surfaceVarifoldMass Z).restrict U (p ⁻¹' B) = _
  rw [hMass, smul_apply, Measure.map_apply_of_aemeasurable hi hs',
    Measure.restrict_apply' h.2.1.measurableSet, heq, smul_apply, Measure.map_apply hj hs,
    Measure.comap_apply _ he.injective (fun _ hh' ↦ he.measurableSet_image.mpr hh') _ (hj hs)]

/-- Pull the local weak ambient shrinker equation `IsWeakStaticSurfaceShrinkerOn Z U₀`
back to a projected chart `(V, G)` over `U ⊆ U₀` for any submeasure `Z` of `W`
with constant positive Hausdorff weight `d > 0` on `U`. -/
public theorem IsWeakStaticSurfaceShrinkerOn.weak_shrinker_chart_of_submeasure
    {W Z : Measure (SurfaceVarifoldPoint E)} {A U₀ U : Set E} {θ : E → ℝ}
    {τ : A → SurfacePlane E} {p : E →L[ℝ] Plane} {V : Set Plane} {G : Plane → E}
    {d : ℝ}
    (hZ : IsWeakStaticSurfaceShrinkerOn Z U₀) (hUU₀ : U ⊆ U₀)
    (hg : HasSurfaceTangentGraph W A θ τ)
    (hl : Z.restrict (Prod.fst ⁻¹' U) ≤ W)
    (h : IsProjectedSurfaceChart (surfaceVarifoldMass Z).support U p V G)
    (hd : 0 < d)
    (harea : (surfaceVarifoldMass Z).restrict U =
      ENNReal.ofReal d • (μHE[2] : Measure E).restrict ((surfaceVarifoldMass Z).support ∩ U)) :
    IsWeakShrinkerChartOn V G := by
  let := hZ.1
  have hMarked := (hg.submeasure_restrict_marked_chart hl h harea).2
  let ν := volume.withDensity (coareaAreaDensity G V)
  let ι := (Subtype.val : V → Plane)
  have hi : MeasurableEmbedding ι := MeasurableEmbedding.subtype_coe h.2.1.measurableSet
  have heq : (ν.comap ι).map ι = ν := by
    rw [hi.map_comap, Subtype.range_coe_subtype]
    simp only [ofPred_mem_eq]
    unfold ν coareaAreaDensity
    rw [withDensity_indicator h.2.1.measurableSet, restrict_withDensity h.2.1.measurableSet,
      Measure.restrict_restrict h.2.1.measurableSet, inter_self]
  have hIntEq {f : SurfaceVarifoldPoint E → ℝ} {g : Plane → ℝ}
      (hf : Continuous f) (hc : HasCompactSupport f)
      (hs : ∀ q, q.1 ∉ U → f q = 0) (he : ∀ a : V, f (h.marked a) = g a) :
      Integrable g ν ∧ (∫ q, f q ∂Z) = d * ∫ a, g a ∂ν := by
    have hf' : Integrable f (Z.restrict (Prod.fst ⁻¹' U)) :=
      (hf.integrable_of_hasCompactSupport hc).restrict
    rw [hMarked, integrable_smul_measure (ENNReal.ofReal_pos.mpr hd).ne'
      ENNReal.ofReal_ne_top, integrable_map_measure hf.aestronglyMeasurable
        h.continuous_marked.measurable.aemeasurable] at hf'
    refine ⟨?_, ?_⟩
    · rw [← heq, hi.integrable_map_iff]
      exact hf'.congr (Eventually.of_forall he)
    · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Prod.fst ⁻¹' U) hs,
        hMarked, integral_smul_measure, ENNReal.toReal_ofReal hd.le, smul_eq_mul,
        integral_map h.continuous_marked.measurable.aemeasurable hf.aestronglyMeasurable]
      congr 1
      exact (integral_congr_ae (μ := ν.comap ι) (f := f ∘ h.marked) (g := g ∘ ι)
        (Eventually.of_forall he)).trans ((hi.integral_map g).symm.trans
          (congrArg (fun ρ ↦ ∫ a, g a ∂ρ) heq))
  intro X hX hc hs
  obtain ⟨Y, hY, hYc, hYs, he⟩ := h.lift_test hX hc hs
  obtain ⟨hdiv, hD⟩ := hIntEq (g := chartTangentDivergence G frame X)
    (continuous_surfaceVarifoldDivergence hY)
    (hasCompactSupport_surfaceVarifoldDivergence hYc)
    (fun q hq ↦ surfaceVarifoldDivergence_eq_zero_of_notMem_tsupport (fun ht ↦ hq (hYs ht)))
    (fun a ↦ (surfaceVarifoldDivergence_chartSurfacePlane_eq_chart
      (h.2.2.2.2.contDiffAt (h.2.1.mem_nhds a.property)).differentiableAt_one
      hY.contDiffAt.differentiableAt_one (h.regular.2.2 _ a.property).2.2.2).trans (by
        unfold chartTangentDivergence
        rw [(he.eventuallyEq_of_mem (h.2.1.mem_nhds a.property)).fderiv_eq]))
  obtain ⟨hpos, hP⟩ := hIntEq (g := fun z ↦ ⟪chartNormalPosition G frame 0 z, X z⟫_ℝ)
    (continuous_surfaceVarifoldDriftTest hY.continuous)
    (hasCompactSupport_surfaceVarifoldDriftTest hYc)
    (fun q hq ↦ by
      have hz : Y q.1 = 0 := notMem_support.mp (fun ht ↦ hq (hYs (subset_tsupport Y ht)))
      rw [surfaceVarifoldDriftTest, hz, inner_zero_right])
    (fun a ↦ by
      unfold chartNormalPosition
      rw [sub_zero, Submodule.starProjection_orthogonal_val, ← he a.property]
      rfl)
  refine ⟨hdiv, hpos, mul_left_cancel₀ hd.ne' ?_⟩
  rw [← hD, mul_left_comm, ← hP]
  exact hZ.2 Y hY hYc (hYs.trans hUU₀)

/-- Local interior `C^∞` self-shrinker graph construction around any interior
support point `x ∈ U₀` of a submeasure `Z` of `W` satisfying the local weak
shrinker equation on `U₀` with constant positive density `d > 0` and Hausdorff
area weight `d` on `U₀`. -/
public theorem IsWeakStaticSurfaceShrinkerOn.exists_smooth_chart_of_submeasure
    {W Z : Measure (SurfaceVarifoldPoint E)} {A U₀ : Set E} {θ : E → ℝ}
    {τ : A → SurfacePlane E} {x : E} {d : ℝ}
    (hZ : IsWeakStaticSurfaceShrinkerOn Z U₀) (hU₀ : IsOpen U₀)
    (hg : HasSurfaceTangentGraph W A θ τ)
    (hl : Z.restrict (Prod.fst ⁻¹' U₀) ≤ W)
    (hx : x ∈ (surfaceVarifoldMass Z).support ∩ U₀)
    (hd : 0 < d)
    (hden : ∀ y ∈ U₀, y ∈ (surfaceVarifoldMass Z).support →
      Tendsto (fun s ↦ (surfaceVarifoldMass Z).real (Metric.ball y s) / (Real.pi * s ^ 2))
        (𝓝[>] 0) (𝓝 d))
    (harea : (surfaceVarifoldMass Z).restrict U₀ =
      ENNReal.ofReal d • (μHE[2] : Measure E).restrict ((surfaceVarifoldMass Z).support ∩ U₀)) :
    ∃ (U : Set E) (p : E →L[ℝ] Plane) (V : Set Plane) (G : Plane → E) (K : ℝ)
      (h : IsProjectedSurfaceChart (surfaceVarifoldMass Z).support U p V G),
      x ∈ (surfaceVarifoldMass Z).support ∩ U ∧ U ⊆ U₀ ∧ 0 ≤ K ∧
      (∀ a ∈ V, ∀ b ∈ V, ‖fderiv ℝ G b - fderiv ℝ G a‖ ≤ K * Real.sqrt ‖b - a‖) ∧
      IsWeakShrinkerChartOn V G ∧ ContDiffOn ℝ ∞ G V ∧
      (∀ a ∈ V, chartShrinkerResidual 1 G frame 0 a = 0) ∧
      (∀ a (ha : a ∈ V), ∀ Q : SurfacePlane E,
        HasStrongSurfaceTangent (surfaceVarifoldMass Z).support (G a) Q ↔
          Q = chartSurfacePlane G a (h.regular.2.2 a ha).2.2.2) ∧
      (surfaceVarifoldMass Z).restrict U = ENNReal.ofReal d •
        ((volume.withDensity (coareaAreaDensity G V)).restrict V).map G ∧
      Z.restrict (Prod.fst ⁻¹' U) = ENNReal.ofReal d •
        ((volume.withDensity (coareaAreaDensity G V)).comap (Subtype.val : V → Plane)).map
          h.marked ∧
      ∃ H, HasTangentGraphBounds (surfaceVarifoldMass Z).support U x
        (LinearMap.range (fderiv ℝ G (p x)).toLinearMap) H := by
  have hden' : ∀ᶠ y in 𝓝 x, y ∈ (surfaceVarifoldMass Z).support →
      Tendsto (fun s ↦ (surfaceVarifoldMass Z).real (Metric.ball y s) / (Real.pi * s ^ 2))
        (𝓝[>] 0) (𝓝 d) := by
    filter_upwards [hU₀.mem_nhds hx.2] with y hy using hden y hy
  obtain ⟨L, U, r, K₀, F, _, hk₀, hxU, hUU₀, hOrth, hF1, _, _, hFK, _⟩ :=
    hZ.exists_c1_half_graph_of_constant_density (hU₀.mem_nhds hx.2) hx.1 hd hden'
  let e : Plane ≃L[ℝ] L := ContinuousLinearEquiv.ofFinrankEq
    (by simp [Module.finrank_prod, hOrth.1])
  obtain ⟨hj, hjK⟩ := hOrth.projected_chart hF1 e hk₀ hFK
  have hlU : Z.restrict (Prod.fst ⁻¹' U) ≤ W :=
    (Measure.restrict_mono (preimage_mono hUU₀) le_rfl).trans hl
  have hareaU : (surfaceVarifoldMass Z).restrict U =
      ENNReal.ofReal d • (μHE[2] : Measure E).restrict ((surfaceVarifoldMass Z).support ∩ U) := by
    have hUeq : U = U ∩ U₀ := (inter_eq_self_of_subset_left hUU₀).symm
    conv_lhs => rw [hUeq, ← Measure.restrict_restrict hj.1.measurableSet, harea]
    rw [Measure.restrict_smul, Measure.restrict_restrict hj.1.measurableSet,
      inter_left_comm U, inter_eq_self_of_subset_left hUU₀]
  have hw := hZ.weak_shrinker_chart_of_submeasure hUU₀ hg hlU hj hd hareaU
  obtain ⟨hc, hs⟩ := hw.smooth_of_projected hj (by positivity) hjK
  obtain ⟨hMass, hMark⟩ := hg.submeasure_restrict_marked_chart hlU hj hareaU
  exact ⟨U, _, _, _, _, hj, ⟨hx.1, hxU⟩, hUU₀, by positivity, hjK, hw, hc, hs,
    fun a ha ↦ hj.unique_strong_tangent ha, hMass, hMark, hj.tangent_graph hc ⟨hx.1, hxU⟩⟩

end LeanGeometry.Ilmanen1995
