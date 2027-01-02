module

public import LeanGeometry.Ilmanen1995.RegularCutFiniteCW
public import LeanGeometry.Ilmanen1995.RegularCutCollar
import LeanGeometry.Ilmanen1995.MaterialKernelCompactMass
import LeanGeometry.Ilmanen1995.RelativeProperCutGraph
import LeanGeometry.Ilmanen1995.RelativeCutAreaTransport
import LeanGeometry.Ilmanen1995.IsometricChartCurvature
import LeanGeometry.Ilmanen1995.GraphFaceFrontier
import LeanGeometry.Ilmanen1995.SequentialClippedGaussCuts
import all LeanGeometry.Ilmanen1995.ScaledRegularCut
import all LeanGeometry.Ilmanen1995.RegularAnnularCuts
import all LeanGeometry.Ilmanen1995.SmallBoundaryCostSelection
import all LeanGeometry.Ilmanen1995.RegularBallFluxIdentity
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Isolating one component for a regular material cut

An extra height coordinate separates the selected component from the other
sheets in the cutting ball. The auxiliary graph is proper on the entire
material manifold and is an isometric copy of the original immersion on
the selected component. The annular cut argument only needs area and
curvature estimates in that copy.
-/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Filter Function MeasureTheory Set Topology
open scoped ContDiff Manifold ENNReal

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : ProperImmersedSurfaceSlice M E}
    {y : E} {a δ : ℝ}

local notation "Ext" => WithLp 2 (E × ℝ)

private theorem graph_smooth_in_charts {X : M → Ext} (hX : ContMDiff IP 𝓘(ℝ, Ext) ∞ X)
    (S : ProperImmersedSurfaceSlice M E) (i : ℕ) :
    ContDiffOn ℝ 2 (X ∘ S.inverse i) (S.charts i).target := by
  have h := (hX.comp_contMDiffOn (S.chartSmooth i)).contDiffOn
  exact (h.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).congr
    (fun _ hz ↦ congrArg X (S.inverse_eq _ hz))

private theorem graph_frame_independent {X : M → Ext} (hX : ContMDiff IP 𝓘(ℝ, Ext) ∞ X)
    (hproj : WithLp.fstL 2 ℝ E ℝ ∘ X = S.position) (i : ℕ)
    {z : Plane} (hz : z ∈ (S.charts i).target) :
    LinearIndependent ℝ (fun j ↦ fderiv ℝ (X ∘ S.inverse i) z (frame j)) := by
  let P := WithLp.fstL 2 ℝ E ℝ
  have hd := ((graph_smooth_in_charts hX S i).differentiableOn (by decide)).differentiableAt
    ((S.charts i).open_target.mem_nhds hz)
  have hD (v : Plane) : P (fderiv ℝ (X ∘ S.inverse i) z v) =
      fderiv ℝ (S.position ∘ S.inverse i) z v := by
    rw [← hproj]
    exact (DFunLike.congr_fun (P.hasFDerivAt.comp z hd.hasFDerivAt).fderiv v).symm
  apply LinearIndependent.of_comp P.toLinearMap
  change LinearIndependent ℝ (fun j ↦ P (fderiv ℝ (X ∘ S.inverse i) z (frame j)))
  simp only [hD]
  exact S.frameIndependent i z hz

variable [T2Space M] [BorelSpace M]

private theorem exists_graph_slice {X : M → Ext} (hX : ContMDiff IP 𝓘(ℝ, Ext) ∞ X)
    (hproj : WithLp.fstL 2 ℝ E ℝ ∘ X = S.position) :
    ∃ T : ProperImmersedSurfaceSlice M Ext,
      T.position = X ∧ T.charts = S.charts ∧ T.inverse = S.inverse := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Plane M
  have hp : IsProperMap X := isProperMap_of_comp_of_t2 hX.continuous
    (WithLp.fstL 2 ℝ E ℝ).continuous (hproj.symm ▸ S.proper)
  have hF (i : ℕ) : ContDiffOn ℝ 1 (fun z : ℝ × Plane ↦ X (S.inverse i z.2))
      ((univ : Set ℝ) ×ˢ (S.charts i).target) :=
    ((graph_smooth_in_charts hX S i).of_le (by decide)).comp contDiff_snd.contDiffOn
      (fun _ hz ↦ hz.2)
  have hCover : (⋃ i, (S.charts i).source) = univ :=
    eq_univ_of_forall fun x ↦ mem_iUnion.mpr (S.cover x)
  obtain ⟨μ, _, hChart, hMass⟩ := exists_material_gramArea_kernel_restrict_compactMass isOpen_univ
    S.charts hCover (fun i j ↦ (S.transitions i j).of_le (by decide))
    S.inverse S.inverseMeasurable S.inverse_eq (fun (_, x) ↦ X x) hF
  let T : ProperImmersedSurfaceSlice M Ext :=
    { charts := S.charts
      inverse := S.inverse
      cover := S.cover
      position := X
      proper := hp
      chartSmooth := S.chartSmooth
      inverseMeasurable := S.inverseMeasurable
      inverse_eq := S.inverse_eq
      transitions := S.transitions
      smooth := graph_smooth_in_charts hX S
      frameIndependent := fun i _ hz ↦ graph_frame_independent hX hproj i hz
      area := μ 0
      area_compact_finite :=
        isFiniteMeasureOnCompacts_of_uniform_material_mass hMass (mem_univ (0 : ℝ))
      area_chart := hChart 0 (mem_univ _) }
  exact ⟨T, rfl, rfl, rfl⟩

omit [T2Space M] [BorelSpace M] in
private theorem graph_curvature_eq [FiniteDimensional ℝ E] {U : Set M}
    (hU : IsOpen U) {T : ProperImmersedSurfaceSlice M Ext}
    (hX : EqOn T.position (orthogonalInclusion ∘ S.position) U)
    (hcharts : T.charts = S.charts) (hinv : T.inverse = S.inverse) :
    EqOn T.secondFundamentalSq S.secondFundamentalSq U := by
  intro z hz
  obtain ⟨i, hi⟩ := S.cover z
  have ht : z ∈ (T.charts i).source := hcharts.symm ▸ hi
  have hv := (S.charts i).map_source hi
  have hc : ContinuousAt (S.inverse i) (S.charts i z) :=
    ((S.charts i).continuousOn_symm.congr (S.inverse_eq i)).continuousAt
      ((S.charts i).open_target.mem_nhds hv)
  have he : S.inverse i (S.charts i z) = z :=
    (S.inverse_eq i hv).trans ((S.charts i).left_inv hi)
  have hg : T.position ∘ S.inverse i =ᶠ[𝓝 (S.charts i z)]
      orthogonalInclusion ∘ (S.position ∘ S.inverse i) :=
    (hc.eventually_mem (hU.mem_nhds (he.symm ▸ hz))).mono fun _ hw ↦ hX hw
  rw [T.secondFundamentalSq_eq_chart ht, S.secondFundamentalSq_eq_chart hi, hcharts, hinv]
  exact chartSecondFundamentalSq_linearIsometry_of_eventuallyEq orthogonalInclusion
    ((S.smooth i).contDiffAt ((S.charts i).open_target.mem_nhds hv)) hg _

variable [SecondCountableTopology M] [IsManifold IP ∞ M]

private theorem exists_separating_graph [FiniteDimensional ℝ E]
    (hS : ContMDiff IP 𝓘(ℝ, E) ∞ S.position) {U : Set M} (hU : IsOpen U)
    (ha : 0 < a) (hsep : closure U ∩ S.position ⁻¹' Metric.closedBall y (a * 2) ⊆ U) :
    ∃ T : ProperImmersedSurfaceSlice M Ext,
      ContMDiff IP 𝓘(ℝ, Ext) ∞ T.position ∧
      (∀ z ∈ U, ‖T.position z - orthogonalInclusion y‖ = ‖S.position z - y‖) ∧
      (∀ z ∉ U, a * 2 < ‖T.position z - orthogonalInclusion y‖) ∧
      T.area.restrict U = S.area.restrict U ∧
      EqOn T.secondFundamentalSq S.secondFundamentalSq U := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Plane M
  have hd : Disjoint (closure U) (S.position ⁻¹' Metric.closedBall y (a * 2) \ U) :=
    disjoint_left.mpr fun _ hx hy ↦ hy.2 (hsep ⟨hx, hy.1⟩)
  obtain ⟨g, hg0, hg1, _⟩ := exists_contMDiffMap_zero_one_of_isClosed IP (n := ⊤)
    isClosed_closure ((Metric.isClosed_closedBall.preimage hS.continuous).sdiff hU) hd
  let X (z : M) := WithLp.toLp 2 (S.position z, a * 3 * g z)
  have hg : ContMDiff IP IR ∞ (fun z ↦ a * 3 * g z) :=
    (contDiff_const.mul contDiff_id).contMDiff.comp g.contMDiff
  have hx : ContMDiff IP 𝓘(ℝ, Ext) ∞ X :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.contDiff.contMDiff.comp (hS.prodMk_space hg)
  obtain ⟨T, hT, hcharts, hinv⟩ := exists_graph_slice (S := S) hx rfl
  have he : EqOn T.position (orthogonalInclusion ∘ S.position) U := by
    intro z hz
    rw [hT]
    unfold X
    rw [show g z = 0 from hg0 (subset_closure hz), mul_zero]
    rfl
  refine ⟨T, hT.symm ▸ hx, ?_, ?_, ?_, graph_curvature_eq hU he hcharts hinv⟩
  · intro z hz
    rw [he hz, comp_apply, ← orthogonalInclusion.map_sub, orthogonalInclusion.norm_map]
  · intro z hz
    rw [← sq_lt_sq₀ (by positivity) (norm_nonneg _), hT, WithLp.prod_norm_sq_eq_of_L2]
    change (a * 2) ^ 2 < ‖S.position z - y‖ ^ 2 + ‖a * 3 * g z - 0‖ ^ 2
    rw [sub_zero, Real.norm_eq_abs, sq_abs]
    by_cases h : z ∈ S.position ⁻¹' Metric.closedBall y (a * 2)
    · rw [show g z = 1 from hg1 ⟨h, hz⟩, mul_one]
      nlinarith [sq_nonneg ‖S.position z - y‖]
    · have hh : a * 2 < ‖S.position z - y‖ := by
        rw [← dist_eq_norm]
        exact lt_of_not_ge h
      exact ((sq_lt_sq₀ (by positivity) (norm_nonneg _)).mpr hh).trans_le
        (le_add_of_nonneg_right (sq_nonneg _))
  · symm
    apply restrict_materialGramArea_eq_of_isometric_on S.charts S.inverse S.inverseMeasurable
      S.inverse_eq S.cover orthogonalInclusion hU he
      (fun i ↦ (S.smooth i).differentiableOn (by decide)) S.area_chart
    intro i
    simpa only [hcharts, hinv] using T.area_chart i

variable [FiniteDimensional ℝ E]

private theorem unique_cut_component {X : Type*} [TopologicalSpace X] [ChartedSpace Plane X]
    {A B : Set X} (ht : HasMaterialCutTopology A B 1) :
    ∃ c : ConnectedComponents ↥A, materialComponent c = A := by
  obtain ⟨c, hc⟩ := Nat.card_eq_one_iff_exists.mp ht.2.2.2.1
  refine ⟨c, subset_antisymm ?_ (fun z hz ↦ ⟨⟨z, hz⟩, hc _, rfl⟩)⟩
  rintro _ ⟨z, _, rfl⟩
  exact z.property

omit [IsManifold IP ∞ M] in
private theorem finiteCWType_cut_of_one {r : ℝ} (hr : 0 ≤ r)
    (hreg : ∀ j x, x ∈ (S.charts j).source → ‖S.position x - y‖ ^ 2 = r ^ 2 →
      fderiv ℝ (fun z ↦ ‖S.position (S.inverse j z) - y‖ ^ 2) (S.charts j x) ≠ 0)
    (ht : HasMaterialCutTopology (S.position ⁻¹' Metric.closedBall y r)
      (S.position ⁻¹' Metric.sphere y r) 1) :
    TauCeti.FiniteCWType ↥(S.position ⁻¹' Metric.closedBall y r) := by
  obtain ⟨c, h⟩ := unique_cut_component ht
  exact h ▸ finiteCWType_materialComponent_of_regular_ball hr hreg c

section Zoom

variable [MeasurableSpace E] [BorelSpace E] [Nonempty M]

local notation "J" => Ioo (1 : ℝ) 2
local notation "outer" => S.position ⁻¹' Metric.closedBall y (a * 2)
local notation "shell" => (fun z ↦ ‖S.position z - y‖) ⁻¹' Ioo a (a * 2)

/-- Apply the annular cut argument at physical scale, intersecting the
full-measure conditions on the radius with a second regularity test. -/
private theorem scaled_regular_cut_of_shell
    (hS : ContMDiff IP 𝓘(ℝ, E) ∞ S.position) (ha : 0 < a)
    (hm : S.area.real (shell) < 4 * Real.pi * a ^ 2)
    (hA : ∀ r ∈ Ioo a (a * 2), 3 / 4 * Real.pi * r ^ 2 ≤
      S.area.real (S.position ⁻¹' Metric.ball y r))
    (hE : (32 : ℝ) ^ 3 * (∫ z in (outer), S.secondFundamentalSq z ∂S.area) < Real.pi / 16)
    {P : ℝ → Prop} (hP : ∀ᵐ u ∂volume.restrict (J), P u) :
    ∃ u ∈ (J), P u ∧
      HasMaterialCutTopology (S.position ⁻¹' Metric.closedBall y (a * u))
        (S.position ⁻¹' Metric.sphere y (a * u)) 1 ∧
      TauCeti.FiniteCWType ↥(S.position ⁻¹' Metric.closedBall y (a * u)) := by
  let Z := S.parabolicZoom y ha
  have hZ : ContMDiff IP 𝓘(ℝ, E) ∞ Z.position := by
    have hg : ContDiff ℝ ∞ (fun z : E ↦ a⁻¹ • (z - y)) :=
      (contDiff_id.sub contDiff_const).const_smul _
    exact hg.contMDiff.comp hS
  have h3 (j) : ContDiffOn ℝ 3 (Z.position ∘ Z.inverse j) (Z.charts j).target := by
    have h := (hZ.comp_contMDiffOn (Z.chartSmooth j)).contDiffOn
    exact (h.of_le (by simp : (3 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).congr
      (fun _ hz ↦ congrArg Z.position (Z.inverse_eq _ hz))
  have hL : 16 * (((1 : ℕ) : ℝ) + 1) ≤ 32 := by norm_num
  have hσ : Z.area.real ((fun z ↦ ‖Z.position z - 0‖) ⁻¹' (J)) <
      Real.pi * (3 * ((1 : ℕ) : ℝ) + 1) := by
    have heq : (fun z ↦ ‖Z.position z - 0‖) ⁻¹' (J) = (shell) := by
      ext z
      change ‖a⁻¹ • (S.position z - y) - 0‖ ∈ (J) ↔ ‖S.position z - y‖ ∈ Ioo a (a * 2)
      rw [sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le), mem_Ioo,
        lt_inv_mul_iff₀ ha, inv_mul_lt_iff₀ ha, mul_one, mem_Ioo]
    rw [heq]
    change (ENNReal.ofReal (a⁻¹ ^ 2) • S.area).real (shell) < _
    rw [measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (sq_nonneg _),
      inv_pow, inv_mul_eq_div, div_lt_iff₀ (sq_pos_of_pos ha)]
    exact hm.trans_eq (by push_cast; ring)
  have he : (32 : ℝ) ^ 3 * (∫ z in Z.position ⁻¹' Metric.closedBall 0 2,
      Z.secondFundamentalSq z ∂Z.area) < Real.pi / 16 := by
    rw [S.zoom_energy y ha 2, S.curvatureEnergyMeasure_real_apply_of_subset_isCompact
      measurableSet_closedBall Subset.rfl (isCompact_closedBall y (a * 2))]
    exact hE
  obtain ⟨K⟩ := Z.exists_radialCoareaKernel (y := 0) (R := 1) zero_lt_one
  have hSq : ContDiff ℝ ∞ (fun z : E ↦ ‖z - 0‖ ^ 2) :=
    (contDiff_id.sub contDiff_const).norm_sq ℝ
  have hρ : ContMDiff IP IR ∞ (fun z ↦ ‖Z.position z - 0‖ ^ 2) := hSq.contMDiff.comp hZ
  have hp := (sphere_flux_ae K).and (ae_restrict_of_ae
    (s := J) (K.ae_regularBallInputs (by simp : (∞ : ℕ∞ω) ≠ 0) hρ))
  obtain ⟨u, hu, ⟨⟨hf, hreg⟩, hp'⟩, hi, hErr, hB, hE'⟩ :=
    good_boundary_cost K (m := 1) hL hσ he (hp.and hP)
  obtain ⟨hFull, hReg, hLevel⟩ := hreg hu.1
  have hl : Real.pi * (((1 : ℕ) : ℝ) - 1 / 4) * u ^ 2 ≤
      Z.area.real (Z.position ⁻¹' Metric.closedBall 0 u) := by
    let := S.area_compact_finite
    have h : a * u ∈ Ioo a (a * 2) :=
      ⟨lt_mul_of_one_lt_right ha hu.1, mul_lt_mul_of_pos_left hu.2 ha⟩
    rw [S.zoom_closed y ha u]
    change _ ≤ (ENNReal.ofReal (a⁻¹ ^ 2) • S.area).real _
    rw [measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (sq_nonneg _),
      inv_pow, inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos ha)]
    exact (show _ = 3 / 4 * Real.pi * (a * u) ^ 2 by push_cast; ring).trans_le
      ((hA _ h).trans (measureReal_mono (preimage_mono Metric.ball_subset_closedBall)
        (S.proper.isCompact_preimage (isCompact_closedBall _ _)).measure_lt_top.ne))
  have ht := good_cut_of_bounds K (m := 1) hL he hl h3 hu hFull hReg hρ hLevel
    hf hi hErr hB hE'
  have hcw := finiteCWType_cut_of_one (zero_lt_one.trans hu.1).le hReg ht
  rw [S.zoom_closed y ha, S.zoom_sphere y ha] at ht
  rw [S.zoom_closed y ha] at hcw
  exact ⟨u, hu, hp', ht, hcw⟩

end Zoom

private theorem isolate_radius_set {M : Type*} {U : Set M} {f g : M → ℝ} {b : ℝ}
    (hin : ∀ z ∈ U, f z = g z) (hout : ∀ z ∉ U, b < f z)
    (p : ℝ → Prop) (hp : ∀ r, p r → r ≤ b) :
    {z | p (f z)} = U ∩ {z | p (g z)} := by
  ext z
  change p (f z) ↔ z ∈ U ∧ p (g z)
  by_cases hz : z ∈ U
  · rw [hin z hz, and_iff_right hz]
  · exact iff_of_false (fun h ↦ (hout z hz).not_ge (hp _ h)) (fun h ↦ hz h.1)

/-- Annular bounds on an open material region isolated from its complement
over the closed outer ball suffice for a regular one-component cut.
Regularity holds on every sheet of the original immersion. -/
public theorem exists_regular_cut_in_isolated_region [Nonempty M]
    (hS : ContMDiff IP 𝓘(ℝ, E) ∞ S.position) {U : Set M} (hU : IsOpen U) (ha : 0 < a)
    (hsep : closure U ∩ S.position ⁻¹' Metric.closedBall y (a * 2) ⊆ U)
    (hm : S.area.real (U ∩ (fun z ↦ ‖S.position z - y‖) ⁻¹' Ioo a (a * 2)) <
      4 * Real.pi * a ^ 2)
    (hA : ∀ r ∈ Ioo a (a * 2), 3 / 4 * Real.pi * r ^ 2 ≤
      S.area.real (U ∩ S.position ⁻¹' Metric.ball y r))
    (hE : (32 : ℝ) ^ 3 * (∫ z in U ∩ S.position ⁻¹' Metric.closedBall y (a * 2),
      S.secondFundamentalSq z ∂S.area) < Real.pi / 16) :
    ∃ r ∈ Ioo a (a * 2),
      (∀ j x, x ∈ (S.charts j).source → ‖S.position x - y‖ ^ 2 = r ^ 2 →
        fderiv ℝ (fun z ↦ ‖S.position (S.inverse j z) - y‖ ^ 2) (S.charts j x) ≠ 0) ∧
      HasMaterialCutTopology (U ∩ S.position ⁻¹' Metric.closedBall y r)
        (U ∩ S.position ⁻¹' Metric.sphere y r) 1 ∧
      TauCeti.FiniteCWType ↥(U ∩ S.position ⁻¹' Metric.closedBall y r) := by
  obtain ⟨T, hT, hin, hout, hμ, hχ⟩ := exists_separating_graph hS hU ha hsep
  let w := orthogonalInclusion y
  have hdist (z : M) (hz : z ∈ U) : dist (T.position z) w = dist (S.position z) y := by
    rw [dist_eq_norm, dist_eq_norm]
    exact hin z hz
  have hfar (z : M) (hz : z ∉ U) : a * 2 < dist (T.position z) w := by
    rw [dist_eq_norm]
    exact hout z hz
  have hclosed (r : ℝ) (hr : r ≤ a * 2) :
      T.position ⁻¹' Metric.closedBall w r = U ∩ S.position ⁻¹' Metric.closedBall y r :=
    isolate_radius_set hdist hfar (· ≤ r) (fun _ h ↦ h.trans hr)
  have harea (A : Set M) : T.area.real (U ∩ A) = S.area.real (U ∩ A) := by
    rw [inter_comm, ← measureReal_restrict_apply' hU.measurableSet, hμ,
      measureReal_restrict_apply' hU.measurableSet]
  have hm' : T.area.real ((fun z ↦ ‖T.position z - w‖) ⁻¹' Ioo a (a * 2)) <
      4 * Real.pi * a ^ 2 := by
    have heq : (fun z ↦ ‖T.position z - w‖) ⁻¹' Ioo a (a * 2) =
        U ∩ (fun z ↦ ‖S.position z - y‖) ⁻¹' Ioo a (a * 2) :=
      isolate_radius_set hin hout (· ∈ Ioo a (a * 2)) (fun _ h ↦ h.2.le)
    rwa [heq, harea]
  have hA' (r : ℝ) (hr : r ∈ Ioo a (a * 2)) :
      3 / 4 * Real.pi * r ^ 2 ≤ T.area.real (T.position ⁻¹' Metric.ball w r) := by
    have heq : T.position ⁻¹' Metric.ball w r = U ∩ S.position ⁻¹' Metric.ball y r :=
      isolate_radius_set hdist hfar (· < r) (fun _ h ↦ (h.trans hr.2).le)
    rw [heq, harea]
    exact hA r hr
  have hE' : (32 : ℝ) ^ 3 * (∫ z in T.position ⁻¹' Metric.closedBall w (a * 2),
      T.secondFundamentalSq z ∂T.area) < Real.pi / 16 := by
    rw [hclosed _ le_rfl, Measure.restrict_congr_mono inter_subset_left hμ]
    have hmeas : MeasurableSet (U ∩ S.position ⁻¹' Metric.closedBall y (a * 2)) :=
      hU.measurableSet.inter (Metric.isClosed_closedBall.preimage S.proper.continuous).measurableSet
    rw [setIntegral_congr_fun hmeas (hχ.mono inter_subset_left)]
    exact hE
  let : MeasurableSpace Ext := borel _
  let : BorelSpace Ext := ⟨rfl⟩
  obtain ⟨u, hu, hreg, ht, hcw⟩ := scaled_regular_cut_of_shell hT ha hm' hA' hE'
    (S.ae_sqRadius_regular_in_original_charts y ha)
  have hr : a * u ∈ Ioo a (a * 2) :=
    ⟨lt_mul_of_one_lt_right ha hu.1, mul_lt_mul_of_pos_left hu.2 ha⟩
  have hsph : T.position ⁻¹' Metric.sphere w (a * u) =
      U ∩ S.position ⁻¹' Metric.sphere y (a * u) :=
    isolate_radius_set hdist hfar (· = a * u) (fun _ h ↦ h.trans_le hr.2.le)
  rw [hclosed _ hr.2.le, hsph] at ht
  rw [hclosed _ hr.2.le] at hcw
  refine ⟨a * u, hr, ?_, ht, hcw⟩
  intro i z hz he
  have hv := (S.charts i).map_source hz
  apply hreg i _ hv
  rwa [S.inverse_eq i hv, (S.charts i).left_inv hz]

omit [IsManifold IP ∞ M] [FiniteDimensional ℝ E] [T2Space M] [BorelSpace M]
    [SecondCountableTopology M] in
private theorem isolated_ball_component (x : M) {r : ℝ} (hrδ : r < 2 * δ) :
    let p := S.position x
    let U := connectedComponentIn (S.position ⁻¹' Metric.ball p (2 * δ)) x
    IsOpen U ∧ closure U ∩ S.position ⁻¹' Metric.closedBall p r ⊆ U := by
  intro p U
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace Plane M
  refine ⟨(Metric.isOpen_ball.preimage S.proper.continuous).connectedComponentIn, ?_⟩
  exact (inter_subset_inter_right (closure U)
    (preimage_mono (Metric.closedBall_subset_ball hrδ))).trans
    closure_connectedComponentIn_inter_subset

/-- Restrict to the component containing the moving centre inside a larger
material ball. All smallness conditions are confined to that component. -/
public theorem exists_regular_cut_in_ball_component
    (hS : ContMDiff IP 𝓘(ℝ, E) ∞ S.position) (x : M) (ha : 0 < a) (haδ : a * 2 ≤ δ) :
    let p := S.position x
    let U := connectedComponentIn (S.position ⁻¹' Metric.ball p (2 * δ)) x
    S.area.real (U ∩ (fun z ↦ ‖S.position z - p‖) ⁻¹' Ioo a (a * 2)) <
      4 * Real.pi * a ^ 2 →
    (∀ r ∈ Ioo a (a * 2), 3 / 4 * Real.pi * r ^ 2 ≤
      S.area.real (U ∩ S.position ⁻¹' Metric.ball p r)) →
    (32 : ℝ) ^ 3 * (∫ z in U ∩ S.position ⁻¹' Metric.closedBall p (a * 2),
      S.secondFundamentalSq z ∂S.area) < Real.pi / 16 →
    ∃ r ∈ Ioo a (a * 2),
      (∀ j z, z ∈ (S.charts j).source → ‖S.position z - p‖ ^ 2 = r ^ 2 →
        fderiv ℝ (fun v ↦ ‖S.position (S.inverse j v) - p‖ ^ 2) (S.charts j z) ≠ 0) ∧
      HasMaterialCutTopology (U ∩ S.position ⁻¹' Metric.closedBall p r)
        (U ∩ S.position ⁻¹' Metric.sphere p r) 1 ∧
      TauCeti.FiniteCWType ↥(U ∩ S.position ⁻¹' Metric.closedBall p r) := by
  intro p U hm hA hE
  let : Nonempty M := ⟨x⟩
  obtain ⟨hU, hsep⟩ := isolated_ball_component (S := S) x (by linarith : a * 2 < 2 * δ)
  exact exists_regular_cut_in_isolated_region hS hU ha hsep hm hA hE

/-- A single regular cut in the chosen component has an annular collar in
the original material manifold. Only the chosen component needs the
one-component topology hypothesis. -/
public theorem exists_collaredRegion_in_ball_component
    (hS : ContMDiff IP 𝓘(ℝ, E) ∞ S.position) (x : M) {r : ℝ}
    (hr : 0 < r) (hrδ : r < 2 * δ) :
    let p := S.position x
    let U := connectedComponentIn (S.position ⁻¹' Metric.ball p (2 * δ)) x
    (∀ j z, z ∈ (S.charts j).source → ‖S.position z - p‖ ^ 2 = r ^ 2 →
      fderiv ℝ (fun v ↦ ‖S.position (S.inverse j v) - p‖ ^ 2) (S.charts j z) ≠ 0) →
    HasMaterialCutTopology (U ∩ S.position ⁻¹' Metric.closedBall p r)
      (U ∩ S.position ⁻¹' Metric.sphere p r) 1 →
    ∃ C : CollaredRegion M, C.SigmaBar = U ∩ S.position ⁻¹' Metric.closedBall p r := by
  intro p U hreg ht
  obtain ⟨hU, hsep⟩ := isolated_ball_component (S := S) x hrδ
  have hsep' : closure U ∩ S.position ⁻¹' Metric.closedBall p (r / 2 * 2) ⊆ U := by
    rw [div_mul_cancel₀ _ two_ne_zero]
    exact hsep
  obtain ⟨T, hT, hin, hout, _⟩ := exists_separating_graph hS hU (half_pos hr) hsep'
  rw [div_mul_cancel₀ _ two_ne_zero] at hout
  let w := orthogonalInclusion p
  let ρ := fun z ↦ ‖T.position z - w‖ ^ 2
  let f := fun z ↦ ‖S.position z - p‖ ^ 2
  have hSq : ContDiff ℝ ∞ (fun v : Ext ↦ ‖v - w‖ ^ 2) :=
    (contDiff_id.sub contDiff_const).norm_sq ℝ
  have hρ : ContMDiff IP IR ∞ ρ := hSq.contMDiff.comp hT
  have hA : {z | ρ z ≤ r ^ 2} = U ∩ S.position ⁻¹' Metric.closedBall p r := by
    ext z
    change ‖T.position z - w‖ ^ 2 ≤ r ^ 2 ↔ z ∈ U ∧ dist (S.position z) p ≤ r
    rw [sq_le_sq₀ (norm_nonneg _) hr.le, dist_eq_norm]
    exact Set.ext_iff.mp (isolate_radius_set hin hout (· ≤ r) (fun _ h ↦ h)) z
  have hB : {z | ρ z = r ^ 2} = U ∩ S.position ⁻¹' Metric.sphere p r := by
    ext z
    change ‖T.position z - w‖ ^ 2 = r ^ 2 ↔ z ∈ U ∧ dist (S.position z) p = r
    rw [sq_eq_sq₀ (norm_nonneg _) hr.le, dist_eq_norm]
    exact Set.ext_iff.mp (isolate_radius_set hin hout (· = r) (fun _ h ↦ h.le)) z
  have hreg' (z : M) (hz : ρ z = r ^ 2) : mvfderiv IP ρ z ≠ 0 := by
    have hzU : z ∈ U := ((Set.ext_iff.mp hB z).mp hz).1
    have he : ρ =ᶠ[𝓝 z] f :=
      (hU.eventually_mem hzU).mono fun u hu ↦ congrArg (· ^ 2) (hin u hu)
    have hf : MDifferentiableAt IP IR f z :=
      ((hρ z).mdifferentiableAt (by simp)).congr_of_eventuallyEq he.symm
    obtain ⟨j, hj⟩ := S.cover z
    rw [he.mvfderiv_eq]
    exact S.mvfderiv_ne_zero_of_native_fderiv hf j hj (hreg j z hj (he.eq_of_nhds.symm.trans hz))
  rw [← hA, ← hB] at ht
  obtain ⟨c, hc⟩ := unique_cut_component ht
  obtain ⟨C, hC⟩ := ht.exists_collaredRegion_of_regular_sublevel hρ hreg' c
  exact ⟨C, hC.trans (hc.trans hA)⟩

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
