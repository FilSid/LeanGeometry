module

public import LeanGeometry.Ilmanen1995.BoundaryComponentFenchel
public import LeanGeometry.Ilmanen1995.MaterialComponents
import all LeanGeometry.Ilmanen1995.MaterialComponents
import LeanGeometry.Ilmanen1995.ConePhaseIntegral

/-! # Spherical projection estimate on each material cut component

All integrals use the native coarea slice, so they keep the multiplicity
of coincident material traces. A full period is either selected or
discarded by the chosen component of the closed ball.
-/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace

local notation "Plane" => ℝ × ℝ
local notation "J" => Icc (0 : ℝ) 1
local notation "J°" => Ioo (0 : ℝ) 1

variable {M E : Type*} [TopologicalSpace M]

private theorem selected_material_trace {A L : Set M} (hLA : L ⊆ A)
    (d : ConnectedComponents ↥A) {β : ℝ → ↥L} (hβ : Continuous β) :
    (∀ t, (β t).val ∈ materialComponent d) ∨ (∀ t, (β t).val ∉ materialComponent d) := by
  let f : ℝ → A := inclusion hLA ∘ β
  have hc : Continuous f := (continuous_inclusion hLA).comp hβ
  have he (t : ℝ) : ConnectedComponents.mk (f t) = ConnectedComponents.mk (f 0) :=
    congrArg hc.connectedComponentsMap (Subsingleton.elim (ConnectedComponents.mk t)
      (ConnectedComponents.mk 0))
  by_cases h : ConnectedComponents.mk (f 0) = d
  · exact Or.inl (fun t ↦ (component_mem d (hLA (β t).property)).mpr ((he t).trans h))
  exact Or.inr (fun t ht ↦ h ((he t).symm.trans
    ((component_mem d (hLA (β t).property)).mp ht)))

variable [T2Space M] [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}

set_option maxHeartbeats 1200000 in
/-- On each component the absolute conormal flux from any interior pole
is integrable and bounded by the integrated curvature majorant. -/
public theorem RadialCoareaKernel.cone_projection_boundary_majorant
    (K : S.RadialCoareaKernel y 1) (hr : 1 < r)
    (hFull : S.position ⁻¹' Metric.sphere y r ⊆ ⋃ j, (K.chart j).source)
    (hReg : ∀ j x, x ∈ (S.charts j).source → ‖S.position x-y‖^2 = r^2 →
      fderiv ℝ (fun z ↦ ‖S.position (S.inverse j z)-y‖^2) (S.charts j x) ≠ 0)
    (hInt : Integrable (S.radialCurvatureMajorant y K.gradient) (K.exteriorSlice r))
    (d : ConnectedComponents ↥(S.position ⁻¹' Metric.closedBall y r))
    (z : E) (hz : z ∈ Metric.ball y r) :
    IntegrableOn (fun x ↦ |⟪K.gradient x,S.position x-z⟫_ℝ| /
        (‖K.gradient x‖ * ‖S.position x-z‖^2)) (materialComponent d) (K.exteriorSlice r) ∧
      (∫ x in materialComponent d, |⟪K.gradient x,S.position x-z⟫_ℝ| /
        (‖K.gradient x‖ * ‖S.position x-z‖^2) ∂K.exteriorSlice r) ≤
      ∫ x in materialComponent d, S.radialCurvatureMajorant y K.gradient x ∂K.exteriorSlice r := by
  classical
  borelize E
  let L := S.position ⁻¹' Metric.sphere y r
  let B := ConnectedComponents ↥L
  let κ := S.radialCurvatureMajorant y K.gradient
  let f (x : M) := |⟪K.gradient x,S.position x-z⟫_ℝ| / (‖K.gradient x‖ * ‖S.position x-z‖^2)
  have hκ : Measurable κ := S.measurable_radialCurvatureMajorant y K.continuous_gradient
  have hp : Continuous (fun x ↦ S.position x-z) := S.proper.continuous.sub continuous_const
  have hf : Measurable f :=
    (K.continuous_gradient.inner hp).abs.measurable.div
      (K.continuous_gradient.norm.mul (hp.norm.pow 2)).measurable
  obtain ⟨hFin,β,N,Γ,hβ,hΓ⟩ := S.exists_nativeSphereCyclic_traces y (zero_lt_one.trans hr).le hReg
  let _ : Finite B := hFin
  let _ : Fintype B := Fintype.ofFinite B
  let P := Σ b : B, Fin (N b)
  let c : P → ℝ → M := materialSpherePhasePiece β
  let γ (i : P) := Γ i.1 i.2
  have hC (i : P) : Continuous (c i) :=
    continuous_subtype_val.comp ((hβ i.1).2.1.comp (continuous_const.add continuous_id))
  have hArc : K.exteriorSlice r = Measure.sum fun i : P ↦
      ((volume.restrict J°).withDensity (fun t ↦ ENNReal.ofReal ‖deriv (S.position ∘ c i) t‖)).map (c i) :=
    K.exteriorSlice_eq_sum_spherePhase_arclength hr hFull β
      (fun b ↦ ⟨(hβ b).1,(hβ b).2.1,(hβ b).2.2.2⟩)
      (fun i j t ht hj ↦ ((hΓ i.1).1 i.2).2.2 j t ht hj)
  have hΓNear (i : P) {t : ℝ} (ht : t ∈ J°) : γ i =ᶠ[𝓝 t] S.position ∘ c i :=
    (isOpen_Ioo.eventually_mem ht).mono fun u hu ↦ ((hΓ i.1).1 i.2).1 (Ioo_subset_Icc_self hu)
  have hNormAt (i : P) (t : ℝ) : ‖S.position (c i t)-y‖ = r :=
    (dist_eq_norm _ _).symm.trans (Metric.mem_sphere.mp (β i.1 ((i.2.val : ℝ)+t)).property)
  have hz' (i : P) (t : ℝ) (ht : t ∈ J) : γ i t ≠ z := by
    intro he
    have h : S.position (c i t) = z := (((hΓ i.1).1 i.2).1 ht).symm.trans he
    have hbad := hNormAt i t
    rw [h,← dist_eq_norm] at hbad
    exact (Metric.mem_ball.mp hz).ne hbad
  have hDom (i : P) (t : ℝ) (ht : t ∈ J°) :
      f (c i t) * ‖deriv (S.position ∘ c i) t‖ ≤
        ‖deriv (fun u ↦ NormedSpace.normalize (γ i u - z)) t‖ ∧
      ‖curveCurvatureVector (γ i) t‖ * ‖deriv (γ i) t‖ ≤
        κ (c i t) * ‖deriv (S.position ∘ c i) t‖ := by
    let x := c i t
    obtain ⟨j,hj⟩ := S.cover x
    let ψ := (S.charts j : M → Plane) ∘ c i
    have hψ : ContDiffAt ℝ 2 ψ t := ((hΓ i.1).1 i.2).2.2 j t ht hj
    have hMat := (hC i).continuousAt.eventually ((S.charts j).open_source.mem_nhds hj)
    have hPath : (fun u ↦ S.position (S.inverse j (ψ u))) =ᶠ[𝓝 t] γ i :=
      hMat.mp ((hΓNear i ht).mono fun u hEq hu ↦ by
        change S.position (S.inverse j (S.charts j (c i u))) = γ i u
        rw [S.inverse_eq j ((S.charts j).map_source hu),(S.charts j).left_inv hu,hEq]
        rfl)
    have hSphere : ∀ᶠ u in 𝓝 t, ‖γ i u-y‖ = r :=
      (hΓNear i ht).mono fun u hu ↦
        (congrArg (fun v : E ↦ ‖v-y‖) hu).trans (hNormAt i u)
    have hRadius : 1 < ‖S.position x-y‖ := by change 1 < ‖S.position (c i t)-y‖; rwa [hNormAt]
    obtain ⟨hct,hvt⟩ := ((hΓ i.1).1 i.2).2.1 t (Ioo_subset_Icc_self ht)
    rw [← (hΓNear i ht).deriv_eq]
    constructor
    · have hOrth := K.inner_deriv_eq_zero_of_sphere hj hψ rfl hPath hr hSphere
      have hest := conormal_flux_le_curve_radial_speed (γ := γ i) (hct.differentiableAt (by decide))
        (hz' i t (Ioo_subset_Icc_self ht)) hvt hOrth
      rw [(hΓNear i ht).self_of_nhds] at hest
      exact hest
    · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact S.norm_curveCurvatureVector_le_radialCurvatureMajorant y K.gradient K.chart_gradient_one hj
        hRadius (hReg j x hj (congrArg (fun a : ℝ ↦ a^2) (hNormAt i t)))
        hψ rfl hPath (hSphere.mono fun u hu ↦ hu.trans (hNormAt i t).symm) hvt
  have hD := component_closed (Metric.isClosed_closedBall.preimage S.proper.continuous) d
  refine cone_integral_le_of_cyclic_traces (K.exteriorSlice r) S.position c
    (fun i ↦ (hC i).measurable) hArc γ
    (fun i t ht ↦ (((hΓ i.1).1 i.2).2.1 t ht).1)
    (fun i t ht ↦ (((hΓ i.1).1 i.2).2.1 t ht).2) z hz'
    (fun b ↦ (hΓ b).2.1) (fun b ↦ (hΓ b).2.2)
    f κ hf (fun _ ↦ by unfold f; positivity) hκ hInt
    (fun i t ht ↦ (hDom i t ht).1) (fun i t ht ↦ (hDom i t ht).2) hD.measurableSet ?_
  intro b
  rcases selected_material_trace (preimage_mono Metric.sphere_subset_closedBall)
      d (hβ b).2.1 with h | h
  · exact Or.inl (fun j t _ ↦ h ((j.val : ℝ)+t))
  · exact Or.inr (fun j t _ ↦ h ((j.val : ℝ)+t))

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
