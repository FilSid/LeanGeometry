module

public import LeanGeometry.Ilmanen1995.EmbeddedMaterialPart
import all LeanGeometry.Ilmanen1995.CenterComponentDensity
import all LeanGeometry.Ilmanen1995.ComponentAreaLower
import all LeanGeometry.Ilmanen1995.MaterialComponents
import all LeanGeometry.Ilmanen1995.EmbeddedMaterialPart
import all LeanGeometry.Ilmanen1995.ApproximationInteriorMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Embedded closed components with a uniform near-unit area bound -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set MeasureTheory Topology
open scoped ContDiff InnerProductSpace Manifold ENNReal

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

namespace ProperImmersedSurfaceSlice

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [BorelSpace M] [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} [W.Regular] {p : E} {m : ℕ}
    {a b r s R d u v δ : ℝ}

variable (hv : VagueMeasureTendsto (fun i ↦ (S i).varifold) atTop W)
    (hd : Tendsto (fun r ↦ (surfaceVarifoldMass W).real (Metric.ball p r) / (Real.pi*r^2))
      (𝓝[>] 0) (𝓝 (m:ℝ)))
    (he : ∀ R, 0 < R → Tendsto (fun i ↦ (S i).defectEnergy 1 R) atTop (𝓝 0))

include hv hd he in
/-- At any multiplicity, all components of every covering cut embed
on a common smaller ball with the sharp interior mass bound. The scale
can depend on the center, the outer cut scale and the slack in b. -/
public theorem HasNestedMaterialCuts.embedded_interior (h : HasNestedMaterialCuts S p m)
    (hb : Real.pi < b) :
    ∀ᶠ a : ℝ in 𝓝[>] 0,
      (∀ᶠ i in atTop, ∃ r, (S i).IsCoveringMaterialCut p a r m) ∧
      ∀ᶠ R : ℝ in 𝓝[>] 0, ∀ᶠ i in atTop, ∀ r, (S i).IsCoveringMaterialCut p a r m →
        ∀ c : ConnectedComponents ↥((S i).position ⁻¹' Metric.closedBall p r),
          IsEmbeddedMaterialPart (S i) (materialComponent c) p R b := by
  let b' := min b (2*Real.pi)
  have hp : Real.pi < b' := lt_min hb (by linarith [Real.pi_pos])
  obtain ⟨v,hv',hv''⟩ := exists_between hp
  obtain ⟨δ,hδ,hδ',hδv⟩ := choose_inner_fraction hv''
  have ht : Tendsto (fun a : ℝ ↦ a / δ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((show Tendsto (fun a : ℝ ↦ a) (𝓝[>] 0) (𝓝 0) from
        tendsto_id.mono_left nhdsWithin_le_nhds).div_const δ)
    · filter_upwards [self_mem_nhdsWithin] with a ha
      exact div_pos ha hδ
  filter_upwards [self_mem_nhdsWithin,h.component_mass hv hd he] with a ha hA
  refine ⟨hA.1,?_⟩
  filter_upwards [ht.eventually (Ioo_mem_nhdsGT (show 0 < a from ha)),
    ht.eventually (hA.2 0 Real.pi_pos v hv'),ht.eventually (energy_eventually hv hd he hδ)]
    with R hr hR hE
  filter_upwards [hR,hE] with i hi he'
  intro r hrc c
  let := hrc.2.2.1.2.1
  have hx := interior_part c hr.1 (hr.2.trans hrc.1.1) hδ hδ' hδv (min_le_right _ _)
    (hi r hrc c).2.le he'.2.le
  rw [div_mul_cancel₀ _ hδ.ne'] at hx
  exact ⟨hx.1,fun z hz s hs ↦ (hx.2 z hz s hs).trans_le
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))⟩

include hv hd he in
/-- On sufficiently small scales the *entire* closed component embeds.
The area bound is uniform up to the boundary and counts only that
component. The components need not have disjoint images. -/
public theorem HasNestedMaterialCuts.embedded_components (h : HasNestedMaterialCuts S p m)
    (hb : Real.pi < b) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ i in atTop,
      (∃ r, (S i).IsCoveringMaterialCut p a r m) ∧
      ∀ r, (S i).IsCoveringMaterialCut p a r m →
        ∀ c : ConnectedComponents ↥((S i).position ⁻¹' Metric.closedBall p r),
          IsClosedEmbedding ((materialComponent c).domRestrict (S i).position) ∧
          ∀ z ∈ Metric.closedBall p r, ∀ s ∈ Ioc (0:ℝ) r,
            (S i).area.real (materialComponent c ∩ (S i).position ⁻¹' Metric.ball z s) < b*s^2 := by
  obtain ⟨A,hAp,hA,hA'⟩ := ((show ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z from
    self_mem_nhdsWithin).and (h.embedded_interior hv hd he hb)).exists
  have ht : Tendsto (fun a : ℝ ↦ a*2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((show Tendsto (fun a : ℝ ↦ a) (𝓝[>] 0) (𝓝 0) from
        tendsto_id.mono_left nhdsWithin_le_nhds).mul_const 2)
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact mul_pos ha (by norm_num)
  filter_upwards [h,ht.eventually hA',ht.eventually (Ioo_mem_nhdsGT hAp)] with a ha ha' hsmall
  filter_upwards [ha.1,hA,ha'] with i hi hi' hpart
  obtain ⟨t,ht⟩ := hi'
  refine ⟨hi,?_⟩
  intro r hr c
  have hsub : (S i).position ⁻¹' Metric.closedBall p r ⊆
      (S i).position ⁻¹' Metric.closedBall p (a*2) := preimage_mono
    (Metric.closedBall_subset_closedBall hr.1.2.le)
  have hrA : a*2 ≤ t := by
    exact hsmall.2.le.trans ht.1.1.le
  have hj := hsub.trans (preimage_mono (Metric.closedBall_subset_closedBall hrA))
  have hk : materialComponent c ⊆ (S i).position ⁻¹' Metric.closedBall p (a*2) := by
    rintro _ ⟨x,_,rfl⟩
    exact hsub x.property
  have H := restrict_embedded_part (component_compact c) (hpart t ht _)
    (component_mono hj c) hk
  exact ⟨H.1,fun z hz s hs ↦ H.2 z (Metric.closedBall_subset_closedBall hr.1.2.le hz)
    s ⟨hs.1,hs.2.trans hr.1.2.le⟩⟩

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
