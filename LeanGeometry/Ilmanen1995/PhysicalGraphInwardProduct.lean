module

public import LeanGeometry.Ilmanen1995.StrictSlopeGraphProduct
public import LeanGeometry.Ilmanen1995.PhysicalInwardDirectionField
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Tactic.FieldSimp

/-! # Material Lipschitz directions in actual graph coordinates -/

namespace LeanGeometry.Ilmanen1995

open Set Function Filter Topology
open scoped NNReal

/-- Restrict to one graph-coordinate neighborhood and pull back a field
whose local readout is Lipschitz in the physical projection. The
regularity required of the boundary curve is only that its physical
coordinate representation is Lipschitz on that neighborhood. -/
public theorem exists_lipschitzOnWith_local_physical_readout
    {B P E S : Type*} [TopologicalSpace B] [MetricSpace P] [MetricSpace E] [MetricSpace S]
    {f : P → E} {p : B → P} {v : B → E} {k : S → B} {x : S} {U : Set S}
    (hU : IsOpen U) (hx : x ∈ U) {K L : ℝ≥0}
    (hK : LipschitzWith K f) (hL : LipschitzOnWith L (p ∘ k) U)
    (hk : ContinuousAt k x) (hRead : v =ᶠ[𝓝 (k x)] f ∘ p) :
    ∃ W : Set S, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ LipschitzOnWith (K*L) (v ∘ k) W := by
  have hEq : v ∘ k =ᶠ[𝓝 x] f ∘ (p ∘ k) := hRead.comp_tendsto hk
  obtain ⟨W,hWSub,hW,hxW⟩ := mem_nhds_iff.mp (inter_mem (hU.mem_nhds hx) hEq)
  refine ⟨W,hW,hxW,(fun _ hz ↦ (hWSub hz).1),LipschitzOnWith.of_dist_le_mul ?_⟩
  intro y hy z hz
  have hEqy := (hWSub hy).2
  have hEqz := (hWSub hz).2
  change (v ∘ k) y = (f ∘ (p ∘ k)) y at hEqy
  change (v ∘ k) z = (f ∘ (p ∘ k)) z at hEqz
  rw [hEqy,hEqz]
  exact (hK.comp_lipschitzOnWith hL).dist_le_mul y (hWSub hy).1 z (hWSub hz).1

/-- A locally Lipschitz direction vertical at the center of a Lipschitz
graph produces a genuine ambient local product, with exact classification
of the two sides. Its restriction to the nonnegative-height half-domain
is an open embedding into the graph epigraph. -/
public theorem exists_graphInwardTrack_vertical_center
    {S : Set ℝ} (hS : IsOpen S) {x₀ : ℝ} (hx₀ : x₀ ∈ S)
    {φ a b : ℝ → ℝ} {L A B : ℝ≥0}
    (hφ : LipschitzOnWith L φ S) (ha : LipschitzOnWith A a S)
    (hb : LipschitzOnWith B b S) (ha₀ : a x₀ = 0) (hb₀ : 0 < b x₀) :
    ∃ W : Set (ℝ × ℝ), IsOpen W ∧ (x₀,0) ∈ W ∧
      IsOpenEmbedding (fun z : W ↦ graphInwardTrack φ a b z.val) ∧
      (∀ z ∈ W, (graphInwardTrack φ a b z ∈ graphEpigraph φ ↔ 0 ≤ z.2) ∧
        (φ (graphInwardTrack φ a b z).1 < (graphInwardTrack φ a b z).2 ↔ 0 < z.2)) ∧
      ∃ g : {z : W | 0 ≤ z.val.2} → ↥(graphEpigraph φ), IsOpenEmbedding g ∧
        ∀ z, (g z).val = graphInwardTrack φ a b z.val.val := by
  let v (x : ℝ) := (a x,b x)
  have hDiv : ContDiffAt ℝ 1 (fun z : ℝ × ℝ ↦ z.1 / z.2) (v x₀) :=
    contDiff_fst.contDiffAt.div contDiff_snd.contDiffAt hb₀.ne'
  obtain ⟨K,T,hT,hLipDiv⟩ := hDiv.exists_lipschitzOnWith
  have hLipV : LipschitzOnWith (max A B) v S := ha.prodMk hb
  have hVAt : ContinuousAt v x₀ := hLipV.continuousOn.continuousAt (hS.mem_nhds hx₀)
  have hTransverse : {x : ℝ | (L : ℝ)*|a x| < b x} ∈ 𝓝 x₀ := by
    have hAa := ha.continuousOn.continuousAt (hS.mem_nhds hx₀)
    have hBa := hb.continuousOn.continuousAt (hS.mem_nhds hx₀)
    exact ((continuousAt_const.mul hAa.abs).eventually_lt hBa (by simpa [ha₀] using hb₀))
  obtain ⟨U,hUsub,hU,hxU⟩ := mem_nhds_iff.mp
    (inter_mem (inter_mem (hS.mem_nhds hx₀) (hVAt hT)) hTransverse)
  have hUS : U ⊆ S := fun _ hx ↦ (hUsub hx).1.1
  have hMap : MapsTo v U T := fun _ hx ↦ (hUsub hx).1.2
  let c (x : ℝ) := a x/b x
  have hc : LipschitzOnWith (K*max A B) c U := hLipDiv.comp (hLipV.mono hUS) hMap
  have hc0 : (L : ℝ)*|c x₀| < 1 := by simp [c,ha₀]
  obtain ⟨W₀,hW₀,hxW₀,hEmbedding⟩ := exists_isOpenEmbedding_graphInwardTrack_of_strict_slope
    hU hxU (hφ.mono hUS) (hb.continuousOn.mono hUS) hc hb₀ hc0
  let first (z : ℝ × ℝ) := z.1+z.2*a z.1
  have hFirst : ContinuousOn first (Prod.fst ⁻¹' U) :=
    continuous_fst.continuousOn.add (continuous_snd.continuousOn.mul
      ((ha.continuousOn.mono hUS).comp continuous_fst.continuousOn (fun _ hx ↦ hx)))
  let W := W₀ ∩ (Prod.fst ⁻¹' U ∩ first ⁻¹' U)
  have hW : IsOpen W := hW₀.inter
    (hFirst.isOpen_inter_preimage (hU.preimage continuous_fst) hU)
  have hxW : (x₀,0) ∈ W := ⟨hxW₀,hxU,by simpa [first] using hxU⟩
  let incl (z : W) : W₀ := ⟨z.val,z.property.1⟩
  have hIncl : IsOpenEmbedding incl := IsOpenEmbedding.of_comp incl hW₀.isOpenEmbedding_subtypeVal
    hW.isOpenEmbedding_subtypeVal
  have hEmb : IsOpenEmbedding (fun z : W ↦ graphInwardTrack φ a b z.val) := by
    convert hEmbedding.comp hIncl using 1
    funext z
    have hz : z.val.1 ∈ U := z.property.2.1
    have hB : 0 < b z.val.1 := (mul_nonneg L.coe_nonneg (abs_nonneg _)).trans_lt (hUsub hz).2
    have hC : b z.val.1*c z.val.1 = a z.val.1 := mul_div_cancel₀ _ hB.ne'
    change graphInwardTrack φ a b z.val = graphInwardTrack φ (fun x ↦ b x*c x) b z.val
    simp [graphInwardTrack,hC]
  obtain ⟨φ',hφ',hEq⟩ := hφ.extend_real
  have hSide (z : ℝ × ℝ) (hz : z ∈ W) :
      (graphInwardTrack φ a b z ∈ graphEpigraph φ ↔ 0 ≤ z.2) ∧
      (φ (graphInwardTrack φ a b z).1 < (graphInwardTrack φ a b z).2 ↔ 0 < z.2) := by
    have h₀ : φ z.1 = φ' z.1 := hEq (hUS hz.2.1)
    have h₁ : φ (first z) = φ' (first z) := hEq (hUS hz.2.2)
    have hs : (L : ℝ)*|a z.1| < b z.1 := (hUsub hz.2.1).2
    simpa only [graphEpigraph,graphInwardTrack,mem_ofPred_eq,← h₀,← show
      φ (z.1+z.2*a z.1) = φ' (z.1+z.2*a z.1) from h₁] using graphInwardTrack_side hφ' z hs
  refine ⟨W,hW,hxW,hEmb,hSide,?_⟩
  exact ⟨_,isOpenEmbedding_restrict_of_side hEmb (fun z ↦ (hSide z.val z.property).1),fun _ ↦ rfl⟩

end LeanGeometry.Ilmanen1995
