module

public import LeanGeometry.Geometry.Kahler.FiberVarianceField
public import Mathlib.Dynamics.Flow
import LeanGeometry.Geometry.Kahler.HolomorphicFlowGeneratorLocal
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! # The infinitesimal generator of a continuous holomorphic flow

Apply time averaging near every point in each holomorphic chart. The
resulting derivatives transform by the complex tangent maps. The group
law translates the velocity at time zero to every time along each orbit.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter Set IsManifold
open scoped ContDiff Manifold Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
local notation "V" => (Fin n → ℂ)
local notation "I" => 𝓘(ℂ, V)

private theorem chart_velocity (Φ : Flow ℝ X) (hh : ∀ t, ContMDiff I I ω (Φ t))
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    let F := fun t ↦ e.val ∘ Φ t ∘ e.val.symm
    ContDiffAt ℂ ω (fun y ↦ deriv (fun s ↦ F s y) 0) z ∧
      HasDerivAt (fun s ↦ F s z) (deriv (fun s ↦ F s z) 0) 0 := by
  intro F
  let G := fun p : ℝ × V ↦ Φ p.1 (e.val.symm p.2)
  have hG (t : ℝ) (y : V) (hy : y ∈ e.val.target) : ContinuousAt G (t,y) :=
    Φ.cont'.continuousAt.comp (f := fun p : ℝ × V ↦ (p.1,e.val.symm p.2))
      (continuousAt_fst.prodMk ((e.val.continuousAt_symm hy).comp continuousAt_snd))
  have ht := (hG 0 z hz).tendsto
  have hs : G (0,z) ∈ e.val.source := by
    simpa only [G, Φ.map_zero_apply] using e.val.map_target hz
  rw [nhds_prod_eq] at ht
  obtain ⟨A,hA,B,hB,h⟩ := tendsto_prod_iff.mp ht _ (e.val.open_source.mem_nhds hs)
  obtain ⟨a,b,h0,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hA
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp (inter_mem hB (e.val.open_target.mem_nhds hz))
  have him (t) (ht : t ∈ Ioo a b) (y) (hy : y ∈ U) :
      Φ t (e.val.symm y) ∈ e.val.source := h t y (hsub ht) (hU hy).1
  refine holomorphic_generator_of_local_flow (F := F) isOpen_Ioo ordConnected_Ioo h0 ho
    ?_ ?_ ?_ ?_ hu
  · intro t ht y hy
    exact (e.val.continuousAt (him t ht y hy)).comp (f := G) (x := (t,y)) (hG t y (hU hy).2)
  · intro t ht y hy
    have hc : ContDiffAt ℂ ω (F t) y := contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_of_mem_maximalAtlas (subset_maximalAtlas e.property) (him t ht y hy)).comp y
        ((hh t _).comp y
          (contMDiffAt_symm_of_mem_maximalAtlas (subset_maximalAtlas e.property) (hU hy).2)))
    exact (hc.differentiableAt (by simp)).differentiableWithinAt
  · intro y hy
    simp only [F, Function.comp_apply, Φ.map_zero_apply, e.val.right_inv (hU hy).2]
  · intro y hy
    filter_upwards [isOpen_Ioo.eventually_mem h0] with s hs t _
    simp only [F, Function.comp_apply, e.val.left_inv (him s hs y hy), Φ.map_add]

/-- A continuous real flow with holomorphic time maps has a holomorphic
generator. Every orbit solves the field equation in every valid chart,
without a time regularity assumption. -/
theorem exists_holomorphic_flow_generator (Φ : Flow ℝ X) (hh : ∀ t, ContMDiff I I ω (Φ t)) :
    ∃ η : Chart n X → V → V, IsSmoothChartField η ∧
      (∀ e z, z ∈ e.val.target → ContDiffAt ℂ ω (η e) z) ∧
      ∀ (x : X) (t : ℝ) (e : Chart n X), Φ t x ∈ e.val.source →
        HasDerivAt (fun s ↦ e.val (Φ s x)) (η e (e.val (Φ t x))) t := by
  let η := fun (e : Chart n X) (z : V) ↦ deriv (fun s ↦ e.val (Φ s (e.val.symm z))) 0
  have hη (e : Chart n X) (z) (hz : z ∈ e.val.target) : ContDiffAt ℂ ω (η e) z :=
    (chart_velocity Φ hh e hz).1
  have hv (x : X) (e : Chart n X) (he : x ∈ e.val.source) :
      HasDerivAt (fun s ↦ e.val (Φ s x)) (η e (e.val x)) 0 := by
    have hd : HasDerivAt (fun s ↦ e.val (Φ s (e.val.symm (e.val x)))) (η e (e.val x)) 0 :=
      (chart_velocity Φ hh e (e.val.map_source he)).2
    rwa [e.val.left_inv he] at hd
  refine ⟨η,⟨fun e z hz ↦ ((hη e z hz).of_le (m := ∞) (by simp)).restrict_scalars ℝ,
    ?_⟩,hη,?_⟩
  · intro e q z hz hq
    let x := e.val.symm z
    have he : x ∈ e.val.source := e.val.map_target hz
    have h0 : HasDerivAt (fun s ↦ e.val (Φ s x)) (η e z) 0 := by
      simpa only [x, e.val.right_inv hz] using hv x e he
    have hD : DifferentiableAt ℂ (q.val ∘ e.val.symm) (e.val (Φ 0 x)) := by
      rw [Φ.map_zero_apply, show e.val x = z from e.val.right_inv hz]
      exact (chart_change_contDiffAt e q hz hq).differentiableAt (by simp)
    have h := (hD.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 0 h0
    rw [Φ.map_zero_apply, show e.val x = z from e.val.right_inv hz] at h
    apply (HasDerivAt.unique (f := fun s ↦ q.val (Φ s x)) _ (hv x q hq))
    apply h.congr_of_eventuallyEq
    have hc : Continuous (fun t ↦ Φ t x) := Φ.continuous continuous_id continuous_const
    filter_upwards [hc.continuousAt.eventually
      (e.val.open_source.eventually_mem (show Φ 0 x ∈ e.val.source by rwa [Φ.map_zero_apply]))]
      with s hs
    simp only [Function.comp_apply, e.val.left_inv hs]
  · intro x t e he
    have h := HasDerivAt.comp_sub_const t t (f := fun s ↦ e.val (Φ s (Φ t x)))
      (by
        rw [sub_self]
        exact hv _ _ he : HasDerivAt _ (η e (e.val (Φ t x))) (t - t))
    simpa only [← Φ.map_add, sub_add_cancel] using h

end LeanGeometry.Kahler
