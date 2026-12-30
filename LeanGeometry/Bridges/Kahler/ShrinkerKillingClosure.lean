module

public import LeanGeometry.Bridges.Kahler.RotatedGradientPairing
public import LeanGeometry.Geometry.Kahler.HolomorphicSmallSubgroup
import LeanGeometry.Geometry.Complex.HolomorphicChartLimit
import Mathlib.Analysis.Normed.Module.Alternating.Basic

/-! # Kähler forms on the closure of a holomorphic flow

In Sun–Zhang §3 the compact closure of the rotated gradient flow acts by
holomorphic isometries. Pass the chart pairing identity to this closure by
convergence of both images and differentials in a common target chart.
-/

public section
namespace LeanGeometry

open KAWA Kahler Filter Set
open scoped ContDiff Manifold Topology

variable {n : ℕ} {X : Type*}
local notation "V" => (Fin n → ℂ)
local notation "I" => 𝓘(ℂ, V)

private theorem continuous_pullbackPairing_smul [TopologicalSpace X] [ChartedSpace V X]
    [IsManifold I ω X] {G : Type*} [TopologicalSpace G] [SMul G X] [ContinuousSMul G X]
    (hh : ∀ g : G, ContMDiff I I ω (fun x : X ↦ g • x)) (w : ↥(closedForms n X))
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (u v : V) :
    Continuous fun g : G ↦ pullbackPairing w (fun x : X ↦ g • x) e z u v := by
  rw [continuous_iff_continuousAt]
  intro g
  let F : G → X → X := fun k x ↦ k • x
  let q := achart V (F g (e.val.symm z))
  have hq : F g (e.val.symm z) ∈ q.val.source := mem_chart_source _ _
  have ht (x : X) : Tendsto (fun p : G × X ↦ F p.1 p.2)
      (𝓝 g ×ˢ 𝓝 x) (𝓝 (F g x)) := tendsto_fst.smul tendsto_snd
  have hd (k : G) (y : V) (hy : y ∈ e.val.target)
      (hk : F k (e.val.symm y) ∈ q.val.source) :
      DifferentiableAt ℂ (q.val ∘ F k ∘ e.val.symm) y :=
    (contDiffAt_comp_charts (hh k) e q hy hk).differentiableAt (by simp)
  have hJ := (holomorphic_chart_limit (F := F) (R := F g) (hh g).continuous ht e q
    (Eventually.of_forall hd) hz hq).2
  have hp : Tendsto (fun k ↦ F k (e.val.symm z)) (𝓝 g) (𝓝 (F g (e.val.symm z))) :=
    tendsto_id.smul tendsto_const_nhds
  have hb := (w.property.2.1 q _ (q.val.map_source hq)).1.continuousAt.tendsto.comp
    ((q.val.continuousAt hq).tendsto.comp hp)
  have hlim := hb.eval ((hJ u).matrixVecCons ((hJ v).matrixVecCons
    (tendsto_const_nhds (x := (![] : Fin 0 → V)))))
  change Tendsto (fun k ↦ pullbackPairing w (F k) e z u v) (𝓝 g)
    (𝓝 (pullbackPairing w (F g) e z u v))
  rw [pullbackPairing_apply w (hh g).continuous e q hz hq (hd g z hz hq)]
  apply hlim.congr'
  filter_upwards [hp.eventually (q.val.open_source.eventually_mem hq)] with k hk
  exact (pullbackPairing_apply w (hh k).continuous e q hz hk (hd k z hz hk) u v).symm

variable [EMetricSpace X] [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

/-- A closed real (1,1) form preserved by every time map is preserved
by the entire isometric closure of a holomorphic flow. -/
theorem isometricFlowClosure.pullbackPairing_smul {T : Type*} [TopologicalSpace T] [AddGroup T]
    (Φ : Flow T X) (hi : ∀ t, Isometry (Φ t)) (hh : ∀ t, ContMDiff I I ω (Φ t))
    (w : ↥(closedForms n X)) (hp : ∀ t (e : Chart n X) z, z ∈ e.val.target →
      ∀ u v, pullbackPairing w (Φ t) e z u v = w.val e z ![u,v])
    (g : isometricFlowClosure Φ hi) (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (u v : V) :
    pullbackPairing w (fun x : X ↦ g • x) e z u v = w.val e z ![u,v] := by
  have hc := continuous_pullbackPairing_smul (contMDiff_smul (n := n) Φ hi hh) w e hz u v
  exact (denseRange_time Φ hi).induction_on
    (p := fun k ↦ pullbackPairing w (fun x : X ↦ k • x) e z u v = w.val e z ![u,v])
    g (isClosed_eq hc continuous_const) (fun t ↦ hp t.toAdd e z hz u v)

/-- In particular, every element of the closure of the isometric
holomorphic rotated gradient flow preserves the original Kähler form. -/
theorem Kahler.IsPositiveForm.pullbackPairing_eq_of_rotated_gradient_flow_closure
    {w : ↥(closedForms n X)} (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, V), X; ℝ⟯)
    (Φ : Flow ℝ X) (hi : ∀ t, Isometry (Φ t))
    (hγ : ∀ x, hw.IsRotatedGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hsm : ContMDiff (𝓘(ℝ).prod (realEuclideanModel n)) (realEuclideanModel n) ∞
      (Function.uncurry Φ)) (hh : ∀ t, ContMDiff I I ω (Φ t))
    (g : isometricFlowClosure Φ hi) (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (u v : V) :
    pullbackPairing w (fun x : X ↦ g • x) e z u v = w.val e z ![u,v] :=
  isometricFlowClosure.pullbackPairing_smul Φ hi hh w
    (fun t e _ hz u v ↦ hw.pullbackPairing_eq_of_rotated_gradient_flow f Φ hγ hsm hh e hz u v t)
    g e hz u v

end LeanGeometry
