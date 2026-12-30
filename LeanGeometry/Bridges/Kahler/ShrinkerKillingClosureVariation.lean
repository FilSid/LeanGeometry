module

public import LeanGeometry.Bridges.Kahler.RotatedGradientPairing
import LeanGeometry.Bridges.Kahler.CompleteGradientFlow
import LeanGeometry.Geometry.Kahler.FlowVariation

/-! # Infinitesimal invariance of the potential and Kähler form

Differentiate the invariants of a holomorphic flow at time zero.
For the Kähler form the spatial derivative of the flow varies as well,
giving the two terms involving the derivative of the generator.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter Set
open scoped ContDiff Manifold Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
local notation "V" => (Fin n → ℂ)
local notation "I" => 𝓘(ℂ, V)
local notation "J" => realEuclideanModel n

/-- The differential of an invariant smooth function annihilates the generator. -/
theorem fderiv_eq_zero_of_invariant_flow (f : C^∞⟮𝓘(ℝ, V), X; ℝ⟯) (Φ : Flow ℝ X)
    (hf : ∀ t x, f (Φ t x) = f x) (η : Chart n X → V → V)
    (hv : ∀ (x : X) (t : ℝ) (e : Chart n X), Φ t x ∈ e.val.source →
      HasDerivAt (fun s ↦ e.val (Φ s x)) (η e (e.val (Φ t x))) t)
    (e : Chart n X) (z : V) (hz : z ∈ e.val.target) :
    fderiv ℝ (f ∘ e.val.symm) z (η e z) = 0 := by
  let x := e.val.symm z
  have hx : Φ 0 x ∈ e.val.source := by rw [Φ.map_zero_apply]; exact e.val.map_target hz
  have h₀ : e.val (Φ 0 x) = z := by rw [Φ.map_zero_apply]; exact e.val.right_inv hz
  have hd := ((smooth_in_chart f e (e.val.map_source hx)).differentiableAt (by simp)).hasFDerivAt
  have h := hd.comp_hasDerivAt 0 (hv x 0 e hx)
  rw [h₀] at h
  apply h.unique
  apply (hasDerivAt_const 0 (f x)).congr_of_eventuallyEq
  have hc : Continuous (fun t ↦ Φ t x) := Φ.continuous continuous_id continuous_const
  filter_upwards [hc.continuousAt.eventually (e.val.open_source.eventually_mem hx)] with t ht
  simp only [Function.comp_apply, e.val.left_inv ht, hf]

/-- A holomorphic flow preserving a closed real (1,1) form has generator
with zero Lie derivative of the form, in every chart. -/
theorem infinitesimal_pairing_of_flow (w : ↥(closedForms n X)) (Φ : Flow ℝ X)
    (hsm : ContMDiff (𝓘(ℝ).prod J) J ∞ (Function.uncurry Φ))
    (hh : ∀ t, ContMDiff I I ω (Φ t))
    (hp : ∀ t (e : Chart n X) z, z ∈ e.val.target →
      ∀ u v, pullbackPairing w (Φ t) e z u v = w.val e z ![u,v])
    (η : Chart n X → V → V) (hη : ∀ e z, z ∈ e.val.target → DifferentiableAt ℝ (η e) z)
    (hv : ∀ (x : X) (t : ℝ) (e : Chart n X), Φ t x ∈ e.val.source →
      HasDerivAt (fun s ↦ e.val (Φ s x)) (η e (e.val (Φ t x))) t)
    (e : Chart n X) (z : V) (hz : z ∈ e.val.target) (u v : V) :
    (0 : ℝ) = fderiv ℝ (w.val e) z (η e z) ![u,v] +
      w.val e z ![fderiv ℝ (η e) z u,v] + w.val e z ![u,fderiv ℝ (η e) z v] := by
  let F := fun t ↦ e.val ∘ Φ t ∘ e.val.symm
  have h₀ : F 0 =ᶠ[𝓝 z] id := by
    filter_upwards [e.val.open_target.eventually_mem hz] with y hy
    simp only [F, Function.comp_apply, Φ.map_zero_apply, e.val.right_inv hy, id_eq]
  have hF : F 0 z = z := h₀.eq_of_nhds
  have hD (v : V) : fderiv ℝ (F 0) z v = v := by
    rw [h₀.fderiv_eq (𝕜 := ℝ), fderiv_id]
    rfl
  have hx : Φ 0 (e.val.symm z) ∈ e.val.source := by
    rw [Φ.map_zero_apply]
    exact e.val.map_target hz
  have ht : F 0 z ∈ e.val.target := e.val.map_source hx
  have hvel : ∀ᶠ y in 𝓝 z, HasDerivAt (fun s ↦ F s y) (η e (F 0 y)) 0 := by
    filter_upwards [e.val.open_target.eventually_mem hz] with y hy
    exact hv _ 0 e (by rw [Φ.map_zero_apply]; exact e.val.map_target hy)
  have hd := hasDerivAt_flow_fderiv F (η e)
    ((contDiffAt_flow_in_charts hsm e e z 0 hz hx).of_le (by simp)) (hη e _ ht) hvel
  have hω := ((w.property.2.1 e _ ht).1.differentiableAt (by simp)).hasFDerivAt
  have h := hasDerivAt_two_form (hω.comp_hasDerivAt 0 hvel.self_of_nhds) (hd u) (hd v)
  simp only [Function.comp_apply, hD, hF] at h
  apply (hasDerivAt_const (0 : ℝ) (w.val e z ![u,v])).unique
  apply h.congr_of_eventuallyEq
  have hc : Continuous (fun t ↦ Φ t (e.val.symm z)) := Φ.continuous continuous_id continuous_const
  filter_upwards [hc.continuousAt.eventually (e.val.open_source.eventually_mem hx)] with t ht'
  have hC : DifferentiableAt ℂ (F t) z :=
    (contDiffAt_comp_charts (hh t) e e hz ht').differentiableAt (by simp)
  rw [← hp t e z hz u v, pullbackPairing_apply w (hh t).continuous e e hz ht' hC,
    hC.fderiv_restrictScalars ℝ]
  rfl

end LeanGeometry.Kahler
