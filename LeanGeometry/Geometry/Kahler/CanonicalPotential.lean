module

public import LeanGeometry.Geometry.Kahler.CanonicalRotation
public import LeanGeometry.Geometry.Kahler.ConePotential
public import Mathlib.Dynamics.Flow
import LeanGeometry.Geometry.Kahler.FrameFlow
import LeanGeometry.Geometry.Kahler.CanonicalFrame

/-! # Invariant potential from the finite anticanonical action

A single nonvanishing anticanonical eigenframe determines the canonical
density and the global potential. Differentiate its transformation under
the given real flow, then use the dual frame for the density. The character
weight is real but need not be rational.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm
open KAWA Complex Filter
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- Obtain the flat volume and invariant potential from the same
holomorphic coefficients and the flow transformation law. -/
theorem exists_volume_of_anticanonical (hw : IsPositiveForm w) {f : FunR}
    (heq : hw.ricci + ddC n X f = w)
    (ha : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (hw.chartGradient f e) z)
    (Φ : Flow ℝ X) (hflow : ∀ x t (e : Chart n X), Φ t x ∈ e.val.source →
      HasDerivAt (fun u ↦ e.val (Φ u x)) (hw.chartGradient f e (e.val (Φ t x))) t)
    (hreg : ∀ (t : ℝ) (e g : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ g.val.source →
      let F := fun u ↦ g.val ∘ Φ u ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    {m : ℕ} (hm : 0 < m) (r : ℝ) (s : Chart n X → V → ℂ)
    (hs : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (s e) z)
    (hn : ∀ (e : Chart n X) z, z ∈ e.val.target → s e z ≠ 0)
    (hc : ∀ (e g : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ g.val.source →
      s e z * chartJac e g z ^ m = s g (g.val (e.val.symm z)))
    (he : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ t, Φ t (e.val.symm z) ∈ e.val.source →
      let F := e.val ∘ Φ t ∘ e.val.symm
      s e (F z) = (Real.exp (r * t) : ℂ) *
        (LinearMap.toMatrix' (fderiv ℂ F z).toLinearMap).det ^ m * s e z) :
    ∃ Ω : PositiveVolume n X, ricciVolume Ω = 0 ∧
      (∀ (e : Chart n X) z, z ∈ e.val.target →
        Real.log (Ω.density e z) = Real.log (normSq ((s e z)⁻¹)) / (m : ℝ)) ∧
      ddC n X (hw.conePotential f Ω) = w ∧
      ∀ (e : Chart n X) z, z ∈ e.val.target →
        fderiv ℝ (hw.conePotential f Ω ∘ e.val.symm) z (I • hw.chartGradient f e z) = 0 := by
  obtain ⟨ht,htn,htc⟩ := canonical_frame_of_anticanonical m s hs hn hc
  obtain ⟨Ω,hΩ,hlog⟩ := exists_canonical_density m hm (fun e ↦ (s e)⁻¹) ht htn htc
  refine ⟨Ω,hΩ,hlog,hw.ddC_conePotential f Ω heq hΩ,?_⟩
  intro e z hz
  let F := fun t ↦ e.val ∘ Φ t ∘ e.val.symm
  let A := hw.chartGradient f e
  have hA := (ha e z hz).differentiableAt (by simp)
  have h0 : F 0 =ᶠ[𝓝 z] id := by
    filter_upwards [e.val.open_target.eventually_mem hz] with y hy
    simp only [F, Function.comp_apply, Φ.map_zero_apply, e.val.right_inv hy, id_eq]
  have hv : ∀ᶠ y in 𝓝 z, HasDerivAt (fun t ↦ F t y) (A y) 0 := by
    filter_upwards [e.val.open_target.eventually_mem hz] with y hy
    have h := hflow (e.val.symm y) 0 e (by rw [Φ.map_zero_apply]; exact e.val.map_target hy)
    rw [Φ.map_zero_apply, e.val.right_inv hy] at h
    exact h
  have hΦ : Continuous (fun t ↦ Φ t (e.val.symm z)) := Φ.continuous continuous_id continuous_const
  have hu : ∀ᶠ t in 𝓝 (0 : ℝ), Φ t (e.val.symm z) ∈ e.val.source :=
    hΦ.continuousAt.eventually (e.val.open_source.eventually_mem
      (by dsimp only; rw [Φ.map_zero_apply]; exact e.val.map_target hz))
  have hd := (hs e z hz).differentiableAt (by simp)
  have hi := anticanonical_derivative m r (s e) F A hd h0
    (hreg 0 e e z hz hu.self_of_nhds).2
    (hu.mono fun t ht' ↦ (hreg t e e z hz ht').1.differentiableAt two_ne_zero)
    hA hv (hu.mono (he e z hz))
  have hinv := canonical_eigen_of_anticanonical m r (s e) A hd (hn e z hz) hi
  exact hw.conePotential_rotated_zero f Ω e hz hA
    (hw.rotated_density_of_eigenform f Ω e hz hm ((ht e z hz).differentiableAt (by simp))
      (htn e z hz) (hlog e) hinv)

end LeanGeometry.Kahler.IsPositiveForm
