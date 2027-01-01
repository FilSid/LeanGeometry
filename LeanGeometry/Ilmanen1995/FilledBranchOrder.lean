module

public import LeanGeometry.Ilmanen1995.BranchJetNorm
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Topology.DiscreteSubset
import Mathlib.Tactic.Positivity

/-! # Finite leading degree of a filled conformal shrinker chart

The branch order n means that the first nonzero Taylor term of the centred
map has degree n+1. The nonvanishing, radial norm and derivative asymptotics
are conclusions of the equation at the isolated fibre.
-/

namespace LeanGeometry.Ilmanen1995

open Asymptotics Filter Function InnerProductSpace Laplacian Set Topology TauCeti
open scoped InnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A positive radial leading coefficient for both the centred map and its
derivative. The integer n is the order of vanishing of the derivative. -/
public structure HasRadialFirstTerm (G : ℂ → E) (n : ℕ) (c : ℝ) : Prop where
  smooth : ContDiffAt ℝ ∞ G 0
  center : G 0 = 0
  pos : 0 < c
  first : HasFirstTerm G (n + 1)
  radial : ∀ w, ‖originTerm G (n + 1) w‖ = c * ‖w‖ ^ (n + 1)
  speed : ∀ w, ‖originTerm (fderiv ℝ G) n w‖ = ((n : ℝ) + 1) * c * ‖w‖ ^ n
  conformal : ∀ᶠ z in 𝓝 (0 : ℂ), ‖fderiv ℝ G z 1‖ = ‖fderiv ℝ G z Complex.I‖ ∧
      ⟪fderiv ℝ G z 1, fderiv ℝ G z Complex.I⟫_ℝ = 0

/-- Direct application to any of the common conformal charts furnished at
a filled point by the puncture-filling theorem. -/
public theorem hasRadialFirstTerm_of_conformal_chart
    {X : Type*} [TopologicalSpace X] {θ : X → E} {Q : Set E} {x : X}
    (hq : θ x ∈ Q) (hdisc : IsDiscrete (θ ⁻¹' Q)) (e : OpenPartialHomeomorph X ℂ)
    (hx : x ∈ e.source) (hF : ContDiffOn ℝ ∞ (θ ∘ e.symm) e.target)
    (h : ∀ w ∈ e.target,
      ‖fderiv ℝ (θ ∘ e.symm) w 1‖ = ‖fderiv ℝ (θ ∘ e.symm) w Complex.I‖ ∧
      ⟪fderiv ℝ (θ ∘ e.symm) w 1, fderiv ℝ (θ ∘ e.symm) w Complex.I⟫_ℝ = 0 ∧
      Δ (θ ∘ e.symm) w + (1 / 2 : ℝ) •
        (‖fderiv ℝ (θ ∘ e.symm) w 1‖ ^ 2 • (θ ∘ e.symm) w -
          ⟪(θ ∘ e.symm) w, fderiv ℝ (θ ∘ e.symm) w 1⟫_ℝ • fderiv ℝ (θ ∘ e.symm) w 1 -
          ⟪(θ ∘ e.symm) w, fderiv ℝ (θ ∘ e.symm) w Complex.I⟫_ℝ •
            fderiv ℝ (θ ∘ e.symm) w Complex.I) = 0) :
    let G := fun z : ℂ ↦ θ (e.symm (z + e x)) - θ x
    ∃ (n : ℕ) (c : ℝ), HasRadialFirstTerm G n c := by
  intro G
  let F := fun z : ℂ ↦ (θ ∘ e.symm) (z + e x)
  have h0 : F 0 = θ x := by simp [F, e.left_inv hx]
  have he : e x ∈ e.target := e.map_source hx
  have hs : ContDiffAt ℝ ∞ F 0 :=
    (show ContDiffAt ℝ ∞ (θ ∘ e.symm) (0 + e x) by
      rw [zero_add]; exact hF.contDiffAt (e.open_target.mem_nhds he)).comp 0 (f := fun z : ℂ ↦ z + e x)
        (contDiffAt_id.add contDiffAt_const)
  obtain ⟨W,hW,hWx⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hdisc x hq
  have hxW : x ∈ W := (show x ∈ W ∩ θ ⁻¹' Q by rw [hWx]; exact mem_singleton _).1
  have hadd : Tendsto (fun z : ℂ ↦ z + e x) (𝓝 0) (𝓝 (e x)) := by
    simpa using (tendsto_id (α := ℂ) (x := 𝓝 0)).add_const (e x)
  have ht : ∀ᶠ z in 𝓝 (0 : ℂ), z + e x ∈ e.target :=
    hadd.eventually (e.open_target.mem_nhds he)
  have hW' : ∀ᶠ z in 𝓝 (0 : ℂ), e.symm (z + e x) ∈ W :=
    ((e.symm.continuousAt he).tendsto.comp hadd).eventually
      (hW.mem_nhds (by rwa [e.left_inv hx]))
  have hd (z) : fderiv ℝ F z = fderiv ℝ (θ ∘ e.symm) (z + e x) := fderiv_comp_add_right _
  have hΔ : Δ F = fun z ↦ Δ (θ ∘ e.symm) (z + e x) := laplacian_comp_add_right _ _
  have hjet : ∃ n : ℕ, HasFirstTerm G (n + 1) := by
    have heq : G = fun z ↦ F z - F 0 := by rw [h0]; rfl
    rw [heq]
    apply exists_first_term_of_conformal_shrinker hs
    filter_upwards [ht.filter_mono nhdsWithin_le_nhds, hW'.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with z hz hzW hnz
    refine ⟨?_,?_⟩
    · intro h'
      have hy : e.symm (z + e x) ∈ θ ⁻¹' Q := by
        change F z ∈ Q; rw [h',h0]; exact hq
      have hyx : e.symm (z + e x) = x := by
        rw [← mem_singleton_iff, ← hWx]; exact ⟨hzW,hy⟩
      have hval := e.right_inv hz
      rw [hyx, eq_comm, add_eq_right] at hval
      exact hnz hval
    · rw [hd,hΔ]
      exact h _ hz
  obtain ⟨n,hn⟩ := hjet
  have hg : ContDiffAt ℝ ∞ G 0 := hs.sub contDiffAt_const
  have hc : ∀ᶠ z in 𝓝 (0 : ℂ), ‖fderiv ℝ G z 1‖ = ‖fderiv ℝ G z Complex.I‖ ∧
      ⟪fderiv ℝ G z 1, fderiv ℝ G z Complex.I⟫_ℝ = 0 := by
    filter_upwards [ht, (hs.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)]
      with z hz hz'
    have hder : fderiv ℝ G z = fderiv ℝ F z :=
      ((hz'.differentiableAt one_ne_zero).hasFDerivAt.sub_const (θ x)).fderiv
    rw [hder,hd]
    exact ⟨(h _ hz).1,(h _ hz).2.1⟩
  obtain ⟨c,hc',hp,hd'⟩ := hn.exists_radial_norm hg hc
  exact ⟨n,c,hg,by change F 0 - θ x = 0; rw [h0,sub_self],hc',hn,hp,hd',hc⟩

end LeanGeometry.Ilmanen1995
