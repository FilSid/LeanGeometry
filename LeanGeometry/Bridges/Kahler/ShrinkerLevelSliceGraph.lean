module

public import LeanGeometry.Bridges.Kahler.ShrinkerLevelSliceHeight
public import LeanGeometry.Bridges.Kahler.ShrinkerLevelSliceTopology
public import Mathlib.RepresentationTheory.Continuous.Basic

/-! # Equivariant sections of an invariant level in complex flow coordinates -/

public section
namespace LeanGeometry.Kahler

open Filter Complex
open scoped Topology ContDiff

variable {X E : Type*} [TopologicalSpace X] [MulAction Circle X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Module ℂ E]

/-- The height is invariant under the finite group by uniqueness.
The graph at the central level is a section of the actual invariant subspace.
The formula for the section, and hence equivariance, is local at zero. -/
theorem exists_equivariant_level_slice (u : X → ℝ) (t : ℝ)
    (hu : ∀ (g : Circle) x, u (g • x) = u x)
    (S : SubMulAction Circle X) (hs : ∀ a : X, a ∈ S ↔ u a = t) (x : S)
    (H : Subgroup Circle) [Finite H] (ρ : ContRepresentation ℂ H E)
    (F : ℂ × E → X) (h0 : F 0 = x.val) (hF : IsLocalHomeomorphOn F {0})
    (hr : ∀ᶠ v in 𝓝 (0 : ℂ × E), ContDiffAt ℝ ∞ (u ∘ F) v)
    (hd : fderiv ℝ (u ∘ F) 0 (I, 0) ≠ 0)
    (hact : ∀ᶠ v in 𝓝 (0 : ℂ × E), F v = Circle.exp v.1.re • F (v.1.im • I, v.2))
    (he : ∀ h : H, ∀ᶠ v in 𝓝 (0 : ℂ × E), F (v.1, ρ h v.2) = h.val • F v) :
    ∃ y : ℝ × E → ℝ, y (t, 0) = 0 ∧
      (∀ᶠ p in 𝓝 (t, (0 : E)), ContDiffAt ℝ ∞ y p ∧
        u (F (y p • I, p.2)) = p.1 ∧ ∀ h : H, y (p.1, ρ h p.2) = y p) ∧
      (∀ᶠ v in 𝓝 ((t, (0 : E)), (0 : ℝ)), u (F (v.2 • I, v.1.2)) = v.1.1 ↔ y v.1 = v.2) ∧
      ∃ σ : E → S, σ 0 = x ∧
        (∀ᶠ z in 𝓝 (0 : E), (σ z : X) = F (y (t, z) • I, z)) ∧
        (∀ᶠ z in 𝓝 (0 : E), ∀ h : H, σ (ρ h z) = h.val • σ z) ∧
        IsLocalHomeomorphOn (fun p : Circle × E ↦ p.1 • σ p.2) {(1, 0)} := by
  classical
  have ht : (u ∘ F) 0 = t := by
    rw [Function.comp_apply, h0]
    exact (hs x.val).mp x.property
  have h := exists_smooth_level_height (u ∘ F) hr hd
  rw [ht] at h
  obtain ⟨y, hy, hys, huniq⟩ := h
  let a : ℝ × E := (t, 0)
  have hyt : Tendsto y (𝓝 a) (𝓝 0) := hy ▸ hys.self_of_nhds.1.continuousAt
  have hT : Tendsto (fun p : ℝ × E ↦ (y p • I, p.2)) (𝓝 a) (𝓝 0) := by
    have hz : (0 : ℂ × E) = ((0 : ℝ) • I, 0) := by rw [zero_smul]; rfl
    rw [hz]
    exact (hyt.smul tendsto_const_nhds).prodMk_nhds continuousAt_snd
  have hρ (h : H) : Tendsto (ρ h) (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using (ρ h).continuous.tendsto 0
  have hinv : ∀ᶠ p in 𝓝 a, ∀ h : H, y (p.1, ρ h p.2) = y p := by
    apply eventually_all.mpr
    intro h
    have h' : Tendsto (fun p : ℝ × E ↦ ((p.1, ρ h p.2), y p))
        (𝓝 a) (𝓝 ((t, 0), 0)) :=
      (continuousAt_fst.prodMk_nhds ((hρ h).comp (continuous_snd.tendsto a))).prodMk_nhds hyt
    filter_upwards [h'.eventually huniq, hT.eventually (he h), hys] with p hp hF' hval
    apply hp.mp
    change u (F (y p • I, ρ h p.2)) = p.1
    change F (y p • I, ρ h p.2) = h.val • F (y p • I, p.2) at hF'
    rw [hF', hu]
    exact hval.2
  refine ⟨y, hy, (hys.and hinv).mono fun p hp ↦ ⟨hp.1.1, hp.1.2, hp.2⟩, huniq, ?_⟩
  let j := fun z : E ↦ (t, z)
  have hj : Tendsto j (𝓝 0) (𝓝 a) := tendsto_const_nhds.prodMk_nhds tendsto_id
  let A := fun z : E ↦ F (y (j z) • I, z)
  let σ := fun z ↦ if hz : A z ∈ S then (⟨A z, hz⟩ : S) else x
  have hσ : ∀ᶠ z in 𝓝 0, (σ z : X) = A z := by
    filter_upwards [hj.eventually hys] with z hz
    have ha : A z ∈ S := (hs _).mpr hz.2
    simp only [σ, dite_eq_left ha]
  have hσ₀ : σ 0 = x := by
    apply Subtype.ext
    rw [hσ.self_of_nhds]
    change F (y (t, 0) • I, (0 : E)) = _
    rw [hy, zero_smul]
    exact h0
  refine ⟨σ, hσ₀, hσ, ?_, ?_⟩
  · apply eventually_all.mpr
    intro h
    filter_upwards [hσ, (hρ h).eventually hσ, hj.eventually hinv,
      (hT.comp hj).eventually (he h)] with z hz hz' hi he'
    apply Subtype.ext
    change (σ (ρ h z) : X) = h.val • (σ z : X)
    rw [hz', hz]
    change F (y (t, ρ h z) • I, ρ h z) = _
    rw [show y (t, ρ h z) = y (j z) from hi h]
    exact he'
  refine isLocalHomeomorphOn_level_slice S σ F hF hact (y ∘ j) hy ?_ hσ ?_
  · filter_upwards [hj.eventually hys] with z hz
    exact hz.1.continuousAt.comp (continuousAt_const.prodMk_nhds continuousAt_id)
  have ht' : Tendsto (fun v : ℂ × E ↦ ((t, v.2), v.1.im)) (𝓝 0) (𝓝 ((t, 0), 0)) :=
    (tendsto_const_nhds.prodMk_nhds continuousAt_snd).prodMk_nhds
      (continuous_im.continuousAt.comp continuousAt_fst)
  filter_upwards [ht'.eventually huniq, hact] with v hq hv
  intro hmem
  apply hq.mp
  have hval := (hs _).mp hmem
  rw [hv, hu] at hval
  exact hval

end LeanGeometry.Kahler
