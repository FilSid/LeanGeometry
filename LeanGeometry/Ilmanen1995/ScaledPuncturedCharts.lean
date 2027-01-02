module

public import TauCeti.Geometry.Manifold.Instances.PunctureFilling
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.NormNum

/-! # Rescaling the punctured discs of a fixed puncture filling

Restrict each end to a smaller disc and rescale to the punctured unit disc.
For an ambient map whose distance from the missing centre is proportional
to the radial coordinate, closed inner regions remain closed in the original
surface even though the centre is absent.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function Metric Set Topology TauCeti
open scoped ContDiff Manifold

local notation "IC" => 𝓘(ℝ, ℂ)
local notation "D" => ball (0 : ℂ) 1 \ {0}
local notation "𝔻*" => Set.Elem (D)

variable {Y ι : Type*} [TopologicalSpace Y]

section Charts

variable [ChartedSpace ℂ Y] {φ : ι → 𝔻* → Y}

private theorem exists_scaledPuncturedChart {i : ι} (hi : IsOpenEmbedding (φ i))
    (ha : PunctureFilling.puncturedDiscChart hi ∈ IsManifold.maximalAtlas IC ∞ Y)
    {l : ℝ} (hl : 0 < l) (hl1 : l < 1) :
    ∃ e : OpenPartialHomeomorph Y ℂ, e.target = D ∧
      e.source = φ i '' {z | ‖(z : ℂ)‖ < l} ∧
      ContMDiffOn IC IC ∞ e e.source ∧ ContMDiffOn IC IC ∞ e.symm e.target ∧
      ∀ z : 𝔻*, e (φ i z) = l⁻¹ • (z : ℂ) := by
  let d := PunctureFilling.puncturedDiscChart hi
  let h : ℂ ≃ₜ ℂ := Homeomorph.smulOfNeZero l hl.ne'
  let g := h.symm.toOpenPartialHomeomorph.trans
    (OpenPartialHomeomorph.ofSet (D) (isOpen_ball.sdiff isClosed_singleton))
  have hscale (a : ℝ) : ContMDiff IC IC ∞ (fun z : ℂ ↦ a • z) :=
    (contDiff_id.const_smul a).contMDiff
  refine ⟨d.trans g, ?_, ?_, ?_, ?_, ?_⟩
  · ext z
    change ((z ∈ (D) ∧ l • z ∈ univ) ∧ l • z ∈ d.target) ↔ z ∈ (D)
    rw [show d.target = D from PunctureFilling.puncturedDiscChart_target hi]
    refine ⟨fun hz ↦ hz.1.1, fun hz ↦ ⟨⟨hz, mem_univ _⟩, ?_, ?_⟩⟩
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hl.le]
      exact (mul_lt_of_lt_one_right hl (mem_ball_zero_iff.mp hz.1)).trans hl1
    · exact smul_ne_zero hl.ne' (show z ≠ 0 from hz.2)
  · ext x
    change (x ∈ d.source ∧ d x ∈ univ ∧ l⁻¹ • d x ∈ (D)) ↔ _
    rw [show d.source = range (φ i) from PunctureFilling.puncturedDiscChart_source hi]
    constructor
    · rintro ⟨⟨z, rfl⟩, _, hz, _⟩
      unfold d at hz
      rw [PunctureFilling.puncturedDiscChart_apply, mem_ball_zero_iff,
        norm_smul, Real.norm_of_nonneg (inv_pos.mpr hl).le, inv_mul_lt_iff₀ hl, mul_one] at hz
      exact ⟨z, hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨mem_range_self z, mem_univ _, ?_⟩
      unfold d
      rw [PunctureFilling.puncturedDiscChart_apply]
      refine ⟨?_, smul_ne_zero (inv_ne_zero hl.ne') (show (z : ℂ) ≠ 0 from z.property.2)⟩
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hl).le,
        inv_mul_lt_iff₀ hl, mul_one]
      exact hz
  · exact (hscale l⁻¹).comp_contMDiffOn ((contMDiffOn_of_mem_maximalAtlas ha).mono
      (fun _ hx ↦ hx.1))
  · exact (contMDiffOn_symm_of_mem_maximalAtlas ha).comp (hscale l).contMDiffOn (fun _ hz ↦ hz.2)
  · intro z
    exact congrArg (fun w : ℂ ↦ l⁻¹ • w) (PunctureFilling.puncturedDiscChart_apply hi z)

/-- Restrict the punctured charts to radii `l i` and normalize their targets
to the punctured unit disc while retaining the original end labels. -/
public theorem exists_scaledPuncturedCharts (hφ_emb : ∀ i, IsOpenEmbedding (φ i))
    (hφ_atlas : ∀ i, PunctureFilling.puncturedDiscChart (hφ_emb i) ∈
      IsManifold.maximalAtlas IC ∞ Y) {l : ι → ℝ}
    (hl : ∀ i, 0 < l i) (hl1 : ∀ i, l i < 1) :
    ∃ e : ι → OpenPartialHomeomorph Y ℂ,
      (∀ i, (e i).target = D) ∧
      (∀ i, (e i).source = φ i '' {z | ‖(z : ℂ)‖ < l i}) ∧
      (∀ i, ContMDiffOn IC IC ∞ (e i) (e i).source) ∧
      (∀ i, ContMDiffOn IC IC ∞ (e i).symm (e i).target) ∧
      (∀ i (z : 𝔻*), e i (φ i z) = (l i)⁻¹ • (z : ℂ)) := by
  choose e ht hs hf hg he using
    fun i ↦ exists_scaledPuncturedChart (hφ_emb i) (hφ_atlas i) (hl i) (hl1 i)
  exact ⟨e, ht, hs, hf, hg, he⟩

end Charts

section Radii

variable {E : Type*} [NormedAddCommGroup E] {f : Y → E} {c : E} {R l : ℝ}
  {e : OpenPartialHomeomorph Y ℂ} {ψ : 𝔻* → Y}

/-- The radius of a normalized chart in the ambient space is the original
radius multiplied by the restriction factor. -/
public theorem norm_sub_eq_scaledPuncturedChart
    (hs : e.source = ψ '' {z | ‖(z : ℂ)‖ < l})
    (he : ∀ z : 𝔻*, e (ψ z) = l⁻¹ • (z : ℂ)) (hl : 0 < l)
    (hrad : ∀ z : 𝔻*, ‖f (ψ z) - c‖ = R * ‖(z : ℂ)‖) :
    ∀ y ∈ e.source, ‖f y - c‖ = R * l * ‖e y‖ := by
  rw [hs]
  rintro _ ⟨z, _, rfl⟩
  rw [hrad, he, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hl).le, mul_assoc,
    mul_inv_cancel_left₀ hl.ne']

private theorem isClosed_innerPuncturedChart [T2Space Y] (ht : e.target = D)
    (hf : Continuous f) (havoid : ∀ y, f y ≠ c)
    (hrad : ∀ y ∈ e.source, ‖f y - c‖ = R * ‖e y‖) {b : ℝ} (hb : b < 1) :
    IsClosed {y ∈ e.source | ‖e y‖ ≤ b} := by
  refine isClosed_iff_frequently.mpr fun y hy ↦ ?_
  obtain ⟨a, ha, hay⟩ := exists_between (norm_pos_iff.mpr (sub_ne_zero.mpr (havoid y)))
  let K := closedBall (0 : ℂ) b ∩ {z | a ≤ R * ‖z‖}
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (continuous_const.mul continuous_norm))
  have hKt : K ⊆ e.target := by
    rw [ht]
    rintro z ⟨hz, hr⟩
    refine ⟨closedBall_subset_ball hb hz, ?_⟩
    intro hz0
    have : z = 0 := hz0
    subst z
    exact ha.not_ge (by simpa using hr)
  have hcl := (hk.image_of_continuousOn (e.continuousOn_symm.mono hKt)).isClosed
  have hy' : ∀ᶠ w in 𝓝 y, a < ‖f w - c‖ :=
    (isOpen_lt continuous_const (hf.sub continuous_const).norm).eventually_mem hay
  have hmem : y ∈ e.symm '' K := by
    refine isClosed_iff_frequently.mp hcl y ((hy.and_eventually hy').mono ?_)
    rintro w ⟨⟨hw, hw'⟩, haw⟩
    rw [hrad w hw] at haw
    exact ⟨e w, ⟨mem_closedBall_zero_iff.mpr hw', haw.le⟩, e.left_inv hw⟩
  obtain ⟨z, hz, rfl⟩ := hmem
  refine ⟨e.map_target (hKt hz), ?_⟩
  rw [e.right_inv (hKt hz)]
  exact mem_closedBall_zero_iff.mp hz.1

/-- The inner part of a scaled end chart is closed in the original space
when the ambient map omits its centre. -/
public theorem isClosed_scaledPuncturedChart [T2Space Y] (ht : e.target = D)
    (hs : e.source = ψ '' {z | ‖(z : ℂ)‖ < l})
    (he : ∀ z : 𝔻*, e (ψ z) = l⁻¹ • (z : ℂ)) (hl : 0 < l)
    (hf : Continuous f) (havoid : ∀ y, f y ≠ c)
    (hrad : ∀ z : 𝔻*, ‖f (ψ z) - c‖ = R * ‖(z : ℂ)‖) :
    IsClosed {y ∈ e.source | ‖e y‖ ≤ 3 / 4} :=
  isClosed_innerPuncturedChart ht hf havoid (norm_sub_eq_scaledPuncturedChart hs he hl hrad)
    (by norm_num)

end Radii

end LeanGeometry.Ilmanen1995
