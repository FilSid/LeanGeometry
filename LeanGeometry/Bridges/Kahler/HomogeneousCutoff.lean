module

public import LeanGeometry.Bridges.Kahler.ConeCapacity
import LeanGeometry.Geometry.Kahler.ConeSupport
import LeanGeometry.Geometry.Kahler.ConeLogPotential
import LeanGeometry.Geometry.Kahler.LogWeights
import Mathlib.Topology.Maps.Proper.Basic

/-! # Cutoffs from homogeneous defining functions

The common zero set can have arbitrary dimension. Compact sublevels
come from the ambient proper potential, while semipositivity and a
bound on the derivative along ∇f follow from the holomorphic equations
and their real weights. This is an alternative to the resolution step
in Xu–Zhang §4 for the product tests used here.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Filter MeasureTheory Set Real Topology
open scoped Manifold ContDiff

variable {n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X]
  [SigmaCompactSpace X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
private local instance : MeasurableSpace X := borel X

/-- For a homogeneous family with common zero set the singular locus,
the two moments of Definition 2.7 suffice for the cutoff conditions. -/
theorem hasSublevelCutoffs_of_homogeneous (hw : IsPositiveForm w) (f : FunR)
    (hm : IsFiniteMeasure (hw.weightedVolume f))
    (hG : Integrable (hw.gradientSq f) (hw.weightedVolume f))
    {i : X → Y} (hi : IsInducing i) {F : Y → ℝ} (hF : IsProperMap F)
    (hlow : ∃ a, ∀ y, a ≤ F y) (hf : ∀ x, F (i x) = f x)
    (Φ : Flow ℝ X) (hflow : ∀ x t (e : Chart n X), Φ t x ∈ e.val.source →
      HasDerivAt (fun s ↦ e.val (Φ s x)) (hw.chartGradient f e (e.val (Φ t x))) t)
    {ι : Type*} [Fintype ι] (h : Y → ι → ℂ) (α : ι → ℝ) (hc : Continuous h)
    (hr : ∀ y, h y ≠ 0 ↔ y ∈ range i)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((h ∘ i) ∘ e.val.symm) z)
    (hs : ∀ x t k, h (i (Φ t x)) k = (exp (α k * t) : ℂ) * h (i x) k) :
    hw.HasSublevelCutoffs f := by
  let H (y : Y) := ∑ k, ‖h y k‖ ^ 2
  have hH : Continuous H := continuous_finsetSum _ fun k _ ↦
    ((continuous_apply k).comp hc).norm.pow 2
  have he (y : Y) : 0 < H y ↔ y ∈ range i := by
    rw [← hr]
    constructor
    · intro hy hz
      simp [H, hz] at hy
    intro hne
    obtain ⟨k,hk⟩ := Function.ne_iff.mp hne
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨k,Finset.mem_univ _,pow_pos (norm_pos_iff.mpr hk) _⟩
  have hn (x : X) : 0 < ∑ k, ‖(h ∘ i) x k‖ ^ 2 := (he _).mpr (mem_range_self x)
  obtain ⟨ℓ,hℓ,hd⟩ := hw.exists_log_potential f (h ∘ i) hh hn
  have hbound := hw.abs_gradientPair_log_le f ℓ Φ hflow (h ∘ i) α hn hℓ hs
  obtain ⟨a,ha⟩ := hlow
  have hK (b : ℝ) : IsCompact {y | F y ≤ b} := by
    rw [show {y | F y ≤ b} = F ⁻¹' Icc a b from Set.ext fun y ↦
      (and_iff_right (ha y)).symm]
    exact hF.isCompact_preimage isCompact_Icc
  exact hw.hasSublevelCutoffs_of_log f ℓ hm hG
    (isCompact_log_sublevel hi hK hH he hf hℓ)
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (fun x ↦ (neg_le_neg ((le_abs_self _).trans (hbound x))).trans (hd x)) hbound

end LeanGeometry.Kahler.IsPositiveForm
