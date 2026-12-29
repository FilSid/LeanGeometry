module

public import TauCeti.Analysis.Distribution.SingularSupport
public import Mathlib.Geometry.Manifold.ContMDiffMap
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Smooth representatives of weak kernel elements

A local smooth distributional representative agrees almost everywhere
with any locally integrable representative. For a measure of full
support the continuous representatives agree on overlaps, so a σ-compact
manifold admits a single smooth representative.
-/

public section
namespace LeanGeometry.Kahler

open Distribution TopologicalSpace Set MeasureTheory Filter
open scoped Distributions ContDiff Topology Manifold

variable {n : ℕ}
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "V" => (Fin n → ℂ)

/-- Local almost-everywhere identification does not require a
continuous representative in advance. -/
theorem exists_smooth_ae_of_notMem_singularSupport
    {U : Opens E} {f : E → ℂ} (hf : LocallyIntegrableOn f U volume)
    {x : E} (hx : x ∈ U)
    (h : x ∉ (ofFun U f volume ⊤).singularSupport) :
    ∃ (W : Set E) (g : E → ℂ), IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      ContDiffOn ℝ ∞ g W ∧ f =ᵐ[volume.restrict W] g := by
  obtain ⟨A, ha, hxA, g, hg, he⟩ := (notMem_singularSupport_iff hx).mp h
  let W : Opens E := ⟨(U : Set E) ∩ A, U.isOpen.inter ha⟩
  have hu : (W : Set E) ⊆ U := inter_subset_left
  have hv : (W : Set E) ⊆ A := inter_subset_right
  have hf' := hf.mono_set hu
  have hg' := (hg.continuousOn.mono hv).locallyIntegrableOn (μ := volume) W.isOpen.measurableSet
  refine ⟨W, g, W.isOpen, ⟨hx, hxA⟩, hu, hg.mono hv, ofFun_injective (n := ⊤) hf' hg' ?_⟩
  ext φ
  let ψ : 𝓓(U, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hu⟩
  have hψ := he ψ (φ.tsupport_subset.trans hv)
  rw [ofFun_apply hf] at hψ
  rw [ofFun_apply hf', ofFun_apply hg']
  exact hψ

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure]

section
variable [SigmaCompactSpace X]

/-- Glue smooth local representatives without a global choice of chart
or a partition of unity. -/
theorem exists_smooth_ae_of_local_of_sigmaCompact {f : X → ℂ}
    (hl : ∀ x, ∃ (W : Set X) (g : X → ℂ), IsOpen W ∧ x ∈ W ∧
      ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ g W ∧ f =ᵐ[μ.restrict W] g) :
    ∃ g : C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯, f =ᵐ[μ] (g : X → ℂ) := by
  choose W g ho hx hg he using hl
  let G (x : X) := g x x
  have heq (x : X) : EqOn G (g x) (W x) := by
    intro y hy
    have h₁ : f =ᵐ[μ.restrict (W y ∩ W x)] g y :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (he y)
    have h₂ : f =ᵐ[μ.restrict (W y ∩ W x)] g x :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (he x)
    exact Measure.eqOn_open_of_ae_eq (h₁.symm.trans h₂) ((ho y).inter (ho x))
      ((hg y).continuousOn.mono inter_subset_left) ((hg x).continuousOn.mono inter_subset_right)
      ⟨hx y, hy⟩
  have hG : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ G := by
    intro x
    refine ((hg x).contMDiffAt ((ho x).mem_nhds (hx x))).congr_of_eventuallyEq ?_
    exact ((ho x).eventually_mem (hx x)).mono fun y hy ↦ heq x hy
  refine ⟨⟨G, hG⟩, ?_⟩
  have hc : univ ⊆ ⋃ x, W x := fun y _ ↦ mem_iUnion.mpr ⟨y, hx y⟩
  obtain ⟨s, hs₀, hs⟩ := isLindelof_univ.elim_countable_subcover W ho hc
  have ht : f =ᵐ[μ.restrict (⋃ i ∈ s, W i)] G := by
    refine (ae_eq_restrict_biUnion_iff W hs₀ f G).mpr fun i _ ↦ ?_
    filter_upwards [he i, ae_restrict_mem (ho i).measurableSet] with y hfy hy
    exact hfy.trans (heq i hy).symm
  rw [univ_subset_iff.mp hs, Measure.restrict_univ] at ht
  exact ht

end

variable [CompactSpace X]

/-- Specialization to compact manifolds. -/
theorem exists_smooth_ae_of_local {f : X → ℂ}
    (hl : ∀ x, ∃ (W : Set X) (g : X → ℂ), IsOpen W ∧ x ∈ W ∧
      ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ g W ∧ f =ᵐ[μ.restrict W] g) :
    ∃ g : C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯, f =ᵐ[μ] (g : X → ℂ) :=
  exists_smooth_ae_of_local_of_sigmaCompact hl

end LeanGeometry.Kahler
