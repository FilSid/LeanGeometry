module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleCutoff
public import LeanGeometry.Bridges.Kahler.ShrinkerCircleSmoothSupport
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Smooth cutoffs for compact subsets of a circle quotient -/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open Filter KAWA MulAction Set
open scoped Manifold ContDiff Topology

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X] [T2Space X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ}

local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))
local notation "U₀" => (Set (Fin (m + 2 - 1) → ℂ))
local notation "M" => 𝓘(ℂ, Fin (m + 2) → ℂ)

/-- A compact subset of an open part of the orbit space admits a cutoff
supported in that open set and smooth in every quotient chart. -/
theorem exists_contDiff_cutoff_proj_of_isCompact {ι : Type*}
    {a : ι → hw.circleLevel u hgen t} (A : ∀ i, hw.CircleQuotientChart u hgen t (a i))
    (hh : ∀ g : Circle, ContMDiff M M ω (fun y : X ↦ g • y))
    (hv : ∀ q : Q, ∃ i, q ∈ (A i).V) {W K : Set Q}
    (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W) :
    ∃ (φ : Q → ℝ) (L : Set Q), IsCompact L ∧ L ⊆ W ∧
      (∀ q, q ∉ L → φ q = 0) ∧ (∀ q, φ q ∈ Icc 0 1) ∧ (∀ q ∈ K, φ q = 1) ∧
      ∀ (y : hw.circleLevel u hgen t) (B : hw.CircleQuotientChart u hgen t y),
        ContDiffOn ℝ ∞ (φ ∘ B.proj) (B.U : U₀) := by
  classical
  have h (x : K) : ∃ (ψ : Q → ℝ) (S : Set Q), IsCompact S ∧ S ⊆ W ∧
      (∀ q, q ∉ S → ψ q = 0) ∧ (∀ q, ψ q ∈ Icc 0 1) ∧ (∀ᶠ q in 𝓝 x.val, ψ q = 1) ∧
      ∀ (y : hw.circleLevel u hgen t) (B : hw.CircleQuotientChart u hgen t y),
        ContDiffOn ℝ ∞ (ψ ∘ B.proj) (B.U : U₀) := by
    obtain ⟨i, hi⟩ := hv x.val
    have hm : x.val ∈ (A i).proj '' ((A i).U : U₀) := (A i).image_proj.symm ▸ hi
    obtain ⟨z, hz, he⟩ := hm
    obtain ⟨ψ, S, hc, hs, hz', hr, ho, hd⟩ :=
      (A i).exists_contDiff_cutoff_proj hz hW (he.symm ▸ hKW x.property)
    refine ⟨ψ, S, hc, hs.trans inter_subset_right, hz', hr, he ▸ ho, fun y B ↦ ?_⟩
    exact (A i).contDiffOn_comp_proj_of_isCompact B hh hc (hs.trans inter_subset_left) hz' hd
  choose ψ S hc hs hz hr ho hd using h
  let O (x : K) := interior {q | ψ x q = 1}
  obtain ⟨s, hcov⟩ := hK.elim_finite_subcover O (fun _ ↦ isOpen_interior)
    (fun q hq ↦ mem_iUnion.mpr ⟨⟨q, hq⟩, mem_interior_iff_mem_nhds.mpr (ho ⟨q, hq⟩)⟩)
  let φ (q : Q) := 1 - ∏ x ∈ s, (1 - ψ x q)
  refine ⟨φ, ⋃ x ∈ s, S x, s.isCompact_biUnion (fun x _ ↦ hc x),
    iUnion₂_subset fun x _ ↦ hs x, ?_, ?_, ?_, ?_⟩
  · intro q hq
    have he (x : K) (hx : x ∈ s) : 1 - ψ x q = 1 := by
      rw [hz x q (fun h ↦ hq (mem_iUnion₂.mpr ⟨x, hx, h⟩)), sub_zero]
    exact sub_eq_zero.mpr (Finset.prod_eq_one he).symm
  · intro q
    have hn (x : K) : 0 ≤ 1 - ψ x q := sub_nonneg.mpr (hr x q).2
    exact ⟨sub_nonneg.mpr (Finset.prod_le_one₀ (fun x _ ↦ hn x)
      (fun x _ ↦ sub_le_self _ (hr x q).1)), sub_le_self _ (Finset.prod_nonneg fun x _ ↦ hn x)⟩
  · intro q hq
    obtain ⟨x, hx, hxq⟩ := mem_iUnion₂.mp (hcov hq)
    have he : ψ x q = 1 := interior_subset hxq
    unfold φ
    rw [Finset.prod_eq_zero hx (sub_eq_zero.mpr he.symm), sub_zero]
  · intro y B
    change ContDiffOn ℝ ∞ (fun z ↦ 1 - ∏ x ∈ s, (1 - ψ x (B.proj z))) (B.U : U₀)
    exact contDiffOn_const.sub (contDiffOn_prod fun x _ ↦ contDiffOn_const.sub (hd x y B))

/-! ## Tests -/

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
