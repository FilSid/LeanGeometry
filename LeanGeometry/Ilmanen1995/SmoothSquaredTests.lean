module

public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Countable smooth tests with controlled compact support -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set TopologicalSpace
open scoped CompactlySupported ContDiff Topology

private theorem exists_seq_smooth_supported_approx
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [SecondCountableTopology E] {K : Set E} (hK : IsCompact K) :
    ∃ ψ : ℕ → C_c(E, ℝ), (∀ m, ContDiff ℝ ∞ (ψ m) ∧ tsupport (ψ m) ⊆ K) ∧
      ∀ (f : C_c(E, ℝ)), tsupport f ⊆ K → ∀ ε > 0,
        ∃ m, ∀ x ∈ K, |f x - ψ m x| ≤ ε := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let P := {f : C_c(E, ℝ) | ContDiff ℝ ∞ f ∧ tsupport f ⊆ K}
  let r (f : P) : C(K, ℝ) := f.val.toContinuousMap.restrict K
  let S := range r
  have hZero : (0 : C_c(E, ℝ)) ∈ P := by
    exact ⟨contDiff_const, by simp⟩
  let : Nonempty S := ⟨⟨r ⟨0, hZero⟩, mem_range_self _⟩⟩
  obtain ⟨a, ha⟩ := exists_dense_seq S
  choose b hb using fun n ↦ (a n).property
  refine ⟨fun n ↦ (b n).val, fun n ↦ (b n).property, ?_⟩
  intro f hf ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  obtain ⟨g, hg, hfg, hS⟩ := f.continuous.exists_contDiff_approx (⊤ : ℕ∞)
    (ε := fun _ ↦ ε / 2) continuous_const (fun _ ↦ hhalf)
  have htg : tsupport g ⊆ K := (closure_mono hS).trans hf
  let G : C_c(E, ℝ) := ⟨⟨g,hg.continuous⟩, hK.of_isClosed_subset isClosed_closure htg⟩
  let Gs : S := ⟨r ⟨G,hg,htg⟩,mem_range_self _⟩
  obtain ⟨m, hm⟩ := Metric.denseRange_iff.mp ha Gs (ε / 2) hhalf
  have hdist : dist (r ⟨G,hg,htg⟩) (r (b m)) < ε / 2 := by
    change dist (r ⟨G,hg,htg⟩) (a m).val < ε / 2 at hm
    rwa [hb m]
  refine ⟨m, fun x hx ↦ ?_⟩
  have hdistx : dist (g x) ((b m).val x) < ε / 2 :=
    (ContinuousMap.dist_apply_le_dist (f := r ⟨G,hg,htg⟩) (g := r (b m)) ⟨x,hx⟩).trans_lt hdist
  rw [← Real.dist_eq]
  have hfgx : dist (f x) (g x) < ε / 2 := by rw [dist_comm]; exact hfg x
  have ht := dist_triangle (f x) (g x) ((b m).val x)
  linarith only [hfgx, hdistx, ht]

/-- On a compact exhaustion of a finite-dimensional real normed space,
one can choose a countable family of smooth compactly supported tests,
indexed by the compact set and the sequence number. Their squares
approximate every nonnegative continuous compactly supported function
uniformly, keeping the support in the same compact set. -/
public theorem exists_seq_smooth_squared_approx_on_compactExhaustion
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [SecondCountableTopology E] (K : CompactExhaustion E) :
    ∃ ψ : ℕ → ℕ → C_c(E, ℝ), (∀ j m, ContDiff ℝ ∞ (ψ j m) ∧ tsupport (ψ j m) ⊆ K j) ∧
      ∀ (f : C_c(E, ℝ)) j, (∀ x, 0 ≤ f x) → tsupport f ⊆ K j →
        ∀ ε > 0, ∃ m, ∀ x ∈ K j, |f x - ψ j m x ^ 2| ≤ ε := by
  choose ψ hψ happrox using fun j ↦ exists_seq_smooth_supported_approx (K.isCompact j)
  refine ⟨ψ, hψ, ?_⟩
  intro f j hf hfs ε hε
  let s : C_c(E, ℝ) :=
    ⟨⟨fun x ↦ Real.sqrt (f x), Real.continuous_sqrt.comp f.continuous⟩,
      f.hasCompactSupport.comp_left Real.sqrt_zero⟩
  have hsf : tsupport s ⊆ tsupport f := by
    apply closure_mono
    intro x hx
    by_contra hf₀
    exact (mem_support.mp hx) (by change Real.sqrt (f x) = 0; rw [notMem_support.mp hf₀, Real.sqrt_zero])
  have hss : tsupport s ⊆ K j := hsf.trans hfs
  let B : ℝ := ‖s.toBoundedContinuousFunction‖
  have hB : 0 ≤ B := norm_nonneg _
  let δ := min 1 (ε / (1 + 2 * B))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδε : δ * (1 + 2 * B) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨m, hm⟩ := happrox j s hss δ hδ
  refine ⟨m, fun x hx ↦ ?_⟩
  have hBx : |s x| ≤ B := by
    rw [← Real.norm_eq_abs]
    exact s.toBoundedContinuousFunction.norm_coe_le_norm x
  have hsum : |s x + ψ j m x| ≤ 1 + 2 * B := by
    have hEq : s x + ψ j m x = (s x + s x) - (s x - ψ j m x) := by ring
    rw [hEq]
    have h₁ := abs_sub (s x + s x) (s x - ψ j m x)
    have h₂ := abs_add_le (s x) (s x)
    linarith only [h₁, h₂, hm x hx, hδ₁, hBx]
  have hsx : s x ^ 2 = f x := Real.sq_sqrt (hf x)
  calc
    _ = |(s x - ψ j m x) * (s x + ψ j m x)| := by rw [← hsx]; congr 1; ring
    _ = |s x - ψ j m x| * |s x + ψ j m x| := abs_mul _ _
    _ ≤ δ * (1 + 2 * B) :=
      mul_le_mul (hm x hx) hsum (abs_nonneg _) hδ.le
    _ ≤ ε := hδε

end LeanGeometry.Ilmanen1995
