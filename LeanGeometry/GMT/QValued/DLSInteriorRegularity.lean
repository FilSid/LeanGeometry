module

public import LeanGeometry.GMT.QValued.DLSComparison

/-! # Interior regularity in dimension at least two

We first give the results for fixed m, n, Q. The proof isolates the
dependence of the exponent on the comparison constant in Proposition 3.10.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric TopologicalSpace
open scoped ENNReal NNReal Topology
attribute [local instance] matchingMetric

theorem dls_radial_exponent_of_filling {d n Q : ℕ} {C : ℝ}
    (hd : 3 ≤ d+1) (hC : 0 < C) (hgap : C < 1 / (((d+1:ℕ):ℝ)-2))
    (h : DLSFillingBound d n Q C) :
    0 < 1/C - (((d+1:ℕ):ℝ)-2) ∧
      ∀ {U : Opens (Source (d+1))} {f : Source (d+1) → Sym (Source n) Q},
        IsDirMinimizing U f → DLSRadialInequality U f (1/C - (((d+1:ℕ):ℝ)-2)) := by
  have hpos : (2:ℝ) < ((d+1:ℕ):ℝ) := by exact_mod_cast hd
  constructor
  · rw [sub_pos,lt_div_iff₀ hC,mul_comm]
    exact (lt_div_iff₀ (by positivity)).mp hgap
  intro U f hf
  exact dls_radial_inequality_of_tangential_estimate hC le_rfl hf (h.tangential hC.le hf)

theorem dls_radial_exponent (m n Q : ℕ) [NeZero m] [NeZero n] [NeZero Q] (hm : 2 ≤ m) :
    ∃ α : ℝ, 0 < α ∧ ∀ {c : Source m} {s : ℝ} {g : Source m → Sym (Source n) Q},
      IsDirMinimizing ⟨ball c s,isOpen_ball⟩ g → DLSRadialInequality ⟨ball c s,isOpen_ball⟩ g α := by
  rcases eq_or_lt_of_le hm with h|h
  · subst m
    have := NeZero.pos Q
    exact ⟨1 / (Q:ℝ),by positivity,fun {_ _ _} h => h.planar_radial_inequality isBounded_ball⟩
  cases m with
  | zero => omega
  | succ d =>
    obtain ⟨C,hC,hC',hc⟩ := dls_strict_filling h Q n
    obtain ⟨hp,hr⟩ := dls_radial_exponent_of_filling h hC hC' hc
    exact ⟨_,hp,fun {_ _ _} h => hr h⟩

/-- Quantitative interior estimate for fixed finite-dimensional target. -/
theorem dls_theorem_3_9_fixed_target (m n Q : ℕ) [NeZero m] [NeZero n] [NeZero Q]
    (hm : 2 ≤ m) :
    ∃ α : ℝ, 0 < α ∧ ∀ δ : ℝ, δ < 1 → ∃ C : ℝ, 0 ≤ C ∧
      ∀ {c : Source m} {f : Source m → Sym (Source n) Q},
        IsDirMinimizing ⟨ball c 1,isOpen_ball⟩ f →
        f =ᵐ[volume.restrict (ball c δ)] dlsEssentialRep f ∧
        ∀ x ∈ ball c δ, ∀ y ∈ ball c δ,
          matchingDist (dlsEssentialRep f x) (dlsEssentialRep f y) ≤
            C * Real.sqrt (dlsBallEnergy f c 1) * dist x y ^ α := by
  obtain ⟨α,hα,h⟩ := dls_radial_exponent m n Q hm
  refine ⟨α,hα,fun δ hδ => ?_⟩
  obtain ⟨C,hC,hc⟩ := dls_holder_of_radial_inequality m hα hδ
  exact ⟨C,hC,fun {_ _} hf => hc hf.sobolev (h hf) Subset.rfl⟩

/-- Theorem 0.9 for a fixed target, including arbitrary relatively compact
subsets of an unbounded open domain. -/
theorem dls_theorem_0_9_fixed_target (m n Q : ℕ) [NeZero m] [NeZero n] [NeZero Q]
    (hm : 2 ≤ m) :
    ∃ α : ℝ≥0, 0 < α ∧ ∀ {U : Opens (Source m)} {f : Source m → Sym (Source n) Q},
      IsDirMinimizing U f → DLSInteriorHolder U f α := by
  obtain ⟨α,hα,h⟩ := dls_radial_exponent m n Q hm
  refine ⟨⟨α,hα.le⟩,hα,fun {U f} hf => dls_interior_holder_of_radial_inequality hα ?_⟩
  intro x R _ hx
  have ht := hf.mono_bounded (U := ⟨ball x R,isOpen_ball⟩) isBounded_ball hx
  exact ⟨ht.sobolev,h ht⟩

end LeanGeometry.QValued
