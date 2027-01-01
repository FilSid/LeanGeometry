module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleRicciRestriction
public import LeanGeometry.Bridges.Kahler.ShrinkerCirclePartition

/-! # Finite partitions on regular levels with the reduced Ricci identity -/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA MulAction Set
open scoped Manifold ContDiff

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] [T3Space X] {w : ↥(closedForms (m + 2) X)}

local notation "E" => (Fin (m + 1) → ℂ)
local notation "U₀" => (Set (Fin (m + 2 - 1) → ℂ))
local notation "M" => 𝓘(ℂ, Fin (m + 2) → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯

section

variable [MulAction Circle X] [ContinuousSMul Circle X] [FaithfulSMul Circle X]
    [PreconnectedSpace X] (hw : IsPositiveForm w) (u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯)
    (hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0)
    {f : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯} {c : ℝ}

/-- Every compact regular level admits a finite partition of unity subordinate
to quotient charts on which both the level variation and the reduced Ricci
identity hold at every lift. Each weight is smooth in every quotient chart. -/
theorem exists_finite_partition_reducedRicci (hs : IsKahlerRicciShrinker w f c)
    (hhol : ∀ g : Circle, ContMDiff M M ω (fun b : X ↦ g • b))
    (hf : ∀ (g : Circle) (b : X), f (g • b) = f b)
    (hm : ∀ b, hw.momentOperator f c u b = 0)
    (t : ℝ) (hreg : TauCeti.IsRegularValue 𝓘(ℝ, Fin (m + 2) → ℂ) 𝓘(ℝ, ℝ) u t)
    (hc : IsCompact {b | u b = t}) :
    let Q := orbitRel.Quotient Circle (hw.circleLevel u hgen t)
    ∃ (s : Finset Q) (a : ↥s → hw.circleLevel u hgen t)
      (A : ∀ i, hw.CircleQuotientChart u hgen t (a i))
      (φ : ↥s → Q → ℝ) (K : ↥s → Set Q),
      (∀ i, IsCompact (K i)) ∧ (∀ i, K i ⊆ (A i).V) ∧
      (∀ i q, q ∉ K i → φ i q = 0) ∧ (∀ i q, 0 ≤ φ i q) ∧
      (∀ q, ∑ i, φ i q = 1) ∧
      (∀ (y : hw.circleLevel u hgen t) (B : hw.CircleQuotientChart u hgen t y) i,
        ContDiffOn ℝ ∞ (φ i ∘ B.proj) (B.U : U₀)) ∧
      ∀ i, ∀ z ∈ (A i).U,
        HasDerivAt (fun r ↦ (A i).reducedForm r z)
          ((2 : ℝ) • localDDC (fun b : E ↦ (A i).y (t, b)) z) t ∧
        (A i).reducedRicci z = c • (A i).reducedForm t z -
          (c * t) • deriv (fun r ↦ (A i).reducedForm r z) t +
          localDDC ((A i).ricciCorrection f) z := by
  intro Q
  choose C hC using hw.exists_circleQuotientChart_reducedRicci u hgen hs hhol hf hm t hreg
  have hv (q : Q) : ∃ x, q ∈ (C x).V := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    exact ⟨x, (C x).mem_V⟩
  obtain ⟨s, a, φ, K, hk, hsub, hz, hn, hone, hd⟩ :=
    CircleQuotientChart.exists_finite_partition_proj C hhol hc hv
  exact ⟨s, a, fun i ↦ C (a i), φ, K, hk, hsub, hz, hn, hone, hd, fun i ↦ hC (a i)⟩

end

end LeanGeometry.Kahler.IsPositiveForm
