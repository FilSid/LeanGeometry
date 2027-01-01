module

import LeanGeometry.Bridges.Kahler.ShrinkerCirclePartition
import LeanGeometry.Bridges.Kahler.ShrinkerCircleQuotientChart
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open Filter KAWA MulAction Set
open scoped Manifold ContDiff Distributions Topology

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x) (D : hw.CircleQuotientChart u hgen t x')

local notation "E" => (Fin (m + 1) → ℂ)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

local notation "F" => (E [⋀^Fin (m + m)]→L[ℝ] ℂ)
local notation "U₀" => (Set (Fin (m + 2 - 1) → ℂ))

-- The chart family can be chosen from the regular Hamiltonian level.
example [T2Space X] [FaithfulSMul Circle X] [PreconnectedSpace X]
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 2) → ℂ) 𝓘(ℂ, Fin (m + 2) → ℂ) ω
      (fun y : X ↦ g • y))
    (hreg : TauCeti.IsRegularValue 𝓘(ℝ, Fin (m + 2) → ℂ) 𝓘(ℝ, ℝ) u t)
    (hc : IsCompact {b | u b = t}) :
    ∃ (s : Finset Q) (a : ↥s → hw.circleLevel u hgen t)
      (A : ∀ i, hw.CircleQuotientChart u hgen t (a i))
      (φ : ↥s → Q → ℝ) (K : ↥s → Set Q),
      (∀ i, IsCompact (K i)) ∧ (∀ i, K i ⊆ (A i).V) ∧
      (∀ i q, q ∉ K i → φ i q = 0) ∧ (∀ i q, 0 ≤ φ i q) ∧
      (∀ q, ∑ i, φ i q = 1) ∧
      (∀ i, ContDiffOn ℝ ∞ (φ i ∘ (A i).proj) ((A i).U : U₀)) := by
  let A (y : hw.circleLevel u hgen t) :=
    (hw.nonempty_circleQuotientChart u hgen hh t hreg y).some
  have hv (q : Q) : ∃ i, q ∈ (A i).V := by
    obtain ⟨i, rfl⟩ := Quotient.exists_rep q
    exact ⟨i, (A i).mem_V⟩
  obtain ⟨s, l, φ, K, hk, hsub, hz, hn, hsum, hd⟩ :=
    exists_finite_partition_proj A hh hc hv
  exact ⟨s, l, fun i ↦ A (l i), φ, K, hk, hsub, hz, hn, hsum, fun i ↦ hd _ (A (l i)) i⟩

assert_no_sorry exists_finite_partition_proj

example [T2Space X] {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → hw.circleLevel u hgen t} {b : κ → hw.circleLevel u hgen t}
    (A : ∀ i, hw.CircleQuotientChart u hgen t (a i))
    (B : ∀ j, hw.CircleQuotientChart u hgen t (b j))
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 2) → ℂ) 𝓘(ℂ, Fin (m + 2) → ℂ) ω
      (fun y : X ↦ g • y))
    (hp : ∀ (g : Circle) (q : Chart (m + 2) X) z, z ∈ q.val.target →
      ∀ v p, pullbackPairing w (fun y : X ↦ g • y) q z v p = w.val q z ![v, p])
    {φ : ι → Q → ℝ} {ψ : κ → Q → ℝ} {K : ι → Set Q} {L : κ → Set Q}
    {T : ι → E → F} {S : κ → E → F}
    (hk : ∀ i, IsCompact (K i)) (hl : ∀ j, IsCompact (L j))
    (hA : ∀ i, K i ⊆ (A i).V) (hB : ∀ j, L j ⊆ (B j).V)
    (ha : ∀ i q, q ∉ K i → φ i q = 0) (hb : ∀ j q, q ∉ L j → ψ j q = 0)
    (h₁ : ∀ q, ∑ i, φ i q = 1) (h₂ : ∀ q, ∑ j, ψ j q = 1)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i ∘ (A i).proj) ((A i).U : U₀))
    (hψ : ∀ j, ContDiffOn ℝ ∞ (ψ j ∘ (B j).proj) ((B j).U : U₀))
    (hT : ∀ i, ContDiffOn ℝ ∞ (T i) ((A i).U : U₀))
    (hS : ∀ j, ContDiffOn ℝ ∞ (S j) ((B j).U : U₀))
    (ht : ∀ i (g : stabilizer Circle (a i).val) (z : E), z ∈ (A i).U →
      T i z = (T i ((A i).ρ g z)).compContinuousLinearMap (((A i).ρ g).restrictScalars ℝ))
    (hs : ∀ j (g : stabilizer Circle (b j).val) (z : E), z ∈ (B j).U →
      S j z = (S j ((B j).ρ g z)).compContinuousLinearMap (((B j).ρ g).restrictScalars ℝ))
    (he : ∀ i j (P : E → E) (z : E), z ∈ (A i).liftedOverlap (B j) →
      P z ∈ (B j).liftedOverlap (A i) → IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω P z →
      (∀ᶠ y in 𝓝 z, (A i).proj y = (B j).proj (P y)) →
      T i z = (S j (P z)).compContinuousLinearMap (fderiv ℝ P z)) :
    (∑ i, ((A i).smoothRicciPairing ((A i).weightedLift (φ i) (T i)) +
      (2 * Real.pi) • (A i).ramificationPairing ((A i).weightedLift (φ i) (T i)))) =
    ∑ j, ((B j).smoothRicciPairing ((B j).weightedLift (ψ j) (S j)) +
      (2 * Real.pi) • (B j).ramificationPairing ((B j).weightedLift (ψ j) (S j))) := by
  have h := sum_weightedPairings_eq A B hh hp hk hl hA hB ha hb h₁ h₂ hφ hψ hT hS ht hs he
  have hr := congrArg Prod.fst h
  have hd := congrArg Prod.snd h
  simp only [Prod.fst_sum, Prod.snd_sum, weightedPairings] at hr hd
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum,
    hr, hd]

assert_no_sorry weightedPairings
assert_no_sorry weightedPairings_sum
assert_no_sorry sum_weightedPairings_eq

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
