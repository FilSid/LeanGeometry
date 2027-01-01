module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleWeightedBranchIntegral
import LeanGeometry.Bridges.Kahler.ShrinkerCircleNormalizedRicci

/-! # Ordinary branch integrals for local ambient representatives -/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA MulAction Filter
open scoped Manifold ContDiff Topology Distributions

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ}

local notation "E" => (Fin (m + 1) → ℂ)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))
local notation "U₀" => (Set (Fin (m + 2 - 1) → ℂ))

/-- Agreement of local pullbacks over free orbits suffices to compare the
ordinary branch integrals, weak logarithmic pairings and smooth Ricci terms.
The two systems may use different target spaces and branch coordinates. -/
theorem sum_weightedBranchIntegral_and_weakLogPairing_eq_of_free [T2Space X] {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    {a : ι → hw.circleLevel u hgen t} {b : κ → hw.circleLevel u hgen t}
    (A : ∀ i, hw.CircleQuotientChart u hgen t (a i))
    (B : ∀ j, hw.CircleQuotientChart u hgen t (b j))
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 2) → ℂ) 𝓘(ℂ, Fin (m + 2) → ℂ) ω
      (fun y : X ↦ g • y))
    (hp : ∀ (g : Circle) (q : Chart (m + 2) X) z, z ∈ q.val.target →
      ∀ v p, pullbackPairing w (fun y : X ↦ g • y) q z v p = w.val q z ![v, p])
    {φ : ι → Q → ℝ} {ψ : κ → Q → ℝ} {K : ι → Set Q} {L : κ → Set Q}
    {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (P : ι → Q → Y) (R : ι → Y → Y [⋀^Fin (m + m)]→L[ℝ] ℂ)
    (P' : κ → Q → Z) (R' : κ → Z → Z [⋀^Fin (m + m)]→L[ℝ] ℂ)
    (hk : ∀ i, IsCompact (K i)) (hl : ∀ j, IsCompact (L j))
    (hA : ∀ i, K i ⊆ (A i).V) (hB : ∀ j, L j ⊆ (B j).V)
    (ha : ∀ i q, q ∉ K i → φ i q = 0) (hb : ∀ j q, q ∉ L j → ψ j q = 0)
    (h₁ : ∀ q, ∑ i, φ i q = 1) (h₂ : ∀ q, ∑ j, ψ j q = 1)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i ∘ (A i).proj) ((A i).U : U₀))
    (hψ : ∀ j, ContDiffOn ℝ ∞ (ψ j ∘ (B j).proj) ((B j).U : U₀))
    (hP : ∀ i, ContDiffOn ℝ ∞ (P i ∘ (A i).proj) ((A i).U : U₀))
    (hP' : ∀ j, ContDiffOn ℝ ∞ (P' j ∘ (B j).proj) ((B j).U : U₀))
    (hR : ∀ i q, q ∈ (A i).V → ContDiffAt ℝ ∞ (R i) (P i q))
    (hR' : ∀ j q, q ∈ (B j).V → ContDiffAt ℝ ∞ (R' j) (P' j q))
    (hfree : ∀ i j (L : E → E) (z : E), z ∈ (A i).liftedOverlap (B j) →
      L z ∈ (B j).liftedOverlap (A i) → IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω L z →
      (∀ᶠ y in 𝓝 z, (A i).proj y = (B j).proj (L y)) →
      orbitStabilizer ((A i).proj z) = ⊥ →
      (A i).ambientPullback (P i) (R i) z =
        ((B j).ambientPullback (P' j) (R' j) (L z)).compContinuousLinearMap (fderiv ℝ L z))
    (T : ∀ i, (A i).BranchCoordinateFamily)
    (S : ∀ j, (B j).BranchCoordinateFamily)
    (ht : ∀ i, (A i).DifferentiableInBranchCoordinates (φ i) (P i) (T i))
    (hs : ∀ j, (B j).DifferentiableInBranchCoordinates (ψ j) (P' j) (S j))
    (θ : ∀ i, 𝓓((A i).liftedOverlap (A i), E [⋀^Fin (m + m)]→L[ℝ] ℂ))
    (η : ∀ j, 𝓓((B j).liftedOverlap (B j), E [⋀^Fin (m + m)]→L[ℝ] ℂ))
    (he : ∀ i, ⇑(θ i) = (A i).weightedLift (φ i) ((A i).ambientPullback (P i) (R i)))
    (hf : ∀ j, ⇑(η j) = (B j).weightedLift (ψ j) ((B j).ambientPullback (P' j) (R' j))) :
    (∑ i, (A i).weightedBranchIntegral (φ i) (P i) (R i) (T i)) =
        (∑ j, (B j).weightedBranchIntegral (ψ j) (P' j) (R' j) (S j)) ∧
    (∑ i, (A i).weakLogPairing (θ i)) = (∑ j, (B j).weakLogPairing (η j)) ∧
    (∑ i, (A i).smoothRicciPairing (θ i)) = (∑ j, (B j).smoothRicciPairing (η j)) ∧
    (∑ i, (A i).weakLogPairing (θ i)) =
        (∑ i, (A i).smoothRicciPairing (θ i)) +
          (2 * Real.pi) • ∑ i, (A i).weightedBranchIntegral (φ i) (P i) (R i) (T i) := by
  have h := sum_ambientPullback_pairings_eq A B hh hp P R P' R'
    hk hl hA hB ha hb h₁ h₂ hφ hψ hP hP' hR hR' hfree
  have h₃ : (∑ i, (A i).smoothRicciPairing (θ i)) =
      (∑ j, (B j).smoothRicciPairing (η j)) := by
    simpa only [he, hf, Prod.fst_sum, weightedPairings] using congrArg Prod.fst h
  have h₄ : (∑ i, (A i).ramificationPairing (θ i)) =
      (∑ j, (B j).ramificationPairing (η j)) := by
    simpa only [he, hf, Prod.snd_sum, weightedPairings] using congrArg Prod.snd h
  have h₅ (i) : (A i).ramificationPairing (θ i) =
      (A i).weightedBranchIntegral (φ i) (P i) (R i) (T i) := by
    rw [he i]
    exact ((A i).ramificationPairing_weightedLift_eq_weightedBranchIntegral (φ i) (P i) (R i)
      (hk i) (hA i) (ha i) (hφ i) (hP i) (hR i) (T i) (ht i)).2.2
  have h₆ (j) : (B j).ramificationPairing (η j) =
      (B j).weightedBranchIntegral (ψ j) (P' j) (R' j) (S j) := by
    rw [hf j]
    exact ((B j).ramificationPairing_weightedLift_eq_weightedBranchIntegral (ψ j) (P' j) (R' j)
      (hl j) (hB j) (hb j) (hψ j) (hP' j) (hR' j) (S j) (hs j)).2.2
  have h₇ (i) : (A i).weakLogPairing (θ i) = (A i).smoothRicciPairing (θ i) +
      (2 * Real.pi) • (A i).ramificationPairing (θ i) :=
    ((A i).inv_card_smul_integral_log_ramificationDensity_eq_pairings hh hp (θ i)).2.2.2
  have h₈ (j) : (B j).weakLogPairing (η j) = (B j).smoothRicciPairing (η j) +
      (2 * Real.pi) • (B j).ramificationPairing (η j) :=
    ((B j).inv_card_smul_integral_log_ramificationDensity_eq_pairings hh hp (η j)).2.2.2
  refine ⟨?_, ?_, h₃, ?_⟩
  · simpa only [h₅, h₆] using h₄
  · simp only [h₇, h₈, Finset.sum_add_distrib, ← Finset.smul_sum, h₃, h₄]
  · simp only [h₇, h₅, Finset.sum_add_distrib, Finset.smul_sum]

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
