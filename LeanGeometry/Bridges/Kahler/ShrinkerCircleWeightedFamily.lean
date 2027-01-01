module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleWeightedBranchIntegral
import LeanGeometry.Bridges.Kahler.ShrinkerCircleProductCoordinates
import LeanGeometry.Bridges.Kahler.ShrinkerCircleWeightedAmbientTest
import LeanGeometry.Bridges.Kahler.ShrinkerCircleNormalizedRicci

/-! # Common branch coordinates for weighted tests on a finite chart family -/

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA MulAction
open scoped Manifold ContDiff Distributions

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [T2Space X] {ι : Type*} [Fintype ι] {a : ι → hw.circleLevel u hgen t}
    (A : ∀ i, hw.CircleQuotientChart u hgen t (a i))
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 2) → ℂ) 𝓘(ℂ, Fin (m + 2) → ℂ) ω
      (fun y : X ↦ g • y))
    (hp : ∀ (g : Circle) (q : Chart (m + 2) X) z, z ∈ q.val.target →
      ∀ v p, pullbackPairing w (fun y : X ↦ g • y) q z v p = w.val q z ![v, p])

local notation "E" => (Fin (m + 1) → ℂ)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))
local notation "U₀" => (Set (Fin (m + 2 - 1) → ℂ))

include hh hp

/-- For a fixed target, the same ordinary branch coordinates give the weak
Ricci formula for every family of weighted local representatives. -/
public theorem exists_sum_weightedBranchIntegral :
    ∃ T : ∀ i, (A i).BranchCoordinateFamily,
    ∀ (φ : ι → Q → ℝ) (K : ι → Set Q) (P : ι → Q → Y)
      (R : ι → Y → Y [⋀^Fin (m + m)]→L[ℝ] ℂ),
      (∀ i, IsCompact (K i)) → (∀ i, K i ⊆ (A i).V) →
      (∀ i q, q ∉ K i → φ i q = 0) →
      (∀ i, ContDiffOn ℝ ∞ (φ i ∘ (A i).proj) ((A i).U : U₀)) →
      (∀ i, ContDiffOn ℝ ∞ (P i ∘ (A i).proj) ((A i).U : U₀)) →
      (∀ i q, q ∈ (A i).V → ContDiffAt ℝ ∞ (R i) (P i q)) →
      ∃ θ : ∀ i, 𝓓((A i).liftedOverlap (A i), E [⋀^Fin (m + m)]→L[ℝ] ℂ),
        (∀ i, ⇑(θ i) = (A i).weightedLift (φ i) ((A i).ambientPullback (P i) (R i))) ∧
        (∀ i, (A i).DifferentiableInBranchCoordinates (φ i) (P i) (T i)) ∧
        (∑ i, (A i).weakLogPairing (θ i)) =
          (∑ i, (A i).smoothRicciPairing (θ i)) +
            (2 * Real.pi) • ∑ i, (A i).weightedBranchIntegral (φ i) (P i) (R i) (T i) := by
  choose T ht using fun i ↦ (A i).exists_branchCoordinatePartitions_prod (Y := Y)
  refine ⟨T, ?_⟩
  intro φ K P R hk hV hz hφ hP hR
  choose θ he using fun i ↦ (A i).exists_testFunction_weighted_ambientPullback
    (φ i) (P i) (R i) (hk i) (hV i) (hz i) (hφ i) (hP i) (hR i)
  have hd (i) : (A i).DifferentiableInBranchCoordinates (φ i) (P i) (T i) :=
    ht i (φ i) (P i)
      (fun _ h ↦ ((hφ i).contDiffAt ((A i).isOpen_U.mem_nhds h.1)).differentiableAt (by simp))
      (fun _ h ↦ ((hP i).contDiffAt ((A i).isOpen_U.mem_nhds h.1)).differentiableAt (by simp))
  refine ⟨θ, he, hd, ?_⟩
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hb := ((A i).ramificationPairing_weightedLift_eq_weightedBranchIntegral
    (φ i) (P i) (R i) (hk i) (hV i) (hz i) (hφ i) (hP i) (hR i) (T i) (hd i)).2.2
  rw [← hb, ← he i]
  exact ((A i).inv_card_smul_integral_log_ramificationDensity_eq_pairings hh hp (θ i)).2.2.2

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
