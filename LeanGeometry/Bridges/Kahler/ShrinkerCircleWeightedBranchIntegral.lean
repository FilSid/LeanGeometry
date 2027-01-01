module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleRepresentatives
public import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchCoordinatePartition
import LeanGeometry.Bridges.Kahler.ShrinkerCircleWeightedProduct
import LeanGeometry.Bridges.Kahler.ShrinkerCircleWeightedBranchDensity
import LeanGeometry.Bridges.Kahler.ShrinkerCircleWeightedAmbientTest
import LeanGeometry.Bridges.Kahler.ShrinkerCircleNormalizedRicci
import LeanGeometry.Bridges.Kahler.ShrinkerCircleProductCoordinates
import LeanGeometry.Bridges.Kahler.ShrinkerCircleCommonRepresentative
import LeanGeometry.Bridges.Kahler.ShrinkerCircleLiftedTests
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Weighted branch integrals on finite families of quotient charts -/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open Set KAWA MulAction Filter MeasureTheory
open scoped Manifold ContDiff Topology Distributions

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x)

local notation "E" => (Fin (m + 1) → ℂ)
local notation "H" => (stabilizer Circle x.val)

local notation "V" => (Fin m → ℂ)

open Function

local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))
local notation "U₀" => (Set (Fin (m + 2 - 1) → ℂ))

/-- One ordinary coordinate partition for each reflecting hyperplane. -/
abbrev BranchCoordinateFamily :=
  letI := C.finite
  let I := ↥(ContRepresentation.toRepresentation ℂ H E C.ρ).reflectingHyperplanes
  let b := fun d : I ↦ (ramificationCoordinates C.ρ C.injective d).tangentEquiv
  ∀ d : I, C.BranchCoordinatePartition d.val (b d)

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (φ : orbitRel.Quotient Circle (hw.circleLevel u hgen t) → ℝ)
    (P : orbitRel.Quotient Circle (hw.circleLevel u hgen t) → Y)
    (R : Y → Y [⋀^Fin (m + m)]→L[ℝ] ℂ)

/-- The weighted density in the ordinary parameter of a single piece. -/
@[expose] noncomputable def weightedBranchDensity (ι : V → Q) (p : V) : ℂ :=
  φ (ι p) • branchCoordinateDensity ι P R p

/-- Each weight and representative can be differentiated in the chosen
branch parameters. No differentiability transverse to the branch is required here. -/
@[expose] def DifferentiableInBranchCoordinates (T : C.BranchCoordinateFamily) : Prop :=
  letI := C.finite
  ∀ d i, ∀ p ∈ (T d).W i, DifferentiableAt ℝ (φ ∘ (T d).inv i) p ∧
    DifferentiableAt ℝ (P ∘ (T d).inv i) p

/-- The ordinary sum with the generic orders and a cutoff on the quotient. -/
@[expose] noncomputable def weightedBranchIntegral (T : C.BranchCoordinateFamily) : ℂ :=
  letI := C.finite
  ∑ d, (1 - 1 / (Nat.card (linearFixingSubgroup C.ρ d.val) : ℝ)) •
    ∑' i, ∫ p in (T d).piece i, weightedBranchDensity φ P R ((T d).inv i) p

/-- A compactly supported weight on the quotient gives the sum of the
ordinary integrals of the weighted test along the branches. -/
theorem ramificationPairing_weightedLift_eq_weightedBranchIntegral
    {K : Set Q} (hk : IsCompact K) (hV : K ⊆ C.V) (hz : ∀ b ∉ K, φ b = 0)
    (hφ : ContDiffOn ℝ ∞ (φ ∘ C.proj) (C.U : U₀))
    (hP : ContDiffOn ℝ ∞ (P ∘ C.proj) (C.U : U₀))
    (hR : ∀ b ∈ C.V, ContDiffAt ℝ ∞ R (P b))
    (T : C.BranchCoordinateFamily) (ht : C.DifferentiableInBranchCoordinates φ P T) :
    letI := C.finite
    let g := fun d i ↦ weightedBranchDensity φ P R ((T d).inv i)
    (∀ d i, IntegrableOn (g d i) ((T d).piece i)) ∧
    (∀ d, Summable (fun i ↦ ‖∫ p in (T d).piece i, g d i p‖)) ∧
    C.ramificationPairing (C.weightedLift φ (C.ambientPullback P R)) =
      C.weightedBranchIntegral φ P R T := by
  let := C.finite
  intro g
  obtain ⟨θ, hθ⟩ := C.exists_testFunction_weighted_ambientPullback φ P R hk hV hz hφ hP hR
  let G := fun q ↦ (φ q, P q)
  let A := fun y : ℝ × Y ↦ y.1 •
    (R y.2).compContinuousLinearMap (ContinuousLinearMap.snd ℝ ℝ Y)
  have hc : ∀ z ∈ C.liftedOverlap C, DifferentiableAt ℝ (φ ∘ C.proj) z :=
    fun _ h ↦ (hφ.contDiffAt (C.isOpen_U.mem_nhds h.1)).differentiableAt (by simp)
  have hp : ∀ z ∈ C.liftedOverlap C, DifferentiableAt ℝ (P ∘ C.proj) z :=
    fun _ h ↦ (hP.contDiffAt (C.isOpen_U.mem_nhds h.1)).differentiableAt (by simp)
  have he : ∀ z ∈ C.liftedOverlap C, θ z =
      (A (G (C.proj z))).compContinuousLinearMap (fderiv ℝ (G ∘ C.proj) z) := by
    intro z h
    rw [hθ]
    exact C.weightedLift_ambientPullback_eq φ P R z h.1 (hc z h) (hp z h)
  obtain ⟨hi, hs, hv⟩ := C.ramificationPairing_eq_sum_branchCoordinatePartition G A θ
    (fun z h ↦ (hc z h).prodMk (hp z h)) he T
    (fun d i p h ↦ (ht d i p h).1.prodMk (ht d i p h).2)
  have heq (d) (i) :
      EqOn (branchCoordinateDensity ((T d).inv i) G A) (g d i) ((T d).piece i) := by
    intro p h
    have hd := ht d i p ((T d).subset i h)
    exact branchCoordinateDensity_prod ((T d).inv i) φ P R p hd.1 hd.2
  refine ⟨fun d i ↦ (integrableOn_congr_fun (heq d i) ((T d).measurable i)).mp (hi d i), ?_⟩
  have hw (d) (i) := setIntegral_congr_fun (μ := MeasureTheory.volume)
    ((T d).measurable i) (heq d i)
  simp_rw [hw] at hs hv
  rw [hθ] at hv
  exact ⟨hs, hv⟩

/-- Weak pairing of the local logarithmic density, with the order of
the whole chart group in the denominator. -/
@[expose] noncomputable def weakLogPairing
    (θ : 𝓓(C.liftedOverlap C, E [⋀^Fin (m + m)]→L[ℝ] ℂ)) : ℂ :=
  let v := complexFrame (m + 1) ∘ Fin.cast (Eq.symm (add_add_add_comm m 1 m 1))
  (Nat.card H : ℝ)⁻¹ • ∫ z, Real.log (C.ramificationDensity (C.proj z)) •
    testDDC (C.liftedOverlap C) (m + m) θ z v

/-- Produce ordinary coordinates and the weighted test from one chart.
The weight is differentiated as part of the entire product in the
logarithmic pairing. -/
theorem exists_weightedBranchIntegral [T2Space X]
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 2) → ℂ) 𝓘(ℂ, Fin (m + 2) → ℂ) ω
      (fun y : X ↦ g • y))
    (hp : ∀ (g : Circle) (q : Chart (m + 2) X) z, z ∈ q.val.target →
      ∀ v p, pullbackPairing w (fun y : X ↦ g • y) q z v p = w.val q z ![v, p])
    {K : Set Q} (hk : IsCompact K) (hV : K ⊆ C.V) (hz : ∀ b ∉ K, φ b = 0)
    (hφ : ContDiffOn ℝ ∞ (φ ∘ C.proj) (C.U : U₀))
    (hP : ContDiffOn ℝ ∞ (P ∘ C.proj) (C.U : U₀))
    (hR : ∀ b ∈ C.V, ContDiffAt ℝ ∞ R (P b)) :
    ∃ (θ : 𝓓(C.liftedOverlap C, E [⋀^Fin (m + m)]→L[ℝ] ℂ))
      (T : C.BranchCoordinateFamily),
      ⇑θ = C.weightedLift φ (C.ambientPullback P R) ∧
      C.DifferentiableInBranchCoordinates φ P T ∧
      C.weakLogPairing θ = C.smoothRicciPairing θ +
        (2 * Real.pi) • C.weightedBranchIntegral φ P R T := by
  obtain ⟨T, ht⟩ := C.exists_branchCoordinatePartitions_prod (Y := Y)
  obtain ⟨θ, he⟩ := C.exists_testFunction_weighted_ambientPullback φ P R hk hV hz hφ hP hR
  have hd := ht φ P
    (fun _ h ↦ (hφ.contDiffAt (C.isOpen_U.mem_nhds h.1)).differentiableAt (by simp))
    (fun _ h ↦ (hP.contDiffAt (C.isOpen_U.mem_nhds h.1)).differentiableAt (by simp))
  have hb := (C.ramificationPairing_weightedLift_eq_weightedBranchIntegral φ P R
    hk hV hz hφ hP hR T hd).2.2
  refine ⟨θ, T, he, hd, ?_⟩
  rw [← hb, ← he]
  exact (C.inv_card_smul_integral_log_ramificationDensity_eq_pairings hh hp θ).2.2.2

/-- Changing the finite family of quotient charts, the subordinate weights
and the ordinary branch coordinates preserves the ordinary divisor sum
and the normalized logarithmic pairing. -/
theorem sum_weightedBranchIntegral_and_weakLogPairing_eq [T2Space X] {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    {a : ι → hw.circleLevel u hgen t} {b : κ → hw.circleLevel u hgen t}
    (A : ∀ i, hw.CircleQuotientChart u hgen t (a i))
    (B : ∀ j, hw.CircleQuotientChart u hgen t (b j))
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 2) → ℂ) 𝓘(ℂ, Fin (m + 2) → ℂ) ω
      (fun y : X ↦ g • y))
    (hp : ∀ (g : Circle) (q : Chart (m + 2) X) z, z ∈ q.val.target →
      ∀ v p, pullbackPairing w (fun y : X ↦ g • y) q z v p = w.val q z ![v, p])
    {φ : ι → Q → ℝ} {ψ : κ → Q → ℝ} {K : ι → Set Q} {L : κ → Set Q}
    (P : Q → Y) (R : Y → Y [⋀^Fin (m + m)]→L[ℝ] ℂ)
    (hk : ∀ i, IsCompact (K i)) (hl : ∀ j, IsCompact (L j))
    (hA : ∀ i, K i ⊆ (A i).V) (hB : ∀ j, L j ⊆ (B j).V)
    (ha : ∀ i q, q ∉ K i → φ i q = 0) (hb : ∀ j q, q ∉ L j → ψ j q = 0)
    (h₁ : ∀ q, ∑ i, φ i q = 1) (h₂ : ∀ q, ∑ j, ψ j q = 1)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i ∘ (A i).proj) ((A i).U : U₀))
    (hψ : ∀ j, ContDiffOn ℝ ∞ (ψ j ∘ (B j).proj) ((B j).U : U₀))
    (hP : ∀ i, ContDiffOn ℝ ∞ (P ∘ (A i).proj) ((A i).U : U₀))
    (hP' : ∀ j, ContDiffOn ℝ ∞ (P ∘ (B j).proj) ((B j).U : U₀))
    (hR : ∀ i q, q ∈ (A i).V → ContDiffAt ℝ ∞ R (P q))
    (hR' : ∀ j q, q ∈ (B j).V → ContDiffAt ℝ ∞ R (P q))
    (T : ∀ i, (A i).BranchCoordinateFamily)
    (S : ∀ j, (B j).BranchCoordinateFamily)
    (ht : ∀ i, (A i).DifferentiableInBranchCoordinates (φ i) P (T i))
    (hs : ∀ j, (B j).DifferentiableInBranchCoordinates (ψ j) P (S j))
    (θ : ∀ i, 𝓓((A i).liftedOverlap (A i), E [⋀^Fin (m + m)]→L[ℝ] ℂ))
    (η : ∀ j, 𝓓((B j).liftedOverlap (B j), E [⋀^Fin (m + m)]→L[ℝ] ℂ))
    (he : ∀ i, ⇑(θ i) = (A i).weightedLift (φ i) ((A i).ambientPullback P R))
    (hf : ∀ j, ⇑(η j) = (B j).weightedLift (ψ j) ((B j).ambientPullback P R)) :
    (∑ i, (A i).weightedBranchIntegral (φ i) P R (T i)) =
        (∑ j, (B j).weightedBranchIntegral (ψ j) P R (S j)) ∧
    (∑ i, (A i).weakLogPairing (θ i)) = (∑ j, (B j).weakLogPairing (η j)) ∧
    (∑ i, (A i).weakLogPairing (θ i)) =
        (∑ i, (A i).smoothRicciPairing (θ i)) +
          (2 * Real.pi) • ∑ i, (A i).weightedBranchIntegral (φ i) P R (T i) := by
  have h := sum_ambientPullback_pairings_eq_of_common_map A B hh hp P R
    hk hl hA hB ha hb h₁ h₂ hφ hψ hP hP' hR hR'
  have h₃ : (∑ i, (A i).smoothRicciPairing (θ i)) =
      (∑ j, (B j).smoothRicciPairing (η j)) := by
    simpa only [he, hf, Prod.fst_sum, weightedPairings] using congrArg Prod.fst h
  have h₄ : (∑ i, (A i).ramificationPairing (θ i)) =
      (∑ j, (B j).ramificationPairing (η j)) := by
    simpa only [he, hf, Prod.snd_sum, weightedPairings] using congrArg Prod.snd h
  have h₅ (i) : (A i).ramificationPairing (θ i) =
      (A i).weightedBranchIntegral (φ i) P R (T i) := by
    rw [he i]
    exact ((A i).ramificationPairing_weightedLift_eq_weightedBranchIntegral (φ i) P R
      (hk i) (hA i) (ha i) (hφ i) (hP i) (hR i) (T i) (ht i)).2.2
  have h₆ (j) : (B j).ramificationPairing (η j) =
      (B j).weightedBranchIntegral (ψ j) P R (S j) := by
    rw [hf j]
    exact ((B j).ramificationPairing_weightedLift_eq_weightedBranchIntegral (ψ j) P R
      (hl j) (hB j) (hb j) (hψ j) (hP' j) (hR' j) (S j) (hs j)).2.2
  have h₇ (i) : (A i).weakLogPairing (θ i) = (A i).smoothRicciPairing (θ i) +
      (2 * Real.pi) • (A i).ramificationPairing (θ i) :=
    ((A i).inv_card_smul_integral_log_ramificationDensity_eq_pairings hh hp (θ i)).2.2.2
  have h₈ (j) : (B j).weakLogPairing (η j) = (B j).smoothRicciPairing (η j) +
      (2 * Real.pi) • (B j).ramificationPairing (η j) :=
    ((B j).inv_card_smul_integral_log_ramificationDensity_eq_pairings hh hp (η j)).2.2.2
  refine ⟨?_, ?_, ?_⟩
  · simpa only [h₅, h₆] using h₄
  · simp only [h₇, h₈, Finset.sum_add_distrib, ← Finset.smul_sum, h₃, h₄]
  · simp only [h₇, h₅, Finset.sum_add_distrib, Finset.smul_sum]

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
