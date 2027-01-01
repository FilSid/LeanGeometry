module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleRicciCorrection
public import LeanGeometry.Bridges.Kahler.ShrinkerCircleWeightedBranchIntegral
public import LeanGeometry.Bridges.Kahler.ShrinkerCircleReductionPairing
public import LeanGeometry.Bridges.Kahler.ShrinkerCircleOrbitLinePowerCurvature
import LeanGeometry.Bridges.Kahler.ShrinkerCircleRegularPartition
import LeanGeometry.Bridges.Kahler.ShrinkerCircleWeightedFamily
import LeanGeometry.Bridges.Kahler.ShrinkerSolitonCircle

/-! # The weighted weak Ricci formula on compact regular levels -/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Set MulAction Filter
open scoped Manifold ContDiff Topology Distributions

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] [T3Space X] {w : ↥(closedForms (m + 2) X)}

local notation "E" => (Fin (m + 1) → ℂ)
local notation "U₀" => (Set (Fin (m + 2 - 1) → ℂ))
local notation "M" => 𝓘(ℂ, Fin (m + 2) → ℂ)
local notation "J" => 𝓘(ℝ, Fin (m + 2) → ℂ)
local notation "FunR" => C^∞⟮J, X; ℝ⟯

section

variable [MulAction Circle X] [ContinuousSMul Circle X]
    (hw : IsPositiveForm w) (u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯)
    (hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0)
    (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- On a fixed level the correction descends to the orbit space. One
exponent works on the entire level. Choose the charts, weights and
ordinary branch coordinates before the local ambient representatives.
The identity is a sum of local pairings. To represent one global test
the local forms must also agree on overlaps. -/
@[expose] def HasFiniteRicciFormula (f : FunR) (c t : ℝ) : Prop :=
  let L := hw.circleLevel u hgen t
  let Q := orbitRel.Quotient Circle L
  ∃ ψ : C(Q, ℝ),
    (∀ x : L, ψ (Quotient.mk (orbitRel Circle L) x) =
      Real.log (hw.gradientSq u x.val) - f x.val) ∧
    ∃ N : ℕ, 0 < N ∧ (∀ (x : L) (g : Circle), g • x = x → g ^ N = 1) ∧
    ∃ (s : Finset Q) (a : ↥s → L) (A : ∀ i, hw.CircleQuotientChart u hgen t (a i))
      (φ : ↥s → Q → ℝ) (K : ↥s → Set Q) (T : ∀ i, (A i).BranchCoordinateFamily),
      (∀ i, IsCompact (K i)) ∧ (∀ i, K i ⊆ (A i).V) ∧
      (∀ i q, q ∉ K i → φ i q = 0) ∧ (∀ i q, 0 ≤ φ i q) ∧
      (∀ q, ∑ i, φ i q = 1) ∧
      (∀ i, ContDiffOn ℝ ∞ (φ i ∘ (A i).proj) ((A i).U : U₀)) ∧
      (∀ i, ∀ z ∈ (A i).U,
        HasDerivAt (fun r ↦ (A i).reducedForm r z)
          ((2 : ℝ) • localDDC (fun b : E ↦ (A i).y (t, b)) z) t ∧
        -localDDC (n := m + 1) (Real.log ∘ (A i).orbitLinePowerMetric N ∘ (A i).proj) z =
          (N : ℝ) • deriv (fun r ↦ (A i).reducedForm r z) t) ∧
      ∀ (P : ↥s → Q → Y) (R : ↥s → Y → Y [⋀^Fin (m + m)]→L[ℝ] ℂ),
        (∀ i, ContDiffOn ℝ ∞ (P i ∘ (A i).proj) ((A i).U : U₀)) →
        (∀ i q, q ∈ (A i).V → ContDiffAt ℝ ∞ (R i) (P i q)) →
        ∃ θ : ∀ i, 𝓓((A i).liftedOverlap (A i), E [⋀^Fin (m + m)]→L[ℝ] ℂ),
          (∀ i, ⇑(θ i) = (A i).weightedLift (φ i) ((A i).ambientPullback (P i) (R i))) ∧
          (∀ i, (A i).DifferentiableInBranchCoordinates (φ i) (P i) (T i)) ∧
          (∑ i, (A i).weakLogPairing (θ i)) =
            (∑ i, (A i).reductionPairing c ψ (θ i)) +
              (2 * Real.pi) • ∑ i, (A i).weightedBranchIntegral (φ i) (P i) (R i) (T i)

/-- On every compact regular level of a normalized Hamiltonian circle
the weak formula holds with the derivative of the actual reduced forms. -/
theorem hasFiniteRicciFormula [FaithfulSMul Circle X] [PreconnectedSpace X]
    {f : FunR} {c : ℝ} (hs : IsKahlerRicciShrinker w f c)
    (hh : ∀ g : Circle, ContMDiff M M ω (fun y : X ↦ g • y))
    (hf : ∀ (g : Circle) (b : X), f (g • b) = f b)
    (hp : ∀ (g : Circle) (q : Chart (m + 2) X) z, z ∈ q.val.target →
      ∀ v p, pullbackPairing w (fun y : X ↦ g • y) q z v p = w.val q z ![v, p])
    (hm : ∀ b, hw.momentOperator f c u b = 0)
    (t : ℝ) (hr : TauCeti.IsRegularValue J 𝓘(ℝ) u t) (hc : IsCompact {b | u b = t}) :
    hw.HasFiniteRicciFormula u hgen Y f c t := by
  let ψ := hw.circleRicciCorrection u hgen f hh hf hp t hr
  obtain ⟨N, hn, hN⟩ := hw.exists_pow_eq_one_circleLevel u hgen t hr hc
  obtain ⟨s, a, A, φ, K, hk, hV, hz, hnφ, hone, hsφ, hA⟩ :=
    hw.exists_finite_partition_reducedRicci u hgen hs hh hf hm t hr hc
  have hφ := fun i ↦ hsφ _ (A i) i
  obtain ⟨T, ht⟩ := CircleQuotientChart.exists_sum_weightedBranchIntegral (Y := Y) A hh hp
  refine ⟨ψ, hw.circleRicciCorrection_mk u hgen f hh hf hp t hr,
    N, hn, hN, s, a, A, φ, K, T, hk, hV, hz, hnφ, hone, hφ, ?_, ?_⟩
  · intro i z h
    have hd := (hA i z h).1
    exact ⟨hd, (A i).neg_localDDC_log_orbitLinePowerMetric_proj_eq_smul_deriv N h hd⟩
  intro P R hP hR
  obtain ⟨θ, he, hd, hsum⟩ := ht φ K P R hk hV hz hφ hP hR
  refine ⟨θ, he, hd, hsum.trans ?_⟩
  refine congrArg (· + _) (Finset.sum_congr rfl fun i _ ↦ ?_)
  have hψ : ψ ∘ (A i).proj = (A i).ricciCorrection f :=
    funext ((A i).circleRicciCorrection_proj f hh hf hp hr)
  exact ((A i).integrable_and_reductionPairing_eq_smoothRicciPairing c ψ (θ i)
    (fun z h ↦ by rw [hψ]; exact (hA i z h).2)).2.symm

end

variable {f : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯} {c : ℝ} (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A single effective Hamiltonian circle gives the weighted weak
identity at every regular value. No sign condition is imposed on the
value. The positive interval supplies nonempty regular levels. -/
theorem exists_regular_circle_finiteRicciFormula [ConnectedSpace X] [NoncompactSpace X]
    (hs : IsKahlerRicciShrinker w f c) :
    ∃ (_ : MulAction Circle X) (_ : ContinuousSMul Circle X) (u : FunR)
        (hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
          HasDerivAt (fun s ↦ q.val (Circle.exp s • b))
            (Complex.I • hs.positive.chartGradient u q (q.val b)) 0),
      FaithfulSMul Circle X ∧
      (∀ g : Circle, ContMDiff M M ω (fun y : X ↦ g • y)) ∧
      (∀ (g : Circle) (b : X), f (g • b) = f b) ∧
      (∀ (g : Circle) (q : Chart (m + 2) X) z, z ∈ q.val.target →
        ∀ v p, pullbackPairing w (fun y : X ↦ g • y) q z v p = w.val q z ![v, p]) ∧
      (∀ b, hs.positive.momentOperator f c u b = 0) ∧
      IsProperMap u ∧ (∀ t, IsCompact {b | u b ≤ t}) ∧
      (∀ t, IsPreconnected {b | u b = t}) ∧
      (∀ t, TauCeti.IsRegularValue J 𝓘(ℝ) u t →
        hs.positive.HasFiniteRicciFormula u hgen Y f c t) ∧
      ∃ δ > 0, ∀ t ∈ Ioo 0 δ, t ∈ range u ∧ TauCeti.IsRegularValue J 𝓘(ℝ) u t ∧
        (SimplyConnectedSpace (orbitRel.Quotient Circle (hs.positive.circleLevel u hgen t)) →
          SimplyConnectedSpace X) := by
  obtain ⟨act, hact, u, hgen, heff, hh, hf, hp, hm, -, hc, hu, hpre, hv, δ, hδ, hr⟩ :=
    hs.exists_regular_hamiltonian_circle
  refine ⟨act, hact, u, hgen, heff, hh, hf, hp, hm, hu, hc, hpre, ?_, δ, hδ, ?_⟩
  · intro t ht
    have hK : IsCompact {b : X | u b = t} := hu.isCompact_preimage (isCompact_singleton (x := t))
    exact hs.positive.hasFiniteRicciFormula u hgen Y hs hh hf hp hm t ht hK
  · exact fun t ht ↦ ⟨hv t ht.1, (hr t ht).1, (hr t ht).2.2.2.2⟩

end LeanGeometry.Kahler.IsPositiveForm
