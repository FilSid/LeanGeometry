module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleWeightedBranchIntegral
public import LeanGeometry.Bridges.Kahler.ShrinkerCircleOrdinaryOrbitSet
import LeanGeometry.Bridges.Kahler.ShrinkerCircleCompactCutoff
import LeanGeometry.Bridges.Kahler.ShrinkerCircleCompactExhaustion
import LeanGeometry.Bridges.Kahler.ShrinkerCircleCutoffTest
import LeanGeometry.Bridges.Kahler.ShrinkerCircleSmoothRicciLimit
import LeanGeometry.Bridges.Kahler.ShrinkerCircleRamificationLimit
import LeanGeometry.Bridges.Kahler.ShrinkerCircleTangentPowerCover
import LeanGeometry.Bridges.Kahler.ShrinkerCircleNormalizedRicci

/-! # Weak pairings as limits from free orbits and ordinary branch charts -/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA Set MulAction Filter MeasureTheory
open scoped Manifold ContDiff Topology Distributions

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] [T2Space X] {w : ↥(closedForms (m + 2) X)}

local notation "E" => (Fin (m + 1) → ℂ)
local notation "U₀" => (Set (Fin (m + 2 - 1) → ℂ))
local notation "M" => 𝓘(ℂ, Fin (m + 2) → ℂ)
local notation "J" => 𝓘(ℝ, Fin (m + 2) → ℂ)
local notation "FunR" => C^∞⟮J, X; ℝ⟯

variable [MulAction Circle X] [ContinuousSMul Circle X] {hw : IsPositiveForm w}
    {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ}

local notation "L₀" => (hw.circleLevel u hgen t)
local notation "Q" => (orbitRel.Quotient Circle L₀)
local notation "W" => (hw.ordinaryOrbitSet u hgen t)

variable (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 2) → ℂ) 𝓘(ℂ, Fin (m + 2) → ℂ) ω (fun y : X ↦ g • y))
    (hp : ∀ (g : Circle) (q : Chart (m + 2) X) z, z ∈ q.val.target →
      ∀ v p, pullbackPairing w (fun y : X ↦ g • y) q z v p = w.val q z ![v, p])

include hh hp

/-- One sequence of cutoffs suffices for every chart and test. It is
eventually one at each free orbit and on every ordinary power chart.
The logarithmic pairing converges without estimates on the derivatives
of the cutoffs. -/
theorem exists_cutoff_tendsto_weakLogPairing {ι : Type*} [Countable ι]
    {a : ι → L₀} (A : ∀ i, hw.CircleQuotientChart u hgen t (a i))
    (hv : ∀ q : Q, ∃ i, q ∈ (A i).V) :
    ∃ (φ : ℕ → Q → ℝ) (K : ℕ → Set Q),
      (∀ n, IsCompact (K n)) ∧ (∀ n, K n ⊆ W) ∧
      (∀ n q, q ∉ K n → φ n q = 0) ∧ (∀ n q, φ n q ∈ Icc 0 1) ∧
      (∀ q ∈ W, ∀ᶠ n in atTop, φ n q = 1) ∧
      ∀ (x : L₀) (C : hw.CircleQuotientChart u hgen t x),
        (∀ n, ContDiffOn ℝ ∞ (φ n ∘ C.proj) (C.U : U₀)) ∧
        ∀ θ : 𝓓(C.liftedOverlap C, E [⋀^Fin (m + m)]→L[ℝ] ℂ),
        ∃ η : ℕ → 𝓓(C.liftedOverlap C, E [⋀^Fin (m + m)]→L[ℝ] ℂ),
          (∀ n z, η n z = φ n (C.proj z) • θ z) ∧
          (∀ n, tsupport (η n) ⊆ tsupport θ ∩ C.proj ⁻¹' K n) ∧
          Tendsto (fun n ↦ C.smoothRicciPairing (η n)) atTop (𝓝 (C.smoothRicciPairing θ)) ∧
          Tendsto (fun n ↦ C.ramificationPairing (η n)) atTop (𝓝 (C.ramificationPairing θ)) ∧
          Tendsto (fun n ↦ C.weakLogPairing (η n)) atTop (𝓝 (C.weakLogPairing θ)) := by
  have ho := hw.isOpen_ordinaryOrbitSet u hgen t
  obtain ⟨S, hc, hS, -, hs⟩ := exists_compact_exhaustion_of_isOpen A hv ho
  choose φ K hK hW hz hb hone hd using fun n ↦
    exists_contDiff_cutoff_proj_of_isCompact A hh hv ho (hc n) (hS n)
  have he (q : Q) (hq : q ∈ W) : ∀ᶠ n in atTop, φ n q = 1 :=
    (hs q hq).mono fun n hn ↦ hone n q hn
  have ht (q : Q) (hq : q ∈ W) : Tendsto (fun n ↦ φ n q) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' ((he q hq).mono fun _ h ↦ h.symm)
  refine ⟨φ, K, hK, hW, hz, hb, he, fun x C ↦ ⟨fun n ↦ hd n x C, fun θ ↦ ?_⟩⟩
  choose η hη hu using fun n ↦
    C.exists_testFunction_smul_comp_proj θ (φ n) (hK n) (hz n) (hd n x C)
  have ha := C.tendsto_smoothRicciPairing_of_smul θ η φ hb hη
    (fun _ h₁ h₂ ↦ ht _ (C.proj_mem_ordinaryOrbitSet_of_free h₁ h₂))
  have hr := C.tendsto_ramificationPairing_of_smul θ η φ hb hη (by
    let := C.finite
    intro B d
    filter_upwards [C.ae_mem_branchPowerChart_source d.val (B d).tangentEquiv d.property]
      with p hp hU
    obtain ⟨-, P, hP⟩ := hp hU
    exact ht _ (C.chart_source_subset_ordinaryOrbitSet d.val d.property P hP))
  refine ⟨η, hη, hu, ha, hr, ?_⟩
  have h (ω' : 𝓓(C.liftedOverlap C, E [⋀^Fin (m + m)]→L[ℝ] ℂ)) :
      C.weakLogPairing ω' =
        C.smoothRicciPairing ω' + (2 * Real.pi) • C.ramificationPairing ω' :=
    (C.inv_card_smul_integral_log_ramificationDensity_eq_pairings hh hp ω').2.2.2
  simp only [h]
  exact ha.add (hr.const_smul (2 * Real.pi))

/-- Simultaneous approximation on a finite cover. The approximating
tests have support over one compact subset of the ordinary locus at
each step. In particular the weak sum is determined by these tests. -/
theorem exists_tendsto_sum_weakLogPairing {ι : Type*} [Fintype ι]
    {a : ι → L₀} (A : ∀ i, hw.CircleQuotientChart u hgen t (a i))
    (hv : ∀ q : Q, ∃ i, q ∈ (A i).V)
    (θ : ∀ i, 𝓓((A i).liftedOverlap (A i), E [⋀^Fin (m + m)]→L[ℝ] ℂ)) :
    ∃ (φ : ℕ → Q → ℝ) (K : ℕ → Set Q)
      (η : ∀ i, ℕ → 𝓓((A i).liftedOverlap (A i), E [⋀^Fin (m + m)]→L[ℝ] ℂ)),
      (∀ n, IsCompact (K n)) ∧ (∀ n, K n ⊆ W) ∧
      (∀ n q, φ n q ∈ Icc 0 1) ∧ (∀ q ∈ W, ∀ᶠ n in atTop, φ n q = 1) ∧
      (∀ i n z, η i n z = φ n ((A i).proj z) • θ i z) ∧
      (∀ i n, tsupport (η i n) ⊆ tsupport (θ i) ∩ (A i).proj ⁻¹' K n) ∧
      Tendsto (fun n ↦ ∑ i, (A i).smoothRicciPairing (η i n)) atTop
        (𝓝 (∑ i, (A i).smoothRicciPairing (θ i))) ∧
      Tendsto (fun n ↦ ∑ i, (A i).ramificationPairing (η i n)) atTop
        (𝓝 (∑ i, (A i).ramificationPairing (θ i))) ∧
      Tendsto (fun n ↦ ∑ i, (A i).weakLogPairing (η i n)) atTop
        (𝓝 (∑ i, (A i).weakLogPairing (θ i))) := by
  obtain ⟨φ, K, hc, hW, -, hb, ho, ht⟩ := exists_cutoff_tendsto_weakLogPairing hh hp A hv
  choose η he hs h₁ h₂ h₃ using fun i ↦ (ht _ (A i)).2 (θ i)
  exact ⟨φ, K, η, hc, hW, hb, ho, he, hs,
    tendsto_finsetSum (f := fun i n ↦ (A i).smoothRicciPairing (η i n)) Finset.univ
      (fun i _ ↦ h₁ i),
    tendsto_finsetSum (f := fun i n ↦ (A i).ramificationPairing (η i n)) Finset.univ
      (fun i _ ↦ h₂ i),
    tendsto_finsetSum (f := fun i n ↦ (A i).weakLogPairing (η i n)) Finset.univ
      (fun i _ ↦ h₃ i)⟩

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
