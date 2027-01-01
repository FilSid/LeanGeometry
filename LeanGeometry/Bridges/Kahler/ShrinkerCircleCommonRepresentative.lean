module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleRepresentatives
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! # Independence of the partition for a common ambient pullback -/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA MulAction
open scoped Manifold ContDiff

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ}

local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))
local notation "U₀" => (Set (Fin (m + 2 - 1) → ℂ))

/-- For a single map on the orbit space and a single ambient form, the two
normalized pairings are independent of the charts and subordinate partitions. -/
theorem sum_ambientPullback_pairings_eq_of_common_map [T2Space X] {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    {a : ι → hw.circleLevel u hgen t} {b : κ → hw.circleLevel u hgen t}
    (A : ∀ i, hw.CircleQuotientChart u hgen t (a i))
    (B : ∀ j, hw.CircleQuotientChart u hgen t (b j))
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 2) → ℂ) 𝓘(ℂ, Fin (m + 2) → ℂ) ω
      (fun y : X ↦ g • y))
    (hp : ∀ (g : Circle) (q : Chart (m + 2) X) z, z ∈ q.val.target →
      ∀ v p, pullbackPairing w (fun y : X ↦ g • y) q z v p = w.val q z ![v, p])
    {φ : ι → Q → ℝ} {ψ : κ → Q → ℝ} {K : ι → Set Q} {L : κ → Set Q}
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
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
    (hR' : ∀ j q, q ∈ (B j).V → ContDiffAt ℝ ∞ R (P q)) :
    (∑ i, (A i).weightedPairings (φ i) ((A i).ambientPullback P R)) =
      ∑ j, (B j).weightedPairings (ψ j) ((B j).ambientPullback P R) := by
  refine sum_ambientPullback_pairings_eq A B hh hp (fun _ ↦ P) (fun _ ↦ R)
    (fun _ ↦ P) (fun _ ↦ R) hk hl hA hB ha hb h₁ h₂ hφ hψ hP hP' hR hR' ?_
  intro i j T z hz ht hd he _
  refine (A i).ambientPullback_transition (B j) P R ?_ (A := T) hz ht ?_ he
  · exact fun _ h ↦ ((hP' j).contDiffAt ((B j).isOpen_U.mem_nhds h)).differentiableAt (by simp)
  · exact (hd.contMDiffAt.contDiffAt.restrict_scalars ℝ).differentiableAt (by simp)

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
