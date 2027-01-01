module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleFreeDense
public import LeanGeometry.Bridges.Kahler.ShrinkerCircleAmbientForm
public import LeanGeometry.Bridges.Kahler.ShrinkerCirclePartition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import LeanGeometry.Analysis.SmoothFormPullback

/-! # Comparison of ambient representatives on the free locus -/

public section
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

/-- It suffices to check compatibility of smooth fields over free orbits.
The extension is by continuity of the fields, before integration. -/
theorem pullback_eq_of_free {k : ℕ} {T S : E → E [⋀^Fin k]→L[ℝ] ℂ}
    (hT : ContinuousOn T (C.U : U₀))
    (hS : ContDiffOn ℝ ∞ S (D.U : U₀))
    (he : ∀ (P : E → E) (z : E), z ∈ C.liftedOverlap D → P z ∈ D.liftedOverlap C →
      IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω P z →
      (∀ᶠ y in 𝓝 z, C.proj y = D.proj (P y)) → orbitStabilizer (C.proj z) = ⊥ →
      T z = (S (P z)).compContinuousLinearMap (fderiv ℝ P z))
    {P : E → E} {z : E} (hz : z ∈ C.liftedOverlap D) (ha : P z ∈ D.liftedOverlap C)
    (hd : IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω P z)
    (hq : ∀ᶠ y in 𝓝 z, C.proj y = D.proj (P y)) :
    T z = (S (P z)).compContinuousLinearMap (fderiv ℝ P z) := by
  have hh := (C.liftedOverlap D).isOpen.eventually_mem hz
  have hp := hd.contMDiffAt.continuousAt.eventually ((D.liftedOverlap C).isOpen.eventually_mem ha)
  obtain ⟨U, hu, ho, hx⟩ := mem_nhds_iff.mp
    (hh.and (hp.and (hd.eventually.and (eventually_eventually_nhds.mpr hq))))
  have hU : U ⊆ (C.U : U₀) := fun _ h ↦ (hu h).1.1
  have hP : ContDiffOn ℝ ∞ P U := fun _ h ↦
    ((hu h).2.2.1.contMDiffAt.contDiffAt.restrict_scalars ℝ).contDiffWithinAt.of_le (by simp)
  have hR : ∀ v ∈ P '' U, ContDiffAt ℝ ∞ S v := by
    rintro _ ⟨p, h, rfl⟩
    exact hS.contDiffAt (D.isOpen_U.mem_nhds (hu h).2.1.1)
  refine C.eqOn_of_eq_on_free ho hU (hT.mono hU)
    (contDiffOn_formPullback ho hP hR).continuousOn ?_ hx
  exact fun y hy ↦ he P y (hu hy).1 (hu hy).2.1 (hu hy).2.2.1 (hu hy).2.2.2

/-- The normalized smooth and branch sums agree for local ambient forms
in different spaces. Compare their pullbacks only above the free locus. -/
theorem sum_ambientPullback_pairings_eq [T2Space X] {ι κ : Type*} [Fintype ι] [Fintype κ]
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
    (he : ∀ i j (L : E → E) (z : E), z ∈ (A i).liftedOverlap (B j) →
      L z ∈ (B j).liftedOverlap (A i) → IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω L z →
      (∀ᶠ y in 𝓝 z, (A i).proj y = (B j).proj (L y)) →
      orbitStabilizer ((A i).proj z) = ⊥ →
      (A i).ambientPullback (P i) (R i) z =
        ((B j).ambientPullback (P' j) (R' j) (L z)).compContinuousLinearMap (fderiv ℝ L z)) :
    (∑ i, (A i).weightedPairings (φ i) ((A i).ambientPullback (P i) (R i))) =
      ∑ j, (B j).weightedPairings (ψ j) ((B j).ambientPullback (P' j) (R' j)) := by
  have hT (i : ι) := (A i).contDiffOn_ambientPullback (P i) (R i) (hP i) (hR i)
  have hS (j : κ) := (B j).contDiffOn_ambientPullback (P' j) (R' j) (hP' j) (hR' j)
  refine sum_weightedPairings_eq A B hh hp hk hl hA hB ha hb h₁ h₂ hφ hψ hT hS ?_ ?_ ?_
  · exact fun i ↦ (A i).ambientPullback_action (P i) (R i) fun _ h ↦
      ((hP i).contDiffAt ((A i).isOpen_U.mem_nhds h)).differentiableAt (by simp)
  · exact fun j ↦ (B j).ambientPullback_action (P' j) (R' j) fun _ h ↦
      ((hP' j).contDiffAt ((B j).isOpen_U.mem_nhds h)).differentiableAt (by simp)
  · exact fun i j _ _ ↦ (A i).pullback_eq_of_free (B j) (hT i).continuousOn (hS j) (he i j)

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
