module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleReducedRicciTransition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Analysis.Normed.Module.Alternating.Bilinear
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA Filter
open scoped Manifold ContDiff Topology ComplexOrder

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 1) → ℂ) ω X] {w : ↥(closedForms (m + 1) X)}
    [MulAction Circle X] [ContinuousSMul Circle X] {hw : IsPositiveForm w}
    {u : C^∞⟮𝓘(ℝ, Fin (m + 1) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 1) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x) (D : hw.CircleQuotientChart u hgen t x')

local notation "E" => (Fin m → ℂ)
local notation "K" => 𝓘(ℂ, E)

variable [T2Space X]
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 1) → ℂ) 𝓘(ℂ, Fin (m + 1) → ℂ) ω
      (fun y : X ↦ g • y))
    (hp : ∀ (g : Circle) (q : Chart (m + 1) X) b, b ∈ q.val.target →
      ∀ v p, pullbackPairing w (fun y : X ↦ g • y) q b v p = w.val q b ![v, p])

include hh hp

example {z y : E} (hz : z ∈ C.U) (hy : y ∈ D.U) (he : C.proj z = D.proj y) :
    ∃ A : E → E, A z = y ∧ ∀ᶠ p in 𝓝 z,
      IsLocalDiffeomorphAt K K ω A p ∧ C.proj p = D.proj (A p) ∧
      ∀ v : Fin 2 → E, C.reducedRicci p v =
        D.reducedRicci (A p) (fderiv ℝ A p ∘ v) := by
  obtain ⟨A, ha, hA, h⟩ := C.exists_reducedRicci_transition D hh hp hz hy he
  refine ⟨A, ha, ?_⟩
  filter_upwards [hA.eventually, h] with p hi hp'
  exact ⟨hi, hp'.2.2.1, fun v ↦ DFunLike.congr_fun hp'.2.2.2 v⟩

assert_no_sorry exists_reducedRicci_transition

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA Filter MulAction
open scoped Manifold ContDiff Topology

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 1) → ℂ) ω X] {w : ↥(closedForms (m + 1) X)}
    [MulAction Circle X] [ContinuousSMul Circle X] {hw : IsPositiveForm w}
    {u : C^∞⟮𝓘(ℝ, Fin (m + 1) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 1) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)
    [T2Space X]
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 1) → ℂ) 𝓘(ℂ, Fin (m + 1) → ℂ) ω
      fun b : X ↦ g • b)
    (hp : ∀ (g : Circle) (q : Chart (m + 1) X) b, b ∈ q.val.target →
      ∀ v p, pullbackPairing w (fun y : X ↦ g • y) q b v p = w.val q b ![v, p])

local notation "V" => (Fin m → ℂ)
local notation "H" => (stabilizer Circle x.val)

include hh hp

example {z : V} (hz : z ∈ C.U) (h : H) :
    C.reducedRicci z =
      (C.reducedRicci (C.ρ h z)).compContinuousLinearMap ((C.ρ h).restrictScalars ℝ) :=
  C.reducedRicci_invariant hh hp hz h

example {z : V} (hz : z ∈ C.U) (h : H) (v r : V) :
    C.reducedRicci z ![v,r] = C.reducedRicci (C.ρ h z) ![C.ρ h v,C.ρ h r] := by
  rw [C.reducedRicci_invariant hh hp hz h,
    ContinuousAlternatingMap.compContinuousLinearMap_apply_vecCons_two]
  rfl

assert_no_sorry reducedRicci_invariant

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
