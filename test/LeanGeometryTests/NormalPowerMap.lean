module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchModel
import LeanGeometry.Geometry.Complex.NormalPowerMap
import Mathlib.Util.AssertNoSorry

open LeanGeometry LeanGeometry.Kahler Set MulAction KAWA
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    (hw : IsPositiveForm w) (u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯)
    (hgen : ∀ (b : X) (q : Chart n X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0)
    (t : ℝ) (x : hw.circleLevel u hgen t)

local notation "E" => (Fin (n - 1) → ℂ)
local notation "H" => (stabilizer Circle x.val)

variable (C : hw.CircleQuotientChart u hgen t x) (D : Submodule ℂ (Fin (n - 1) → ℂ))
local notation "K" => (linearFixingSubgroup C.ρ D)
local notation "r" => (Nat.card K)

example (k : ℕ) (p : ℂ × D) :
    ContDiff ℂ ω (normalPowerMap (F := D) k) ∧
    HasFDerivAt (normalPowerMap k)
      (((k * p.1 ^ (k - 1) : ℂ) • ContinuousLinearMap.id ℂ ℂ).prodMap
        (ContinuousLinearMap.id ℂ D)) p :=
  ⟨contDiff_normalPowerMap k, hasFDerivAt_normalPowerMap k p⟩

-- Normalize the source by the same linear coordinates as the actual power chart.
example (P : C.BranchPowerChart D) (p v : ℂ × D)
    (hp : P.B.e.symm p ∈ P.U) (hne : p.1 ≠ 0)
    {a : ℂ} {γ : ℂ → ℂ} (w : ℂ → D)
    (hγ : AnalyticAt ℂ γ a) (ha : γ a = 0) (hd : deriv γ a ≠ 0) :
    (P.e ⟨C.proj (P.B.e.symm p), mem_image_of_mem _ hp⟩ : ℂ × D) = normalPowerMap r p ∧
    fderiv ℂ (P.B.powerMap ∘ P.B.e.symm) p v = (r * p.1 ^ (r - 1) * v.1, v.2) ∧
    LinearMap.det (fderiv ℂ (P.B.powerMap ∘ P.B.e.symm) p).toLinearMap = r * p.1 ^ (r - 1) ∧
    analyticOrderAt (fun t ↦ LinearMap.det
      (fderiv ℂ (P.B.powerMap ∘ P.B.e.symm) (γ t, w t)).toLinearMap) a = ↑(r - 1) ∧
    IsLocalDiffeomorphAt 𝓘(ℂ, ℂ × D) 𝓘(ℂ, ℂ × D) ω (P.B.powerMap ∘ P.B.e.symm) p := by
  let := C.finite
  have he : P.B.powerMap ∘ P.B.e.symm = normalPowerMap r := by
    ext z <;> simp [ReflectionCoordinates.powerMap, normalPowerMap]
  rw [he]
  refine ⟨?_, fderiv_normalPowerMap_apply r p v, det_fderiv_normalPowerMap r p,
    analyticOrderAt_det_fderiv_normalPowerMap Nat.card_pos.ne' w hγ ha hd,
    isLocalDiffeomorphAt_normalPowerMap Nat.card_pos.ne' hne⟩
  rw [P.e_proj ⟨_, hp⟩]
  exact congrFun he p

assert_no_sorry LeanGeometry.normalPowerMap
assert_no_sorry LeanGeometry.contDiff_normalPowerMap
assert_no_sorry LeanGeometry.hasFDerivAt_normalPowerMap
assert_no_sorry LeanGeometry.fderiv_normalPowerMap_apply
assert_no_sorry LeanGeometry.det_fderiv_normalPowerMap
assert_no_sorry LeanGeometry.analyticOrderAt_det_fderiv_normalPowerMap
assert_no_sorry LeanGeometry.isLocalDiffeomorphAt_normalPowerMap
