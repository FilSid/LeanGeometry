module

import LeanGeometry.Bridges.Kahler.ShrinkerTorusSmooth
import LeanGeometry.Bridges.Kahler.ShrinkerCompactAbelianTorus
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry LeanGeometry.Kahler Multiplicative
open scoped Manifold ContDiff

variable {n k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

local notation "V" => (Fin n → ℂ)
local notation "M" => 𝓘(ℂ, V)
local notation "J" => 𝓘(ℝ, V)

section Action

variable [T2Space X] {G : Type*} [TopologicalSpace G] [Group G]
    [MulAction G X] [ContinuousSMul G X] (e : G ≃ₜ* (Fin k → Circle))

noncomputable example (ξ : Fin k → ℝ) : Flow ℝ X := torusFlow X e ξ

example (ξ : Fin k → ℝ) (t : ℝ) (x : X) :
    torusFlow X e ξ t x = e.symm (torusOneParameter ξ (ofAdd t)) • x :=
  torusFlow_apply X e ξ t x

noncomputable example (q : Chart n X) (z : V) : (Fin k → ℝ) →L[ℝ] V := torusGenerator e q z

example (q : Chart n X) (z : V) (ξ η : Fin k → ℝ) (c : ℝ) :
    torusGenerator e q z (ξ + c • η) = torusGenerator e q z ξ + c • torusGenerator e q z η := by
  rw [map_add, map_smul]

example (hh : ∀ g : G, ContMDiff M M ω (fun x : X ↦ g • x)) :
    ContMDiff (𝓘(ℝ, Fin k → ℝ).prod J) J ∞
      (fun p : (Fin k → ℝ) × X ↦ e.symm (fun i ↦ Circle.exp (p.1 i)) • p.2) :=
  contMDiff_torus_smul e hh

example (hh : ∀ g : G, ContMDiff M M ω (fun x : X ↦ g • x))
    (q : Chart n X) {x : X} (hx : x ∈ q.val.source) (ξ : Fin k → ℝ) :
    HasDerivAt (fun t : ℝ ↦ q.val (e.symm (torusOneParameter ξ (ofAdd t)) • x))
      (fderiv ℝ (fun v : Fin k → ℝ ↦ q.val (e.symm (fun i ↦ Circle.exp (v i)) • x)) 0 ξ) 0 :=
  hasDerivAt_torus_smul e hh q hx ξ

example (hh : ∀ g : G, ContMDiff M M ω (fun x : X ↦ g • x))
    (ξ : Fin k → ℝ) :
    IsSmoothChartField (fun (q : Chart n X) z ↦ torusGenerator e q z ξ) ∧
      (∀ (q : Chart n X) z, z ∈ q.val.target →
        ContDiffAt ℂ ω (fun y ↦ torusGenerator e q y ξ) z) ∧
      ∀ (x : X) (t : ℝ) (q : Chart n X), torusFlow X e ξ t x ∈ q.val.source →
        HasDerivAt (fun s ↦ q.val (torusFlow X e ξ s x))
          (torusGenerator e q (q.val (torusFlow X e ξ t x)) ξ) t :=
  torusGenerator_spec e hh ξ

example (hh : ∀ g : G, ContMDiff M M ω (fun x : X ↦ g • x))
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [ChartedSpace H G] [LieGroup I ∞ G]
    [IsMulCommutative G] [T2Space G] : ContMDiffSMul I J ∞ G X :=
  contMDiffSMul_of_holomorphic I hh

end Action

example [T2Space X] [MulAction Circle X] [ContinuousSMul Circle X]
    (hh : ∀ g : Circle, ContMDiff M M ω (fun x : X ↦ g • x)) :
    ContMDiffSMul (𝓡 1) J ∞ Circle X :=
  contMDiffSMul_of_holomorphic (𝓡 1) hh

-- The original dense direction recovers the rotated gradient with no change of speed.
example [T3Space X] [ConnectedSpace X] {w : ↥(closedForms n X)}
    {f : C^∞⟮J, X; ℝ⟯} {a : ℝ} (hs : IsKahlerRicciShrinker w f a) :
    letI := hs.positive.toEMetricSpace
    ∃ (Φ : Flow ℝ X) (hi : ∀ t, Isometry (Φ t)) (m : ℕ)
      (e : isometricFlowClosure Φ hi ≃ₜ* (Fin m → Circle)) (ξ : Fin m → ℝ),
      DenseRange (torusOneParameter ξ) ∧
      ∀ (q : Chart n X) (z : V), z ∈ q.val.target →
        torusGenerator e q z ξ = Complex.I • hs.positive.chartGradient f q z := by
  let := hs.positive.toEMetricSpace
  obtain ⟨Φ, hi, -, hγ, -, ha, m, e, ρ, hd, -, ht⟩ := hs.exists_rotated_gradient_torus
  obtain ⟨ξ, rfl, -⟩ := existsUnique_torusOneParameter ρ
  refine ⟨Φ, hi, m, e, ξ, hd, ?_⟩
  intro q z hz
  let x := q.val.symm z
  have hx : x ∈ q.val.source := q.val.map_target hz
  have he (t : ℝ) : torusFlow X e ξ t x = Φ t x := ht (ofAdd t) x
  have h := (torusGenerator_spec e (fun g ↦ (ha g).1) ξ).2.2 x 0 q
    (by rw [Flow.map_zero_apply]; exact hx)
  have h' := (hγ x 0 trivial).2 q (by simpa only [Flow.map_zero_apply] using hx)
  simp only [he, Flow.map_zero_apply, x, q.val.right_inv hz] at h h'
  exact h.unique h'

assert_no_sorry LeanGeometry.Kahler.torusFlow
assert_no_sorry LeanGeometry.Kahler.torusFlow_apply
assert_no_sorry LeanGeometry.Kahler.contMDiff_torus_smul
assert_no_sorry LeanGeometry.Kahler.hasDerivAt_torus_smul
assert_no_sorry LeanGeometry.Kahler.torusGenerator
assert_no_sorry LeanGeometry.Kahler.torusGenerator_spec
assert_no_sorry LeanGeometry.Kahler.contMDiffSMul_of_holomorphic
