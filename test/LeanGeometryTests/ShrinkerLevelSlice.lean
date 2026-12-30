module

import LeanGeometry.Bridges.Kahler.ShrinkerLevelSlice
import LeanGeometry.Bridges.Kahler.ShrinkerCircleStabilizer
import LeanGeometry.Topology.OrbitQuotientSlice
import LeanGeometry.Geometry.Complex.FiniteLinearStabilizer
import Mathlib.Util.AssertNoSorry

/-! Check the height equation and use the section of an actual regular
circle level to compare nearby orbit representatives. -/

open KAWA LeanGeometry LeanGeometry.Kahler Filter Complex MulAction
open scoped Topology ContDiff Manifold

attribute [local instance] KAWA.real_smooth_manifold

section Height

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

example (U : ℂ × E → ℝ)
    (hs : ∀ᶠ v in 𝓝 (0 : ℂ × E), ContDiffAt ℝ ∞ U v)
    (hd : fderiv ℝ U 0 (I, 0) ≠ 0) :
    ∃ y : ℝ × E → ℝ, y (U 0, 0) = 0 ∧
      (∀ᶠ p in 𝓝 (U 0, (0 : E)), ContDiffAt ℝ ∞ y p ∧ U (y p • I, p.2) = p.1) ∧
      ∀ᶠ v in 𝓝 ((U 0, (0 : E)), (0 : ℝ)), U (v.2 • I, v.1.2) = v.1.1 ↔ y v.1 = v.2 :=
  exists_smooth_level_height U hs hd

variable {X : Type*} [TopologicalSpace X] [MulAction Circle X] [Module ℂ E]

example (u : X → ℝ) (t : ℝ)
    (hu : ∀ (g : Circle) x, u (g • x) = u x)
    (S : SubMulAction Circle X) (hs : ∀ a : X, a ∈ S ↔ u a = t) (x : S)
    (H : Subgroup Circle) [Finite H] (ρ : ContRepresentation ℂ H E)
    (F : ℂ × E → X) (h0 : F 0 = x.val) (hF : IsLocalHomeomorphOn F {0})
    (hr : ∀ᶠ v in 𝓝 (0 : ℂ × E), ContDiffAt ℝ ∞ (u ∘ F) v)
    (hd : fderiv ℝ (u ∘ F) 0 (I, 0) ≠ 0)
    (hact : ∀ᶠ v in 𝓝 (0 : ℂ × E), F v = Circle.exp v.1.re • F (v.1.im • I, v.2))
    (he : ∀ h : H, ∀ᶠ v in 𝓝 (0 : ℂ × E), F (v.1, ρ h v.2) = h.val • F v) :
    ∃ y : ℝ × E → ℝ, y (t, 0) = 0 ∧
      (∀ᶠ p in 𝓝 (t, (0 : E)), ContDiffAt ℝ ∞ y p ∧
        u (F (y p • I, p.2)) = p.1 ∧ ∀ h : H, y (p.1, ρ h p.2) = y p) ∧
      (∀ᶠ v in 𝓝 ((t, (0 : E)), (0 : ℝ)), u (F (v.2 • I, v.1.2)) = v.1.1 ↔ y v.1 = v.2) ∧
      ∃ σ : E → S, σ 0 = x ∧
        (∀ᶠ z in 𝓝 (0 : E), (σ z : X) = F (y (t, z) • I, z)) ∧
        (∀ᶠ z in 𝓝 (0 : E), ∀ h : H, σ (ρ h z) = h.val • σ z) ∧
        IsLocalHomeomorphOn (fun p : Circle × E ↦ p.1 • σ p.2) {(1, 0)} :=
  exists_equivariant_level_slice u t hu S hs x H ρ F h0 hF hr hd hact he

end Height

section Graph

variable {X E : Type*} [TopologicalSpace E] [Zero E] [TopologicalSpace X] [MulAction Circle X]

example (S : SubMulAction Circle X) (σ : E → S)
    (F : ℂ × E → X) (hF : IsLocalHomeomorphOn F {0})
    (hact : ∀ᶠ v in 𝓝 (0 : ℂ × E), F v = Circle.exp v.1.re • F (v.1.im • I, v.2))
    (y : E → ℝ) (hy : y 0 = 0) (hc : ∀ᶠ z in 𝓝 (0 : E), ContinuousAt y z)
    (hσ : ∀ᶠ z in 𝓝 (0 : E), (σ z : X) = F (y z • I, z))
    (hlev : ∀ᶠ v in 𝓝 (0 : ℂ × E), F v ∈ S → y v.2 = v.1.im) :
    IsLocalHomeomorphOn (fun p : Circle × E ↦ p.1 • σ p.2) {(1, 0)} :=
  isLocalHomeomorphOn_level_slice S σ F hF hact y hy hc hσ hlev

end Graph

variable {n m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "E" => (Fin m → ℂ)
local notation "V" => (Fin n → ℂ)
local notation "J" => 𝓘(ℝ, V)

example (hw : IsPositiveForm w)
    (u : C^∞⟮J, X; ℝ⟯) (x : X) (q : Chart n X) (hx : x ∈ q.val.source)
    (F : ℂ × E → X) (h0 : F 0 = x)
    (hF : IsLocalDiffeomorphAt 𝓘(ℂ, ℂ × E) 𝓘(ℂ, V) ω F 0)
    (hder : HasDerivAt (fun t : ℂ ↦ q.val (F (t, 0)))
      (I • hw.chartGradient u q (q.val x)) 0)
    (hne : I • hw.chartGradient u q (q.val x) ≠ 0) :
    fderiv ℝ (u ∘ F) 0 (I, 0) < 0 :=
  hw.flow_chart_imaginary_derivative_neg u x q hx F h0 hF hder hne

variable [MulAction Circle X] [ContinuousSMul Circle X]

example (hw : IsPositiveForm w) (u : C^∞⟮J, X; ℝ⟯)
    (hgen : ∀ (b : X) (e : Chart n X), b ∈ e.val.source →
      HasDerivAt (fun s ↦ e.val (Circle.exp s • b)) (I • hw.chartGradient u e (e.val b)) 0)
    (t : ℝ) (x : hw.circleLevel u hgen t)
    (H : Subgroup Circle) [Finite H] (ρ : ContRepresentation ℂ H E)
    (q : Chart n X) (hx : x.val ∈ q.val.source)
    (F : ℂ × E → X) (h0 : F 0 = x.val)
    (hF : IsLocalDiffeomorphAt 𝓘(ℂ, ℂ × E) 𝓘(ℂ, V) ω F 0)
    (hder : HasDerivAt (fun s : ℂ ↦ q.val (F (s, 0)))
      (I • hw.chartGradient u q (q.val x.val)) 0)
    (hne : I • hw.chartGradient u q (q.val x.val) ≠ 0)
    (hact : ∀ᶠ v in 𝓝 (0 : ℂ × E), F v = Circle.exp v.1.re • F (v.1.im • I, v.2))
    (he : ∀ h : H, ∀ᶠ v in 𝓝 (0 : ℂ × E), F (v.1, ρ h v.2) = h.val • F v) :
    ∃ y : ℝ × E → ℝ, y (t, 0) = 0 ∧
      (∀ᶠ p in 𝓝 (t, (0 : E)), ContDiffAt ℝ ∞ y p ∧
        u (F (y p • I, p.2)) = p.1 ∧ ∀ h : H, y (p.1, ρ h p.2) = y p) ∧
      (∀ᶠ v in 𝓝 ((t, (0 : E)), (0 : ℝ)), u (F (v.2 • I, v.1.2)) = v.1.1 ↔ y v.1 = v.2) ∧
      ∃ σ : E → hw.circleLevel u hgen t, σ 0 = x ∧
        (∀ᶠ z in 𝓝 (0 : E), (σ z : X) = F (y (t, z) • I, z)) ∧
        (∀ᶠ z in 𝓝 (0 : E), ∀ h : H, σ (ρ h z) = h.val • σ z) ∧
        IsLocalHomeomorphOn (fun p : Circle × E ↦ p.1 • σ p.2) {(1, 0)} :=
  hw.exists_circleLevel_slice u hgen t x H ρ q hx F h0 hF hder hne hact he

variable [T2Space X]

-- The quotient chart retains the stabilizer orbit equivalence for this
-- section and the explicit formula for its representatives.
example (hw : IsPositiveForm w) (u : C^∞⟮J, X; ℝ⟯)
    (hgen : ∀ (b : X) (e : Chart n X), b ∈ e.val.source →
      HasDerivAt (fun s ↦ e.val (Circle.exp s • b)) (I • hw.chartGradient u e (e.val b)) 0)
    (t : ℝ) (x : hw.circleLevel u hgen t)
    (hreg : TauCeti.IsRegularValue J 𝓘(ℝ) u t)
    (ρ : ContRepresentation ℂ (stabilizer Circle x.val) E)
    (q : Chart n X) (hx : x.val ∈ q.val.source)
    (F : ℂ × E → X) (h0 : F 0 = x.val)
    (hF : IsLocalDiffeomorphAt 𝓘(ℂ, ℂ × E) 𝓘(ℂ, V) ω F 0)
    (hder : HasDerivAt (fun s : ℂ ↦ q.val (F (s, 0)))
      (I • hw.chartGradient u q (q.val x.val)) 0)
    (hne : I • hw.chartGradient u q (q.val x.val) ≠ 0)
    (hact : ∀ᶠ v in 𝓝 (0 : ℂ × E), F v = Circle.exp v.1.re • F (v.1.im • I, v.2))
    (he : ∀ h : stabilizer Circle x.val, ∀ᶠ v in 𝓝 (0 : ℂ × E), F (v.1, ρ h v.2) = h.val • F v) :
    ∃ (y : ℝ × E → ℝ) (σ : E → hw.circleLevel u hgen t) (U : Set E),
      IsOpen U ∧ 0 ∈ U ∧ σ 0 = x ∧
      (∀ z ∈ U, (σ z : X) = F (y (t, z) • I, z)) ∧
      ∀ z ∈ U, ∀ b ∈ U, ∀ g : Circle,
        g • σ z = σ b ↔ ∃ h : stabilizer Circle x.val, h.val = g ∧ ρ h z = b := by
  let H := stabilizer Circle x.val
  let Y := hw.circleLevel u hgen t
  let : Finite H := hw.finite_stabilizer_of_regular u hgen t hreg x.val x.property
  obtain ⟨y, -, -, -, σ, hσ, hσF, hσH, hσloc⟩ :=
    hw.exists_circleLevel_slice u hgen t x H ρ q hx F h0 hF hder hne hact he
  let A := linearSliceAction ρ
  let := A
  let : SMul H E := A.toSMul
  let := continuousConstSMul_linearSliceAction ρ
  let : ContinuousSMul Circle Y :=
    ⟨(continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  let := TauCeti.properSMul_of_compactSpace Circle Y
  have hH : H = stabilizer Circle (σ 0) := by
    rw [hσ, SubMulAction.stabilizer_of_subMul]
  obtain ⟨U, ho, hu, hsub, -, hm, -⟩ := exists_orbitQuotientSlice H σ 0 hH
    (fun h ↦ map_zero (ρ h)) hσH hσloc hσF
  exact ⟨y, σ, U, ho, hu, hσ, fun _ hz ↦ hsub hz, hm⟩

assert_no_sorry LeanGeometry.Kahler.exists_smooth_level_height
assert_no_sorry LeanGeometry.Kahler.isLocalHomeomorphOn_level_slice
assert_no_sorry LeanGeometry.Kahler.exists_equivariant_level_slice
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.flow_chart_imaginary_derivative_neg
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_circleLevel_slice
