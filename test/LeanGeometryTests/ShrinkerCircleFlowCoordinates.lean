module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleFlowCoordinates
import LeanGeometry.Bridges.Kahler.ShrinkerCircleQuotientChart
import Mathlib.Util.AssertNoSorry

open KAWA Filter Set LeanGeometry.Kahler
open scoped Manifold ContDiff Topology

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 1) → ℂ) ω X] {w : ↥(closedForms (m + 1) X)}
    [MulAction Circle X] [ContinuousSMul Circle X] {hw : IsPositiveForm w}
    {u : C^∞⟮𝓘(ℝ, Fin (m + 1) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 1) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)
local notation "V" => (Fin m → ℂ)
local notation "W" => (Fin (m + 1) → ℂ)

variable {p : Fin (m + 1) → ℂ} {z : Fin m → ℂ}

example : p ∈ C.coordDomain ↔ (p 0, fun i : Fin m ↦ p i.succ) ∈ C.box.source := Iff.rfl

example : IsOpen C.coordDomain := C.isOpen_coordDomain

example : C.coordMap p = C.q.val (C.F (p 0, fun i : Fin m ↦ p i.succ)) := rfl

example (hp : p ∈ C.coordDomain) : C.coordMap p ∈ C.q.val.target :=
  C.coordMap_mem_target hp

example (hp : p ∈ C.coordDomain) :
    C.q.val.symm (C.coordMap p) = C.F (p 0, fun i : Fin m ↦ p i.succ) :=
  C.symm_coordMap hp

example (hp : p ∈ C.coordDomain) : ContDiffAt ℂ ω C.coordMap p :=
  C.coordMap_holomorphic hp

example (hp : p ∈ C.coordDomain) : (fderiv ℂ C.coordMap p).IsInvertible :=
  C.isInvertible_fderiv_coordMap hp

example (hp : p ∈ C.coordDomain) :
    fderiv ℂ C.coordMap p (Pi.single 0 1) = Complex.I • hw.chartGradient u C.q (C.coordMap p) :=
  C.fderiv_coordMap_single hp

example (hz : z ∈ C.U) : ContDiffAt ℝ ∞ (fun b : V ↦ C.y (t,b)) z :=
  C.sectionHeight_smooth hz

example (hz : z ∈ C.U) :
    circleReductionSection (fun b : V ↦ C.y (t,b)) z ∈ C.coordDomain :=
  C.section_mem_source hz

example (hz : z ∈ C.U) :
    C.q.val.symm (C.coordMap (circleReductionSection (fun b : V ↦ C.y (t,b)) z)) =
      (C.σ z).val :=
  C.symm_coordMap_section hz

example (hz : z ∈ C.U) :
    u (C.q.val.symm (C.coordMap (circleReductionSection (fun b : V ↦ C.y (t,b)) z))) = t :=
  C.level_coordMap_section hz

example :
    ∀ᶠ r in 𝓝 (t, (0 : V)), let p := circleReductionSection (fun b : V ↦ C.y (r.1,b)) r.2
      p ∈ C.coordDomain ∧ u (C.q.val.symm (C.coordMap p)) = r.1 :=
  C.eventually_coordMap_section

-- At any regular orbit, choose a quotient chart. Both the whole central
-- slice and the nearby levels use the same holomorphic parametrization.
example [FaithfulSMul Circle X] [T2Space X] [PreconnectedSpace X]
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, W) 𝓘(ℂ, W) ω (fun y : X ↦ g • y))
    (hreg : TauCeti.IsRegularValue 𝓘(ℝ, W) 𝓘(ℝ, ℝ) u t) (x : hw.circleLevel u hgen t) :
    ∃ C : hw.CircleQuotientChart u hgen t x,
      (∀ z : V, z ∈ C.U → let σ := circleReductionSection (fun b : V ↦ C.y (t,b))
        ContDiffAt ℝ ∞ σ z ∧ C.q.val.symm (C.coordMap (σ z)) = (C.σ z).val ∧
        ∀ᶠ p in 𝓝 (σ z), C.coordMap p ∈ C.q.val.target ∧
          fderiv ℂ C.coordMap p (Pi.single 0 1) =
            Complex.I • hw.chartGradient u C.q (C.coordMap p)) ∧
      ∀ᶠ r in 𝓝 (t, (0 : V)), let p := circleReductionSection (fun b : V ↦ C.y (r.1,b)) r.2
        ContDiffAt ℂ ω C.coordMap p ∧ (fderiv ℂ C.coordMap p).IsInvertible ∧
          u (C.q.val.symm (C.coordMap p)) = r.1 := by
  obtain ⟨D⟩ := hw.nonempty_circleQuotientChart u hgen hh t hreg x
  refine ⟨D, fun z hz ↦ ⟨contDiffAt_circleReductionSection (D.sectionHeight_smooth hz),
    D.symm_coordMap_section hz, ?_⟩, ?_⟩
  · filter_upwards [D.isOpen_coordDomain.eventually_mem (D.section_mem_source hz)] with p hp
    exact ⟨D.coordMap_mem_target hp, D.fderiv_coordMap_single hp⟩
  · filter_upwards [D.eventually_coordMap_section] with r hr
    exact ⟨D.coordMap_holomorphic hr.1, D.isInvertible_fderiv_coordMap hr.1, hr.2⟩

open LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

assert_no_sorry coordDomain
assert_no_sorry isOpen_coordDomain
assert_no_sorry coordMap
assert_no_sorry coordMap_mem_target
assert_no_sorry symm_coordMap
assert_no_sorry coordMap_holomorphic
assert_no_sorry isInvertible_fderiv_coordMap
assert_no_sorry fderiv_coordMap_single
assert_no_sorry sectionHeight_smooth
assert_no_sorry section_mem_source
assert_no_sorry symm_coordMap_section
assert_no_sorry level_coordMap_section
assert_no_sorry eventually_coordMap_section
