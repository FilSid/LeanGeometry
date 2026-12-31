module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchModel
import LeanGeometry.Bridges.Kahler.ShrinkerCircleOrbitLinePower
import LeanGeometry.Geometry.Complex.NormalPowerDescent
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Util.AssertNoSorry

open LeanGeometry LeanGeometry.Kahler Set MulAction KAWA
open scoped Manifold ContDiff Topology

section

variable {F Y : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

example {r : ℕ} (hr : 0 < r) {U : Set (ℂ × F)} {f : ℂ × F → Y} (ho : IsOpen U)
    (hd : DifferentiableOn ℂ (f ∘ normalPowerMap r) U) :
    AnalyticOnNhd ℂ f (normalPowerMap r '' U) :=
  analyticOnNhd_of_comp_normalPowerMap hr ho hd

-- In particular, the open set can be prescribed downstairs.
example {r : ℕ} (hr : 0 < r) {V : Set (ℂ × F)} {f : ℂ × F → Y} (ho : IsOpen V)
    (hd : DifferentiableOn ℂ (f ∘ normalPowerMap r) (normalPowerMap r ⁻¹' V)) :
    AnalyticOnNhd ℂ f V := by
  let : NeZero r := ⟨hr.ne'⟩
  have hq : IsOpenQuotientMap (normalPowerMap (F := F) r) :=
    (Complex.isOpenQuotientMap_pow r).prodMap (Homeomorph.refl F).isOpenQuotientMap
  have h := analyticOnNhd_of_comp_normalPowerMap hr (ho.preimage hq.continuous) hd
  rwa [image_preimage_eq _ hq.surjective] at h

variable {H : Type*} [Group H] [Finite H] {ρ : ContRepresentation ℂ H F}
    {D : Submodule ℂ F} (B : ReflectionCoordinates ρ D)

example {U : Set F} {f : F → Y} (ho : IsOpen U)
    (hd : DifferentiableOn ℂ (f ∘ B.normalPower) U) :
    AnalyticOnNhd ℂ f (B.normalPower '' U) :=
  B.analyticOnNhd_of_comp_normalPower ho hd

example {U : Set F} {f : F → Y} (ho : IsOpen U) (hd : DifferentiableOn ℂ f U)
    (hi : ∀ (g : linearFixingSubgroup ρ D) (z : F), z ∈ U → ρ g.val z ∈ U →
      f (ρ g.val z) = f z) :
    ∃ g : F → Y, AnalyticOnNhd ℂ g (B.normalPower '' U) ∧ EqOn (g ∘ B.normalPower) f U :=
  B.exists_analyticOnNhd_normalPower ho hd hi

end

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart n X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x)
    (D : hw.CircleQuotientChart u hgen t x')
    (L : Submodule ℂ (Fin (n - 1) → ℂ)) (P : C.BranchPowerChart L)
local notation "E" => (Fin (n - 1) → ℂ)

/-- The actual powered multiplier becomes a nowhere vanishing holomorphic
function on the image of the overlap, including along the branch. -/
private theorem analytic_multiplier_on_branch_overlap {N : ℕ}
    (hN : ∀ (p : hw.circleLevel u hgen t) (g : Circle), g • p = p → g ^ N = 1)
    (hh : ∀ g : Circle,
      ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω (fun b : X ↦ g • b)) :
    let W := P.U ∩ C.proj ⁻¹' D.V
    ∃ f : E → ℂ, AnalyticOnNhd ℂ f (P.B.normalPower '' W) ∧
      (∀ v ∈ P.B.normalPower '' W, f v ≠ 0) ∧
      EqOn (f ∘ P.B.normalPower) (C.orbitLineTransition D N ∘ C.proj) W := by
  intro W
  let := C.finite
  have ho : IsOpen W := (C.continuousOn_proj.mono P.subset).isOpen_inter_preimage
    P.isOpen_U D.isOpen_V
  have hd : DifferentiableOn ℂ (C.orbitLineTransition D N ∘ C.proj) W :=
    fun z hz ↦ ((C.contDiffAt_orbitLineTransition_proj D hN hh
      (P.subset hz.1) hz.2).differentiableAt (by simp)).differentiableWithinAt
  have hi (g : linearFixingSubgroup C.ρ L) (z : E) (hz : z ∈ W) (hg : C.ρ g.val z ∈ W) :
      C.orbitLineTransition D N (C.proj (C.ρ g.val z)) =
        C.orbitLineTransition D N (C.proj z) := by
    have he : C.proj (C.ρ g.val z) = C.proj z :=
      Quotient.sound (orbitRel_apply.mpr ⟨g.val.val,
        (C.smul_eq_iff z (P.subset hz.1) _ (P.subset hg.1) g.val.val).mpr
          ⟨g.val, rfl, rfl⟩⟩)
    exact congrArg _ he
  obtain ⟨f, ha, he⟩ := P.B.exists_analyticOnNhd_normalPower ho hd hi
  refine ⟨f, ha, ?_, he⟩
  rintro _ ⟨z, hz, rfl⟩
  exact fun h ↦ C.orbitLineTransition_ne_zero D N (C.proj z) ((he hz).symm.trans h)

assert_no_sorry LeanGeometry.analyticOnNhd_of_comp_normalPowerMap
assert_no_sorry LeanGeometry.ReflectionCoordinates.analyticOnNhd_of_comp_normalPower
assert_no_sorry LeanGeometry.ReflectionCoordinates.exists_analyticOnNhd_normalPower
assert_no_sorry analytic_multiplier_on_branch_overlap
