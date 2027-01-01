module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleLiftedTests
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA MulAction Filter
open scoped Manifold ContDiff Topology Distributions

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x) (D : hw.CircleQuotientChart u hgen t x')

local notation "E" => (Fin (m + 1) → ℂ)
local notation "H" => (stabilizer Circle x.val)

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (P : orbitRel.Quotient Circle (hw.circleLevel u hgen t) → Y)

local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

open MeasureTheory Set
open ContinuousAlternatingMap (pairedWedge)
local notation "μ" => (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)
local notation "G" => (stabilizer Circle x'.val)

-- Support may be checked in the ambient coordinates.
example [T2Space X]
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 2) → ℂ) 𝓘(ℂ, Fin (m + 2) → ℂ) ω
      (fun y : X ↦ g • y))
    (hp : ∀ (g : Circle) (q : Chart (m + 2) X) b, b ∈ q.val.target →
      ∀ u v, pullbackPairing w (fun y : X ↦ g • y) q b u v = w.val q b ![u, v])
    (R : Y → Y [⋀^Fin (m + m)]→L[ℝ] ℂ)
    (hP : ContDiffOn ℝ ∞ (P ∘ C.proj) (C.liftedOverlap D : Set E))
    (hR : ContDiff ℝ ∞ R) (hK : IsCompact ((C.V ∩ D.V) ∩ P ⁻¹' tsupport R)) :
    ∃ (θ : 𝓓(C.liftedOverlap D, E [⋀^Fin (m + m)]→L[ℝ] ℂ))
      (η : 𝓓(D.liftedOverlap C, E [⋀^Fin (m + m)]→L[ℝ] ℂ)),
    (∀ z ∈ C.liftedOverlap D, θ z =
      (R (P (C.proj z))).compContinuousLinearMap (fderiv ℝ (P ∘ C.proj) z)) ∧
    (∀ z ∈ D.liftedOverlap C, η z =
      (R (P (D.proj z))).compContinuousLinearMap (fderiv ℝ (P ∘ D.proj) z)) ∧
    tsupport θ ⊆ (C.U : Set (Fin (m + 2 - 1) → ℂ)) ∩ C.proj ⁻¹' ((C.V ∩ D.V) ∩ P ⁻¹' tsupport R) ∧
    tsupport η ⊆ (D.U : Set (Fin (m + 2 - 1) → ℂ)) ∩ D.proj ⁻¹' ((C.V ∩ D.V) ∩ P ⁻¹' tsupport R) ∧
    (∀ v : Fin (m + m + 2) → E,
    let b := v ∘ Fin.cast (Nat.add_comm 2 (m + m))
    ((Nat.card H : ℝ)⁻¹ • (∫ z, pairedWedge μ (μ).continuous₂ (C.reducedRicci z) (θ z) b) =
    (Nat.card G : ℝ)⁻¹ • ∫ z, pairedWedge μ (μ).continuous₂ (D.reducedRicci z) (η z) b)) ∧
    letI := C.finite
    letI := D.finite
    let B := ramificationCoordinates C.ρ C.injective
    let B' := ramificationCoordinates D.ρ D.injective
    (Nat.card H : ℝ)⁻¹ •
      (∑ d, ((Nat.card (linearFixingSubgroup C.ρ d.val) : ℝ) - 1) •
        ∫ p : Fin m → ℂ, θ ((B d).tangentEquiv.symm p : E)
          (fun i ↦ ((B d).tangentEquiv.symm (complexFrame m i) : E))) =
    (Nat.card G : ℝ)⁻¹ •
      (∑ d, ((Nat.card (linearFixingSubgroup D.ρ d.val) : ℝ) - 1) •
        ∫ p : Fin m → ℂ, η ((B' d).tangentEquiv.symm p : E)
          (fun i ↦ ((B' d).tangentEquiv.symm (complexFrame m i) : E))) := by
  refine C.exists_testForms_ramification_eq D P hh hp R hP (fun _ _ ↦ hR.contDiffAt)
    hK inter_subset_left ?_
  intro b hb h
  exact image_eq_zero_of_notMem_tsupport (fun hk ↦ h ⟨hb, hk⟩)

assert_no_sorry exists_testForm_comp_proj
assert_no_sorry exists_testForms_ramification_eq

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA MulAction Set
open scoped Manifold ContDiff Distributions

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

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (P : orbitRel.Quotient Circle (hw.circleLevel u hgen t) → Y)

-- The former support hypothesis still gives the same test and support bound.
example {k : ℕ} (R : Y → Y [⋀^Fin k]→L[ℝ] ℂ)
    (hP : ContDiffOn ℝ ∞ (P ∘ C.proj) (C.liftedOverlap D : Set E))
    (hR : ∀ b ∈ C.V ∩ D.V, ContDiffAt ℝ ∞ R (P b))
    {K : Set Q} (hK : IsCompact K) (hV : K ⊆ C.V ∩ D.V)
    (hzero : ∀ b ∈ C.V ∩ D.V, b ∉ K → R (P b) = 0) :
    ∃ θ : 𝓓(C.liftedOverlap D, E [⋀^Fin k]→L[ℝ] ℂ),
      (∀ z ∈ C.liftedOverlap D, θ z =
        (R (P (C.proj z))).compContinuousLinearMap (fderiv ℝ (P ∘ C.proj) z)) ∧
      tsupport θ ⊆ (C.U : Set (Fin (m + 2 - 1) → ℂ)) ∩ C.proj ⁻¹' K := by
  refine C.exists_testForm_comp_proj_of_pullback_eq_zero D P R hP hR hK hV ?_
  intro z hz hn
  rw [hzero _ ⟨C.image_proj ▸ mem_image_of_mem _ hz.1, hz.2⟩ hn]
  rfl

-- The identity one-form on ℂ is nonzero over the orbit of the center.
-- Its pullback by the constant map has empty support on the entire chart.
example :
    let P := fun _ : Q ↦ (0 : ℂ)
    let R := fun _ : ℂ ↦ ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℂ (0 : Fin 1)
      (ContinuousLinearMap.id ℝ ℂ)
    (¬ ∀ b ∈ C.V ∩ C.V, b ∉ (∅ : Set Q) → R (P b) = 0) ∧
      ∃ θ : 𝓓(C.liftedOverlap C, E [⋀^Fin 1]→L[ℝ] ℂ),
        (∀ z ∈ C.liftedOverlap C, θ z =
          (R (P (C.proj z))).compContinuousLinearMap (fderiv ℝ (P ∘ C.proj) z)) ∧
        tsupport θ = ∅ := by
  intro P R
  constructor
  · intro h
    have hb : C.proj 0 ∈ C.V := C.image_proj ▸ mem_image_of_mem _ C.zero_mem_U
    have he := h (C.proj 0) ⟨hb, hb⟩ (notMem_empty _)
    exact one_ne_zero (α := ℂ) (DFunLike.congr_fun he (fun _ ↦ 1))
  have hz (z : E) : (R (P (C.proj z))).compContinuousLinearMap
      (fderiv ℝ (P ∘ C.proj) z) = 0 := by
    have hd : fderiv ℝ (P ∘ C.proj) z = 0 := fderiv_const_apply (0 : ℂ)
    rw [hd]
    exact ContinuousAlternatingMap.ext fun _ ↦ rfl
  obtain ⟨θ, hθ, hs⟩ := C.exists_testForm_comp_proj_of_pullback_eq_zero C P R
    contDiffOn_const (fun _ _ ↦ contDiffAt_const) isCompact_empty (empty_subset _)
    (fun z _ _ ↦ hz z)
  exact ⟨θ, hθ, subset_empty_iff.mp (by simpa using hs)⟩

assert_no_sorry exists_testForm_comp_proj_of_pullback_eq_zero

assert_no_sorry exists_testForms_ramification_eq_of_pullback_eq_zero

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
