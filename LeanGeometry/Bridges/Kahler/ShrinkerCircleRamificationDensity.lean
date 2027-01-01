module

public import LeanGeometry.Bridges.Kahler.RamificationProduct
public import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranch
public import LeanGeometry.Bridges.Kahler.ShrinkerCircleReducedDeterminant
public import LeanGeometry.Bridges.Kahler.ShrinkerCircleWeakRicci

/-! # The ramification density on an ordinary orbit chart

The squared modulus of the full ramification product divided by the reduced
determinant descends continuously, including at intersections of branches.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA Filter MulAction
open scoped Manifold ContDiff Topology ComplexOrder

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)

local notation "E" => (Fin (m + 1) → ℂ)
local notation "U₀" => (C.U : Set (Fin (m + 2 - 1) → ℂ))
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

/-- The density on the orbit chart, extended by zero off the chart. -/
noncomputable def ramificationDensity : Q → ℝ :=
  letI := C.finite
  let B := ramificationCoordinates C.ρ C.injective
  Function.extend ((U₀).domRestrict C.proj)
    (fun a : C.U ↦ Complex.normSq (ramificationProduct C.ρ B a.val) /
      (C.reducedMatrix a.val).det.re) (fun _ ↦ 0)

variable [T2Space X]
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 2) → ℂ) 𝓘(ℂ, Fin (m + 2) → ℂ) ω
      (fun y : X ↦ g • y))
    (hp : ∀ (g : Circle) (q : Chart (m + 2) X) b, b ∈ q.val.target →
      ∀ v p, pullbackPairing w (fun y : X ↦ g • y) q b v p = w.val q b ![v, p])

include hh hp

/-- Every lift gives the same density, even on the ramification divisor. -/
theorem ramificationDensity_proj {z : E} (hz : z ∈ C.U) :
    letI := C.finite
    C.ramificationDensity (C.proj z) =
      Complex.normSq (ramificationProduct C.ρ (ramificationCoordinates C.ρ C.injective) z) /
        (C.reducedMatrix z).det.re := by
  let := C.finite
  let B := ramificationCoordinates C.ρ C.injective
  let d (v : E) := Complex.normSq (ramificationProduct C.ρ B v) / (C.reducedMatrix v).det.re
  have h : Function.FactorsThrough (fun a : C.U ↦ d a.val) ((U₀).domRestrict C.proj) := by
    intro a b hab
    obtain ⟨g, hg⟩ := orbitRel_apply.mp (Quotient.exact
      (show C.proj a.val = C.proj b.val from hab))
    obtain ⟨k, -, hk⟩ := (C.smul_eq_iff b.val b.property a.val a.property g).mp hg
    change d a.val = d b.val
    unfold d
    rw [← hk, normSq_ramificationProduct_action C.ρ B k b.val,
      C.det_reducedMatrix_invariant hh hp b.property k]
  exact h.extend_apply (fun _ ↦ 0) ⟨z, hz⟩

theorem continuousOn_ramificationDensity : ContinuousOn C.ramificationDensity C.V := by
  let := C.finite
  let B := ramificationCoordinates C.ρ C.injective
  have hpos (z : E) (hz : z ∈ C.U) : 0 < (C.reducedMatrix z).det.re :=
    (Complex.pos_iff.mp (C.reducedMatrix_spec hz).1.det_pos).1
  have hd : ContinuousOn (fun z : E ↦ (C.reducedMatrix z).det.re) U₀ := by
    have hlog : ContinuousOn (fun z : E ↦ Real.log (C.reducedMatrix z).det.re) U₀ :=
      fun _ hz ↦ (C.contDiffAt_log_det_reducedMatrix hz).continuousAt.continuousWithinAt
    exact (Real.continuous_exp.comp_continuousOn hlog).congr fun z hz ↦
      (Real.exp_log (hpos z hz)).symm
  have hn : Continuous (fun z : E ↦ Complex.normSq (ramificationProduct C.ρ B z)) :=
    Complex.continuous_normSq.comp (continuous_iff_continuousAt.mpr fun z ↦
      (analyticAt_ramificationProduct C.ρ B z).continuousAt)
  have hc : ContinuousOn (C.ramificationDensity ∘ C.proj) U₀ :=
    (hn.continuousOn.div hd (fun z hz ↦ (hpos z hz).ne')).congr fun _ hz ↦
      C.ramificationDensity_proj hh hp hz
  rw [← C.image_proj]
  rintro _ ⟨z, hz, rfl⟩
  let a : U₀ := ⟨z, hz⟩
  have he := C.isOpenMap_proj.map_nhds_eq (x := a)
    C.continuousOn_proj.domRestrict.continuousAt
  apply ContinuousAt.continuousWithinAt
  change Tendsto _ (𝓝 (((U₀).domRestrict C.proj) a)) _
  rw [← he, tendsto_map'_iff]
  exact hc.domRestrict.continuousAt

local notation "R" => (ContRepresentation.toRepresentation ℂ (stabilizer Circle x.val) E C.ρ)

/-- The lifted density vanishes precisely on the reflecting hyperplanes. -/
theorem ramificationDensity_proj_eq_zero_iff {z : E} (hz : z ∈ C.U) :
    letI := C.finite
    C.ramificationDensity (C.proj z) = 0 ↔ ∃ D : (R).reflectingHyperplanes, z ∈ D.val := by
  let := C.finite
  have hpos : 0 < (C.reducedMatrix z).det.re :=
    (Complex.pos_iff.mp (C.reducedMatrix_spec hz).1.det_pos).1
  rw [C.ramificationDensity_proj hh hp hz, div_eq_zero_iff, or_iff_left hpos.ne',
    Complex.normSq_eq_zero, ramificationProduct_eq_zero_iff]

/-- Every point in the chart is a limit of lifts with nonzero density. -/
theorem subset_closure_ramificationDensity_proj_ne_zero :
    U₀ ⊆ closure {a : E | C.ramificationDensity (C.proj a) ≠ 0} := by
  let := C.finite
  let B := ramificationCoordinates C.ρ C.injective
  have hd := MeasureTheory.Measure.dense_of_ae (ae_ramificationProduct_ne_zero C.ρ B)
  refine (hd.open_subset_closure_inter C.isOpen_U).trans (closure_mono ?_)
  rintro z ⟨hz, hn⟩ he
  exact hn ((ramificationProduct_eq_zero_iff C.ρ B z).mpr
    ((C.ramificationDensity_proj_eq_zero_iff hh hp hz).mp he))

open MeasureTheory

/-- On the support of a test, the lifted logarithmic density agrees almost
everywhere with the full potential. The test may meet any branch locus. -/
theorem integral_log_ramificationDensity_proj_mul_localDDC {φ : E → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ U₀) (v r : E) :
    letI := C.finite
    let B := ramificationCoordinates C.ρ C.injective
    Integrable (fun a ↦ Real.log (C.ramificationDensity (C.proj a)) * localDDC φ a ![v,r]) ∧
    (∫ a, Real.log (C.ramificationDensity (C.proj a)) * localDDC φ a ![v,r]) =
      ∫ a, (-Real.log (C.reducedMatrix a).det.re +
        Real.log (Complex.normSq (ramificationProduct C.ρ B a))) * localDDC φ a ![v,r] := by
  let := C.finite
  intro B
  have he : (fun a ↦ Real.log (C.ramificationDensity (C.proj a)) * localDDC φ a ![v,r])
      =ᵐ[MeasureTheory.volume] fun a ↦ (-Real.log (C.reducedMatrix a).det.re +
        Real.log (Complex.normSq (ramificationProduct C.ρ B a))) * localDDC φ a ![v,r] := by
    filter_upwards [ae_ramificationProduct_ne_zero C.ρ B] with a ha
    by_cases h : a ∈ tsupport φ
    · have hd : 0 < (C.reducedMatrix a).det.re :=
        (Complex.pos_iff.mp (C.reducedMatrix_spec (hs h)).1.det_pos).1
      rw [C.ramificationDensity_proj hh hp (hs h),
        Real.log_div (Complex.normSq_eq_zero.not.mpr ha) hd.ne', sub_eq_neg_add]
    · have hd : a ∉ tsupport (fderiv ℝ φ) := fun h' ↦ h (tsupport_fderiv_subset ℝ h')
      simp [localDDC, extDeriv_dC_eq hφ.contDiffAt, leviValue, fderiv_of_notMem_tsupport ℝ hd]
  refine ⟨Integrable.congr ?_ he.symm, integral_congr_ae he⟩
  have hlog : ContDiffOn ℝ 2 (fun a ↦ Real.log (C.reducedMatrix a).det.re) U₀ := fun _ ha ↦
    ((C.contDiffAt_log_det_reducedMatrix ha).of_le (by simp)).contDiffWithinAt
  have hi := (integral_mul_localDDC_of_contDiffOn C.isOpen_U hlog hφ hc hs v r).1
  have hj := integrable_log_normSq_ramificationProduct_mul_localDDC C.ρ B hφ hc v r
  simp only [add_mul, neg_mul]
  exact hi.neg.add hj

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
