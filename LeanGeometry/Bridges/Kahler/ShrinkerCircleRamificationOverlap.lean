module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleRamificationDensity
import LeanGeometry.Bridges.Kahler.ShrinkerCircleRamificationTransition
import LeanGeometry.Bridges.Kahler.ShrinkerCircleDensityFactor
import LeanGeometry.Bridges.Kahler.LogUnitWeakHessian

/-! # The change of ramification density on an orbit chart overlap

On the ordinary quotient the ratio extends to a continuous positive
function. On a single uniformizer the logarithms give the same weak
pairing. No change of variables for currents on the quotient is assumed.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA Filter MulAction Set MeasureTheory
open scoped Manifold ContDiff Topology ComplexOrder

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x) (D : hw.CircleQuotientChart u hgen t x')

local notation "E" => (Fin (m + 1) → ℂ)
local notation "K" => 𝓘(ℂ, E)

local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

variable [T2Space X]
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 2) → ℂ) 𝓘(ℂ, Fin (m + 2) → ℂ) ω
      (fun y : X ↦ g • y))
    (hp : ∀ (g : Circle) (q : Chart (m + 2) X) b, b ∈ q.val.target →
      ∀ v p, pullbackPairing w (fun y : X ↦ g • y) q b v p = w.val q b ![v, p])

include hh hp

/-- On a neighborhood of any two lifts of the same orbit, the quotient
densities differ by a positive continuous factor. Its pullback is the squared
modulus of an analytic unit, even over intersections of branches. -/
theorem exists_ramificationDensity_transition
    {z v : E} (hz : z ∈ C.U) (hv : v ∈ D.U) (he : C.proj z = D.proj v) :
    ∃ (A : E → E) (k : E → ℂ) (W : Set E) (H : Q → ℝ),
      A z = v ∧ IsLocalDiffeomorphAt K K ω A z ∧ IsOpen W ∧ z ∈ W ∧
      IsOpen (C.proj '' W) ∧ ContinuousOn H (C.proj '' W) ∧
      (∀ q ∈ C.proj '' W, 0 < H q ∧ D.ramificationDensity q = H q * C.ramificationDensity q) ∧
      ∀ a ∈ W, a ∈ C.U ∧ A a ∈ D.U ∧ C.proj a = D.proj (A a) ∧
        AnalyticAt ℂ k a ∧ k a ≠ 0 ∧ H (C.proj a) = Complex.normSq (k a) := by
  let := C.finite
  let := D.finite
  obtain ⟨A, h, ha, hA, hl⟩ := C.exists_ramification_transition D hh hp hz hv he
  let k : E → ℂ := fun a ↦ h a * (fderiv ℂ A a).toLinearMap.det
  obtain ⟨hk, hn, -⟩ := analyticAt_mul_det_fderiv_localDDC hA
    hl.self_of_nhds.2.2.2.1 hl.self_of_nhds.2.2.2.2.1
  obtain ⟨W, hW, ho, hw'⟩ := mem_nhds_iff.mp
    (hl.and (hk.eventually_analyticAt.and (hk.continuousAt.eventually_ne hn)))
  have hu : W ⊆ (C.U : Set (Fin (m + 2 - 1) → ℂ)) := fun _ hw ↦ (hW hw).1.1
  have hc : ContinuousOn k W := fun _ hw ↦ (hW hw).2.1.continuousAt.continuousWithinAt
  have hm (a) (ha : a ∈ W) :
      D.ramificationDensity (C.proj a) = Complex.normSq (k a) * C.ramificationDensity (C.proj a) := by
    obtain ⟨hc, hd, hπ, -, -, -, -, he, -⟩ := (hW ha).1
    rw [C.ramificationDensity_proj hh hp hc, hπ, D.ramificationDensity_proj hh hp hd]
    exact he
  obtain ⟨H, hH, hproj⟩ := C.exists_continuousOn_factor_proj ho hu
    (Complex.continuous_normSq.comp_continuousOn hc) hm
    (hu.trans (C.subset_closure_ramificationDensity_proj_ne_zero hh hp))
  refine ⟨A, k, W, H, ha, hA, ho, hw', ?_, hH, ?_, ?_⟩
  · have hmap : IsOpenMap (W.domRestrict C.proj) :=
      C.isOpenMap_proj.comp (ho.isOpenMap_inclusion hu)
    rw [← Set.range_domRestrict]
    exact hmap.isOpen_range
  · rintro _ ⟨a, ha', rfl⟩
    rw [hproj a ha']
    exact ⟨lt_of_le_of_ne (Complex.normSq_nonneg _)
      (Ne.symm (Complex.normSq_eq_zero.not.mpr (hW ha').2.2)), hm a ha'⟩
  · intro a ha'
    obtain ⟨⟨hc, hd, hπ, -⟩, hk', hn'⟩ := hW ha'
    exact ⟨hc, hd, hπ, hk', hn', hproj a ha'⟩

/-- The logarithms of the two densities, lifted by the same projection,
give the same directional weak complex Hessian. The neighborhood is chosen
before the test function and the directions. -/
theorem exists_integral_log_ramificationDensity_eq
    {z : E} (hz : z ∈ C.U) (hd : C.proj z ∈ D.V) :
    ∃ W : Set E, IsOpen W ∧ z ∈ W ∧ W ⊆ (C.U : Set (Fin (m + 2 - 1) → ℂ)) ∧ MapsTo C.proj W D.V ∧
      ∀ φ : E → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ W →
      ∀ v r : E,
        Integrable (fun a ↦ Real.log (C.ramificationDensity (C.proj a)) * localDDC φ a ![v,r]) ∧
        Integrable (fun a ↦ Real.log (D.ramificationDensity (C.proj a)) * localDDC φ a ![v,r]) ∧
        (∫ a, Real.log (D.ramificationDensity (C.proj a)) * localDDC φ a ![v,r]) =
          ∫ a, Real.log (C.ramificationDensity (C.proj a)) * localDDC φ a ![v,r] := by
  rw [← D.image_proj] at hd
  obtain ⟨b, hb, he⟩ := hd
  obtain ⟨A, k, W, H, -, -, ho, hw', -, -, hmul, hl⟩ :=
    C.exists_ramificationDensity_transition D hh hp hz hb he.symm
  have hu : W ⊆ (C.U : Set (Fin (m + 2 - 1) → ℂ)) := fun _ ha ↦ (hl _ ha).1
  refine ⟨W, ho, hw', hu, ?_, ?_⟩
  · intro a ha
    rw [(hl a ha).2.2.1, ← D.image_proj]
    exact mem_image_of_mem D.proj (hl a ha).2.1
  intro φ hφ hc hs v r
  let := C.finite
  let B := ramificationCoordinates C.ρ C.injective
  have hi := (C.integral_log_ramificationDensity_proj_mul_localDDC hh hp hφ hc
    (hs.trans hu) v r).1
  refine ⟨hi, integral_mul_localDDC_eq_of_ae_log_normSq (k := k) hφ hc ?_ ?_ v r hi⟩
  · intro a ha
    exact ⟨(hl a (hs ha)).2.2.2.1, (hl a (hs ha)).2.2.2.2.1⟩
  · filter_upwards [ae_ramificationProduct_ne_zero C.ρ B] with a hn
    intro ha
    have hne : C.ramificationDensity (C.proj a) ≠ 0 := by
      intro h
      exact hn ((ramificationProduct_eq_zero_iff C.ρ B a).mpr
        ((C.ramificationDensity_proj_eq_zero_iff hh hp (hu (hs ha))).mp h))
    obtain ⟨hpos, heq⟩ := hmul _ (mem_image_of_mem C.proj (hs ha))
    rw [heq, Real.log_mul hpos.ne' hne, (hl a (hs ha)).2.2.2.2.2, add_comm]

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
