module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleCompactLift
public import LeanGeometry.Analysis.SmoothFormPullback
public import LeanGeometry.Analysis.TestFunctionExtension
public import LeanGeometry.Bridges.Kahler.ShrinkerCircleSmoothOrbitFunction
public import LeanGeometry.Bridges.Kahler.ShrinkerCircleRamificationChange
public import LeanGeometry.Bridges.Kahler.ShrinkerCirclePullbackSupport
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! # Lifting compactly supported tests to both circle quotient charts -/

public section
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

/-- Vanishing of the pullback outside the inverse image of a compact set
suffices for a test form, even if the ambient form is nowhere zero. -/
theorem exists_testForm_comp_proj_of_pullback_eq_zero {k : ℕ} (R : Y → Y [⋀^Fin k]→L[ℝ] ℂ)
    (hP : ContDiffOn ℝ ∞ (P ∘ C.proj) (C.liftedOverlap D : Set E))
    (hR : ∀ b ∈ C.V ∩ D.V, ContDiffAt ℝ ∞ R (P b))
    {K : Set Q} (hK : IsCompact K) (hV : K ⊆ C.V ∩ D.V)
    (hzero : ∀ z ∈ C.liftedOverlap D, C.proj z ∉ K →
      (R (P (C.proj z))).compContinuousLinearMap (fderiv ℝ (P ∘ C.proj) z) = 0) :
    ∃ θ : 𝓓(C.liftedOverlap D, E [⋀^Fin k]→L[ℝ] ℂ),
      (∀ z ∈ C.liftedOverlap D, θ z =
        (R (P (C.proj z))).compContinuousLinearMap (fderiv ℝ (P ∘ C.proj) z)) ∧
      tsupport θ ⊆ (C.U : Set (Fin (m + 2 - 1) → ℂ)) ∩ C.proj ⁻¹' K := by
  have hc := C.isCompact_inter_preimage_proj hK (hV.trans inter_subset_left)
  refine exists_testFunction_of_contDiffOn (U := C.liftedOverlap D) (f := fun z ↦
    (R (P (C.proj z))).compContinuousLinearMap (fderiv ℝ (P ∘ C.proj) z)) hc
    (fun _ h ↦ ⟨h.1, (hV h.2).2⟩) ?_ ?_
  · refine contDiffOn_formPullback (R := R) (C.liftedOverlap D).isOpen hP ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hR _ ⟨C.image_proj ▸ mem_image_of_mem _ hz.1, hz.2⟩
  exact fun z hz hn ↦ hzero z hz (fun h ↦ hn ⟨hz.1, h⟩)

/-- Pull an ambient form back to the full lifted overlap. Compact support
downstairs suffices even when the projection ramifies. -/
theorem exists_testForm_comp_proj {k : ℕ} (R : Y → Y [⋀^Fin k]→L[ℝ] ℂ)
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

/-- Compact support of the pullback on just one lift suffices for both tests and both comparisons. -/
theorem exists_testForms_ramification_eq_of_pullback_eq_zero [T2Space X]
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 2) → ℂ) 𝓘(ℂ, Fin (m + 2) → ℂ) ω
      (fun y : X ↦ g • y))
    (hp : ∀ (g : Circle) (q : Chart (m + 2) X) b, b ∈ q.val.target →
      ∀ u v, pullbackPairing w (fun y : X ↦ g • y) q b u v = w.val q b ![u, v])
    (R : Y → Y [⋀^Fin (m + m)]→L[ℝ] ℂ)
    (hP : ContDiffOn ℝ ∞ (P ∘ C.proj) (C.liftedOverlap D : Set E))
    (hR : ∀ b ∈ C.V ∩ D.V, ContDiffAt ℝ ∞ R (P b))
    {K : Set Q} (hK : IsCompact K) (hV : K ⊆ C.V ∩ D.V)
    (hzero : ∀ z ∈ C.liftedOverlap D, C.proj z ∉ K →
      (R (P (C.proj z))).compContinuousLinearMap (fderiv ℝ (P ∘ C.proj) z) = 0) :
    ∃ (θ : 𝓓(C.liftedOverlap D, E [⋀^Fin (m + m)]→L[ℝ] ℂ))
      (η : 𝓓(D.liftedOverlap C, E [⋀^Fin (m + m)]→L[ℝ] ℂ)),
    (∀ z ∈ C.liftedOverlap D, θ z =
      (R (P (C.proj z))).compContinuousLinearMap (fderiv ℝ (P ∘ C.proj) z)) ∧
    (∀ z ∈ D.liftedOverlap C, η z =
      (R (P (D.proj z))).compContinuousLinearMap (fderiv ℝ (P ∘ D.proj) z)) ∧
    tsupport θ ⊆ (C.U : Set (Fin (m + 2 - 1) → ℂ)) ∩ C.proj ⁻¹' K ∧
    tsupport η ⊆ (D.U : Set (Fin (m + 2 - 1) → ℂ)) ∩ D.proj ⁻¹' K ∧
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
  have hQ := C.contDiffOn_comp_proj_liftedOverlap D hh hP
  obtain ⟨θ, hθ, hθK⟩ := C.exists_testForm_comp_proj_of_pullback_eq_zero D P R hP hR hK hV hzero
  obtain ⟨η, hη, hηK⟩ := D.exists_testForm_comp_proj_of_pullback_eq_zero C P R hQ
    (fun b hb ↦ hR b ⟨hb.2, hb.1⟩) hK (fun _ h ↦ ⟨(hV h).2, (hV h).1⟩)
    (C.pullback_eq_zero_of_comp_proj D hh P R hP hzero)
  have hC : ∀ z ∈ C.liftedOverlap D, DifferentiableAt ℝ (P ∘ C.proj) z :=
    fun _ h ↦ (hP.contDiffAt ((C.liftedOverlap D).isOpen.mem_nhds h)).differentiableAt (by simp)
  have hD : ∀ z ∈ D.liftedOverlap C, DifferentiableAt ℝ (P ∘ D.proj) z :=
    fun _ h ↦ (hQ.contDiffAt ((D.liftedOverlap C).isOpen.mem_nhds h)).differentiableAt (by simp)
  have h₁ := C.testForm_pullback_action D P R hC hθ
  have h₂ := D.testForm_pullback_action C P R hD hη
  have ht : ∀ (A : E → E) (z : E), z ∈ C.liftedOverlap D → A z ∈ D.liftedOverlap C →
      IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω A z → (∀ᶠ y in 𝓝 z, C.proj y = D.proj (A y)) →
      θ z = (η (A z)).compContinuousLinearMap (fderiv ℝ A z) := by
    intro A z hz ha hd he
    have hd' : ContDiffAt ℂ 2 A z := hd.contMDiffAt.contDiffAt.of_le (by simp)
    exact C.testForm_pullback_transition D P R hD hθ hη hz ha
      ((hd'.restrict_scalars ℝ).differentiableAt two_ne_zero) he
  exact ⟨θ, η, hθ, hη, hθK, hηK,
    fun v ↦ C.inv_card_smul_integral_pairedWedge_reducedRicci_eq D hh hp h₁ h₂ ht v,
    C.inv_card_smul_sum_integral_ramification_eq D hh hp h₁ h₂ ht⟩

/-- A single smooth lift of the coordinate map and compact support of the
test downstairs give both lifted tests and both normalized equalities. -/
theorem exists_testForms_ramification_eq [T2Space X]
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 2) → ℂ) 𝓘(ℂ, Fin (m + 2) → ℂ) ω
      (fun y : X ↦ g • y))
    (hp : ∀ (g : Circle) (q : Chart (m + 2) X) b, b ∈ q.val.target →
      ∀ u v, pullbackPairing w (fun y : X ↦ g • y) q b u v = w.val q b ![u, v])
    (R : Y → Y [⋀^Fin (m + m)]→L[ℝ] ℂ)
    (hP : ContDiffOn ℝ ∞ (P ∘ C.proj) (C.liftedOverlap D : Set E))
    (hR : ∀ b ∈ C.V ∩ D.V, ContDiffAt ℝ ∞ R (P b))
    {K : Set Q} (hK : IsCompact K) (hV : K ⊆ C.V ∩ D.V)
    (hzero : ∀ b ∈ C.V ∩ D.V, b ∉ K → R (P b) = 0) :
    ∃ (θ : 𝓓(C.liftedOverlap D, E [⋀^Fin (m + m)]→L[ℝ] ℂ))
      (η : 𝓓(D.liftedOverlap C, E [⋀^Fin (m + m)]→L[ℝ] ℂ)),
    (∀ z ∈ C.liftedOverlap D, θ z =
      (R (P (C.proj z))).compContinuousLinearMap (fderiv ℝ (P ∘ C.proj) z)) ∧
    (∀ z ∈ D.liftedOverlap C, η z =
      (R (P (D.proj z))).compContinuousLinearMap (fderiv ℝ (P ∘ D.proj) z)) ∧
    tsupport θ ⊆ (C.U : Set (Fin (m + 2 - 1) → ℂ)) ∩ C.proj ⁻¹' K ∧
    tsupport η ⊆ (D.U : Set (Fin (m + 2 - 1) → ℂ)) ∩ D.proj ⁻¹' K ∧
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
  refine C.exists_testForms_ramification_eq_of_pullback_eq_zero D P hh hp R hP hR hK hV ?_
  intro z hz hn
  have hq : C.proj z ∈ C.V := C.image_proj ▸ mem_image_of_mem _ hz.1
  rw [hzero _ ⟨hq, hz.2⟩ hn]
  rfl

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
