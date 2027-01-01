module

public import LeanGeometry.Bridges.Kahler.WeakComplexHessianForm
public import LeanGeometry.Bridges.Kahler.ShrinkerCircleRamificationRatio

/-! # Testing both logarithmic densities on one cover of the overlap -/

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
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

variable [T2Space X]
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 2) → ℂ) 𝓘(ℂ, Fin (m + 2) → ℂ) ω
      (fun y : X ↦ g • y))
    (hp : ∀ (g : Circle) (q : Chart (m + 2) X) b, b ∈ q.val.target →
      ∀ v p, pullbackPairing w (fun y : X ↦ g • y) q b v p = w.val q b ![v, p])

open TopologicalSpace
open scoped Distributions

/-- The whole inverse image of the overlap in the first chart. -/
@[expose] noncomputable def liftedOverlap : Opens E :=
  ⟨(C.U : Set (Fin (m + 2 - 1) → ℂ)) ∩ C.proj ⁻¹' D.V,
    C.continuousOn_proj.isOpen_inter_preimage C.isOpen_U D.isOpen_V⟩

include hh hp

/-- The complex Hessians of the two logarithmic densities agree on every
test form after lifting both potentials to the first chart. -/
theorem integral_log_ramificationDensity_smul_testDDC_eq {k : ℕ}
    (η : 𝓓(C.liftedOverlap D, E [⋀^Fin k]→L[ℝ] ℂ)) (v : Fin (k + 2) → E) :
    let T := fun z ↦ testDDC (C.liftedOverlap D) k η z v
    Integrable (fun z ↦ Real.log (C.ramificationDensity (C.proj z)) • T z) ∧
    Integrable (fun z ↦ Real.log (D.ramificationDensity (C.proj z)) • T z) ∧
    (∫ z, Real.log (D.ramificationDensity (C.proj z)) • T z) =
      ∫ z, Real.log (C.ramificationDensity (C.proj z)) • T z := by
  refine integral_smul_testDDC_eq (Ω := C.liftedOverlap D)
    (f := fun z ↦ Real.log (C.ramificationDensity (C.proj z)))
    (g := fun z ↦ Real.log (D.ramificationDensity (C.proj z))) ?_ η v
  intro φ
  exact C.integral_log_ramificationDensity_eq_on_overlap D hh hp
    (φ.contDiff.of_le (by simp)) φ.hasCompactSupport
    (fun _ hz ↦ (φ.tsupport_subset hz).1) (fun _ hz ↦ (φ.tsupport_subset hz).2)

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
