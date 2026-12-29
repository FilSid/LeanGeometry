module

public import LeanGeometry.Geometry.Kahler.RotatedGradientTrajectory
public import LeanGeometry.Geometry.Kahler.SubmersionRegular
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! # Imaginary weight flow of homogeneous coordinates

For a holomorphic map, rotating the gradient by i multiplies its
coordinate weights by i. Equivariance then transfers invariance of a
measure to the target, including its restriction to an invariant locus.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Function Set Complex MeasureTheory IsManifold
open scoped ContDiff Manifold

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X] {w : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯

/-- A holomorphic coordinate of gradient weight c has weight ic under
the rotated gradient. The corresponding time maps are equivariant. -/
theorem IsPositiveForm.diagonalFlow_equivariant_of_rotated_gradient
    (hw : IsPositiveForm w) {f : FunR} {Z : X → V(d)} (Φ : Flow ℝ X)
    (hγ : ∀ x, hw.IsRotatedGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hh : ContMDiff I(n) I(d) ω Z) (c : Fin d → ℂ)
    (hwgt : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ i,
      fderiv ℂ (Z ∘ e.val.symm) z (hw.chartGradient f e z) i = c i * Z (e.val.symm z) i) :
    ∀ t x, Z (Φ t x) = diagonalFlow (fun i ↦ I * c i) t (Z x) := by
  apply diagonalFlow_equivariant Φ (fun i ↦ I * c i)
  intro x i
  let e := achart V(n) x
  have hx : Φ 0 x ∈ e.val.source := by rw [Φ.map_zero_apply]; exact mem_chart_source _ _
  have hz := e.val.map_source hx
  have he := subset_maximalAtlas (I := I(n)) (n := ω) e.property
  have hc : ContDiffAt ℂ ω (Z ∘ e.val.symm) (e.val (Φ 0 x)) :=
    contMDiffAt_iff_contDiffAt.mp ((hh _).comp _ (contMDiffAt_symm_of_mem_maximalAtlas he hz))
  have h := ((hc.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
    0 ((hγ x 0 trivial).2 e hx)
  have hwt := hwgt e _ hz i
  rw [e.val.left_inv hx, Φ.map_zero_apply] at hwt
  simp only [Φ.map_zero_apply, ContinuousLinearMap.coe_restrictScalars'] at h
  have hi := hasDerivAt_pi.mp h i
  rw [map_smul, Pi.smul_apply, hwt, smul_eq_mul, ← mul_assoc] at hi
  apply hi.congr_of_eventuallyEq
  filter_upwards [(hγ x 0 trivial).1.eventually (e.val.open_source.eventually_mem hx)]
    with t ht
  exact congrArg (fun y ↦ Z y i) (e.val.left_inv ht).symm

/-- The pushforward of any rotated-gradient invariant measure is
invariant under the diagonal flow with the imaginary weights. -/
theorem IsPositiveForm.measurePreserving_diagonalFlow_map_of_rotated_gradient
    [MeasurableSpace X] [BorelSpace X] (hw : IsPositiveForm w) {f : FunR} {Z : X → V(d)}
    (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsRotatedGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hh : ContMDiff I(n) I(d) ω Z) (c : Fin d → ℂ)
    (hwgt : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ i,
      fderiv ℂ (Z ∘ e.val.symm) z (hw.chartGradient f e z) i = c i * Z (e.val.symm z) i)
    (μ : Measure X) (hμ : ∀ t, MeasurePreserving (Φ t) μ μ) (t : ℝ) :
    MeasurePreserving (diagonalFlow (fun i ↦ I * c i) t) (μ.map Z) (μ.map Z) :=
  (show MeasurePreserving Z μ (μ.map Z) from ⟨hh.continuous.measurable,rfl⟩).of_semiconj
    (hμ t) (hw.diagonalFlow_equivariant_of_rotated_gradient Φ hγ hh c hwgt t)
    ((diagonalFlow (fun i ↦ I * c i)).continuous_toFun t).measurable

/-- Invariance under an entire flow passes to the restriction to a
measurable invariant set. -/
theorem measurePreserving_flow_restrict_of_isInvariant {Y : Type*} [TopologicalSpace Y]
    [MeasurableSpace Y] (Ψ : Flow ℝ Y) (μ : Measure Y)
    (hμ : ∀ t, MeasurePreserving (Ψ t) μ μ)
    {S : Set Y} (hS : MeasurableSet S) (hinv : IsInvariant Ψ S) (t : ℝ) :
    MeasurePreserving (Ψ t) (μ.restrict S) (μ.restrict S) := by
  have hpre : Ψ t ⁻¹' S = S := by
    ext y
    refine ⟨fun hy ↦ ?_, fun hy ↦ hinv t hy⟩
    have h := hinv (-t) (show Ψ t y ∈ S from hy)
    rwa [← Ψ.map_add, neg_add_cancel, Ψ.map_zero_apply] at h
  simpa only [hpre] using (hμ t).restrict_preimage hS

end LeanGeometry.Kahler
