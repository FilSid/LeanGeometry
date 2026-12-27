module

public import LeanGeometry.Bridges.Kahler.Gradient
import Mathlib.Tactic.Ring

/-! # Self-adjointness of the complex Laplacian -/

public section
namespace KAWA
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w₀ χ a b : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯
local notation "J" => realEuclideanModel n
local notation "μ(" h ")" => riemannianVolumeMeasure J X (realMetric h)

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- Green's second identity for the complex Laplacian in the KAWA convention. -/
theorem integral_mul_complexLaplacian_comm (ha : IsKahler a) (f g : FunR) :
    (∫ x, f x * complexLaplacian ha g x ∂μ(ha)) =
      ∫ x, g x * complexLaplacian ha f x ∂μ(ha) := by
  let : IsFiniteMeasure μ(ha) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  let W (u v : FunR) := sectionSmul (I := J) (smoothRealModelEquiv u)
    (smoothRealModelEquiv u).contMDiff (gradG (I := J) (realMetric ha) (smoothRealModelEquiv v))
  let D (u v : FunR) := Local.Formula.divergenceG (I := J) (realMetric ha) (W u v)
  have hc (u v : FunR) : Integrable (D u v) μ(ha) :=
    (Local.divergence_g_contMDiff (realMetric ha) (W u v)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi (u v : FunR) : (∫ x, D u v x ∂μ(ha)) = 0 :=
    Global.integral_divergence_eq_zero_of_compact (realMetric ha) (W u v)
  have ht (u v : FunR) : Integrable (fun x ↦ u x * complexLaplacian ha v x) μ(ha) :=
    (u.contMDiff.continuous.mul (complexLaplacian ha v).contMDiff.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he (x : X) : D f g x - D g f x =
      2 * (f x * complexLaplacian ha g x - g x * complexLaplacian ha f x) := by
    unfold D W
    rw [Global.divergence_g_smoothSmul,Global.divergence_g_smoothSmul,
      divergenceG_gradG_eq_twice_complexLaplacian,divergenceG_gradG_eq_twice_complexLaplacian,
      tangentSectionAction_eq_inner_grad_g (realMetric ha) (smoothRealModelEquiv f),
      tangentSectionAction_eq_inner_grad_g (realMetric ha) (smoothRealModelEquiv g),
      inner_grad_g_symm (realMetric ha) (smoothRealModelEquiv g) (smoothRealModelEquiv f)]
    change f x * _ + _ - (g x * _ + _) = _
    ring
  have h : (∫ x, D f g x - D g f x ∂μ(ha)) = 0 := by
    rw [integral_sub (hc _ _) (hc _ _),hi,hi,sub_zero]
  simp_rw [he] at h
  rw [integral_const_mul,integral_sub (ht _ _) (ht _ _)] at h
  exact sub_eq_zero.mp (eq_zero_of_ne_zero_of_mul_left_eq_zero two_ne_zero h)

end KAWA
