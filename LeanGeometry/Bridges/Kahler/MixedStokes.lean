module

public import LeanGeometry.Bridges.Kahler.MixedDiagonal
import LeanGeometry.Bridges.Kahler.MixedPolarization
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.GroupTheory.Perm.Fin
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-! # Symmetry of mixed integration by parts on the smooth locus

Polarize the scalar integration by parts identity only in the remaining
slots. The repeated background is always positive. For semidefinite
factors subtract the reference metric in each slot after polarization.
The last localization permits the second potential to be unbounded.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Matrix MeasureTheory Filter Equiv
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ComplexOrder

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (n + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms (n + 1) X)}
local notation "V" => (Fin (n + 1) → ℂ)
local notation "J" => realEuclideanModel (n + 1)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
local notation "μ(" a "," h ")" =>
  riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive a h)

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

private noncomputable def testIntegral (hw : IsPositiveForm w) (t p : FunR)
    (ht : HasCompactSupport t) : (Fin n → ↥(closedForms (n + 1) X)) →ₘₗ[ℝ] ℝ where
  toFun B := ∫ x, t x * ((mixedDensity w).curryLeft (ddC _ X p)) B x ∂μ(w,hw)
  map_update_add' B i a b := by
    have : IsFiniteMeasureOnCompacts μ(w,hw) := riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
    rw [MultilinearMap.map_update_add]
    simp only [Pi.add_apply, mul_add]
    exact integral_add
      (hw.integrable_mul_mixedDensity_ddC (Function.update B i a) t p (.inl ht))
      (hw.integrable_mul_mixedDensity_ddC (Function.update B i b) t p (.inl ht))
  map_update_smul' B i c a := by
    rw [MultilinearMap.map_update_smul]
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    exact mul_left_comm _ _ _

private theorem testIntegral_perm (hw : IsPositiveForm w) (t p : FunR)
    (ht : HasCompactSupport t) (B : Fin n → ↥(closedForms (n + 1) X))
    (σ : Perm (Fin n)) : hw.testIntegral t p ht (B ∘ σ) = hw.testIntegral t p ht B := by
  let A : Fin (n + 1) → ↥(closedForms (n + 1) X) := Fin.cons (ddC _ X p) B
  have he : (Fin.cons (ddC _ X p) (B ∘ σ) : Fin (n + 1) → ↥(closedForms (n + 1) X)) =
      A ∘ Perm.decomposeFin.symm (0, σ) := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [A]
  change (∫ x, t x * mixedDensity w (Fin.cons (ddC _ X p) (B ∘ σ)) x ∂μ(w,hw)) = _
  rw [he, mixedDensity_perm]
  rfl

private theorem compact_mixed (hw : IsPositiveForm w)
    (B : Fin n → ↥(closedForms (n + 1) X))
    (hB : ∀ i (e : Chart (n + 1) X) z, z ∈ e.val.target → (metricMatrix (B i) e z).PosSemidef)
    (t p : FunR) (ht : HasCompactSupport t) (hp : HasCompactSupport p) :
    hw.testIntegral t p ht B = hw.testIntegral p t hp B := by
  let F := hw.testIntegral t p ht - hw.testIntegral p t hp
  suffices F B = 0 from sub_eq_zero.mp this
  refine eq_zero_of_diagonal_translate IsPositiveForm ?_ F ?_ ?_ hw B ?_
  · exact fun a b ha hb e z hz v hv ↦ add_pos (ha e z hz v hv) (hb e z hz v hv)
  · intro A σ
    simp only [F, _root_.sub_apply, hw.testIntegral_perm]
  · intro b hb
    exact sub_eq_zero.mpr (hw.integral_mixedDensity_diagonal hb t p ht hp)
  intro i e z hz
  apply (positive_iff_posDef (metricMatrix_isHermitian (w + B i) e hz)
    (metricMatrix_eval (w + B i) e hz)).mpr
  rw [metricMatrix_add]
  exact (hw.posDef e hz).add_posSemidef (hB i e z hz)

/-- Mixed weak integration by parts for the Riemannian measure on a
possibly noncompact smooth locus. Only the first test has to have compact
support. The remaining closed forms may be degenerate. -/
theorem integral_mixedDensity_ddC_comm (hw : IsPositiveForm w)
    (B : Fin n → ↥(closedForms (n + 1) X))
    (hB : ∀ i (e : Chart (n + 1) X) z, z ∈ e.val.target → (metricMatrix (B i) e z).PosSemidef)
    (t p : FunR) (ht : HasCompactSupport t) :
    (∫ x, t x * mixedDensity w (Fin.cons (ddC _ X p) B) x ∂μ(w,hw)) =
      ∫ x, p x * mixedDensity w (Fin.cons (ddC _ X t) B) x ∂μ(w,hw) := by
  obtain ⟨q, hq, he⟩ := exists_compact_representative p ht.isCompact
  refine Eq.trans ?_ ((hw.compact_mixed B hB t q ht hq).trans ?_)
  · change _ = ∫ x, t x * mixedDensity w (Fin.cons (ddC _ X q) B) x ∂μ(w,hw)
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ tsupport t
    · rw [mixedDensity_ddC_congr B w (he x hx)]
    rw [show t x = 0 from (notMem_tsupport_iff_eventuallyEq.mp hx).self_of_nhds, zero_mul, zero_mul]
  · change (∫ x, q x * mixedDensity w (Fin.cons (ddC _ X t) B) x ∂μ(w,hw)) = _
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ tsupport t
    · rw [(he x hx).self_of_nhds]
    rw [mixedDensity_ddC_eq_zero B w t hx, mul_zero, mul_zero]

end LeanGeometry.Kahler.IsPositiveForm
