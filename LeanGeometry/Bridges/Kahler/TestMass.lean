module

public import LeanGeometry.Bridges.Kahler.ShellMass
import LeanGeometry.Geometry.Kahler.ProjectionHessian
import Mathlib.LinearAlgebra.Multilinear.Curry

/-! # Signed ambient Hessian tests

A compactly supported ambient Hessian is a difference of two
semipositive Hessians on the smooth locus. Local mass over the
ambient point for each part gives the integrability of the test.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Matrix MeasureTheory Filter Set
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ComplexOrder Topology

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

/-- Local mass for a signed ambient test without an assumption on
the sign of its Hessian or on the rank of either projection. -/
theorem integrableAtFilter_ambient_test (hw : IsPositiveForm w)
    {Y : Type*} [TopologicalSpace Y] {j : X → Y} (hj : Topology.IsInducing j) {y : Y}
    {d : ℕ} (p : Y → Fin d → ℂ) (hp : ∀ (e : Chart (n + 1) X) z, z ∈ e.val.target →
      ContDiffAt ℂ ω ((p ∘ j) ∘ e.val.symm) z)
    (u : Y → Fin n → ℂ) (hu : ∀ (e : Chart (n + 1) X) z, z ∈ e.val.target →
      ContDiffAt ℂ ω ((u ∘ j) ∘ e.val.symm) z)
    (hs : ∃ (v : Y → Fin n → ℂ) (t : ℝ), 0 < t ∧ ∀ r : Fin n → Fin 3,
      HasProjectionShell p j y (fun z i ↦ v z i + ((t : ℂ) * ![1,-1,0] (r i)) * u z i))
    (η : (Fin d → ℂ) → ℝ) (hη : ContDiff ℝ 2 η) (hc : HasCompactSupport η)
    (f : FunR) (hf : ∀ x, f x = η (p (j x))) :
    IntegrableAtFilter (mixedDensity w
      (Fin.cons (ddC _ X f) (fun i ↦ ddC _ X (smoothProjectionSq (u ∘ j) hu i))))
      (comap j (𝓝 y)) μ(w,hw) := by
  obtain ⟨C,hC,hb⟩ := exists_posSemidef_ddC_pullback (p ∘ j) hp η hη hc f hf
  let g := C • ∑ i, smoothProjectionSq (p ∘ j) hp i
  have hg : ddC _ X g = C • ∑ i, ddC _ X (smoothProjectionSq (p ∘ j) hp i) := by
    rw [show g = C • ∑ i, smoothProjectionSq (p ∘ j) hp i from rfl,map_smul,map_sum]
  have hpos (e : Chart (n + 1) X) z (hz : z ∈ e.val.target) :
      (metricMatrix (ddC _ X g) e z).PosSemidef := by
    let ev : ↥(closedForms (n + 1) X) →ₗ[ℝ] Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
      { toFun := fun b ↦ metricMatrix b e z
        map_add' := fun a b ↦ metricMatrix_add a b e z
        map_smul' := fun c b ↦ metricMatrix_smul c b e z }
    change (ev (ddC _ X g)).PosSemidef
    rw [hg,map_smul,map_sum]
    apply Matrix.PosSemidef.smul _ hC
    suffices ∀ s : Finset (Fin d),
        (∑ i ∈ s, ev (ddC _ X (smoothProjectionSq (p ∘ j) hp i))).PosSemidef from this _
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact Matrix.PosSemidef.zero
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (posSemidef_metricMatrix_ddC_sq (p ∘ j) i _
        (smoothProjectionSq_apply _ hp i) e hz ((hp e z hz).of_le (by simp))).add ih
  have hi := hw.integrableAtFilter_of_projection_shells hj p hp u hu hs g hpos
  have ha := hw.integrableAtFilter_of_projection_shells hj p hp u hu hs (f + g) (by
    rw [map_add,hg]
    exact hb)
  let B := fun i ↦ ddC _ X (smoothProjectionSq (u ∘ j) hu i)
  let M := (mixedDensity w).curryLeft
  change IntegrableAtFilter (M (ddC _ X (f + g)) B) _ _ at ha
  rw [map_add,map_add,_root_.add_apply] at ha
  have h := ha.sub hi
  change IntegrableAtFilter (M (ddC _ X f) B + M (ddC _ X g) B - M (ddC _ X g) B) _ _ at h
  rwa [add_sub_cancel_right] at h

end LeanGeometry.Kahler.IsPositiveForm
