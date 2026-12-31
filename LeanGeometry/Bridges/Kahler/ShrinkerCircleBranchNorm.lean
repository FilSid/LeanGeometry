module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranch
public import LeanGeometry.Geometry.Complex.ReflectionInvariant
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Squared normal coordinates on the ordinary orbit chart

Each reflecting hyperplane has a continuous squared normal coordinate on the
entire chart. Its zero locus is the branch. Its logarithm pulls back to the
hyperplane logarithm in the uniformizer.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open Filter Set MulAction KAWA
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    (hw : IsPositiveForm w) (u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯)
    (hgen : ∀ (b : X) (q : Chart n X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0)
    (t : ℝ) (x : hw.circleLevel u hgen t)

local notation "E" => (Fin (n - 1) → ℂ)
local notation "H" => (stabilizer Circle x.val)
local notation "L" => (hw.circleLevel u hgen t)
local notation "Q" => (orbitRel.Quotient Circle L)

namespace CircleQuotientChart

variable {hw u hgen t x} (C : hw.CircleQuotientChart u hgen t x)
    {D : Submodule ℂ (Fin (n - 1) → ℂ)} (B : ReflectionCoordinates C.ρ D)

local notation "σ" => (ContRepresentation.toRepresentation ℂ H E C.ρ)

/-- Squared normal coordinate on the orbit chart, extended by zero outside it. -/
@[expose] noncomputable def branchNormSq : Q → ℝ :=
  Function.extend ((C.U : Set E).domRestrict C.proj)
    (fun z : C.U ↦ Complex.normSq (B.e z.val).1) (fun _ ↦ 0)

/-- Every lift in the slice computes the same normal length. -/
theorem branchNormSq_proj (hD : letI := C.finite
    D ∈ (σ).reflectingHyperplanes) {z : E} (hz : z ∈ C.U) :
    C.branchNormSq B (C.proj z) = Complex.normSq (B.e z).1 := by
  let := C.finite
  have h : Function.FactorsThrough (fun a : C.U ↦ Complex.normSq (B.e a.val).1)
      ((C.U : Set E).domRestrict C.proj) := by
    intro a b hab
    obtain ⟨g, hg⟩ := orbitRel_apply.mp (Quotient.exact
      (show C.proj a.val = C.proj b.val from hab))
    obtain ⟨k, -, hk⟩ := (C.smul_eq_iff b.val b.property a.val a.property g).mp hg
    exact (congrArg (fun z ↦ Complex.normSq (B.e z).1) hk.symm).trans
      (B.normSq_fst_action hD k b.val)
  exact h.extend_apply (fun _ ↦ 0) ⟨z, hz⟩

theorem continuousOn_branchNormSq (hD : letI := C.finite
    D ∈ (σ).reflectingHyperplanes) : ContinuousOn (C.branchNormSq B) C.V := by
  rw [← C.image_proj]
  rintro _ ⟨z, hz, rfl⟩
  let a : (C.U : Set E) := ⟨z, hz⟩
  have he := C.isOpenMap_proj.map_nhds_eq (x := a)
    C.continuousOn_proj.domRestrict.continuousAt
  apply ContinuousAt.continuousWithinAt
  change Tendsto _ (𝓝 (((C.U : Set E).domRestrict C.proj) a)) _
  rw [← he, tendsto_map'_iff]
  have hc : Continuous (C.branchNormSq B ∘ (C.U : Set E).domRestrict C.proj) := by
    rw [show C.branchNormSq B ∘ (C.U : Set E).domRestrict C.proj =
        fun b ↦ Complex.normSq (B.e b.val).1 from
      funext fun b ↦ C.branchNormSq_proj B hD b.property]
    exact Complex.continuous_normSq.comp (B.e.continuous.fst.comp continuous_subtype_val)
  exact hc.continuousAt

theorem branchNormSq_eq_zero_iff (hD : letI := C.finite
    D ∈ (σ).reflectingHyperplanes) {q : Q} (hq : q ∈ C.V) :
    C.branchNormSq B q = 0 ↔ q ∈ C.branch D := by
  constructor
  · rw [← C.image_proj] at hq
    obtain ⟨z, hz, rfl⟩ := hq
    rw [C.branchNormSq_proj B hD hz, Complex.normSq_eq_zero, B.fst_eq_zero_iff]
    exact fun hd ↦ ⟨z, ⟨hz, hd⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hd⟩, rfl⟩
    rw [C.branchNormSq_proj B hD hz, Complex.normSq_eq_zero, B.fst_eq_zero_iff]
    exact hd

theorem continuousOn_log_branchNormSq (hD : letI := C.finite
    D ∈ (σ).reflectingHyperplanes) :
    ContinuousOn (fun q ↦ Real.log (C.branchNormSq B q)) (C.V \ C.branch D) :=
  ((C.continuousOn_branchNormSq B hD).mono sdiff_subset).log
    fun _ hq ↦ mt (C.branchNormSq_eq_zero_iff B hD hq.1).mp hq.2

end CircleQuotientChart
end LeanGeometry.Kahler.IsPositiveForm
