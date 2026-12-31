module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchModel
public import LeanGeometry.Bridges.Kahler.ShrinkerCircleReducedDeterminant
public import LeanGeometry.Geometry.Complex.ReflectionPower

/-! # Logarithmic volume on a branch chart of a circle reduction

Use the same coordinates on the two sides of the normal power. The
logarithmic singularity is expressed in the target coordinate. Subtracting
it leaves a continuous function on the ordinary quotient chart, with
smooth pullback. The change of volume formula is asserted off the branch.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart

open KAWA Set Filter Complex MulAction
open scoped ContDiff Manifold Topology ComplexOrder

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 1) → ℂ) ω X] {w : ↥(closedForms (m + 1) X)}
    [MulAction Circle X] [ContinuousSMul Circle X] {hw : IsPositiveForm w}
    {u : C^∞⟮𝓘(ℝ, Fin (m + 1) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 1) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t}
    {C : hw.CircleQuotientChart u hgen t x} {D : Submodule ℂ (Fin m → ℂ)}
    (P : C.BranchPowerChart D)

local notation "V" => (Fin m → ℂ)
local notation "r" => (Nat.card (linearFixingSubgroup C.ρ D))

/-- Coordinates on an ordinary orbit neighborhood in the original transverse space. -/
@[expose] noncomputable def coordinates :
    (C.proj '' P.U) ≃ₜ (P.B.normalPower '' P.U) :=
  P.e.trans ((P.B.e.symm.toHomeomorph.image _).trans (Homeomorph.setCongr
    (by rw [image_image]; rfl)))

theorem coordinates_proj (z : P.U) :
    (P.coordinates ⟨C.proj z.val, mem_image_of_mem _ z.property⟩).val =
      P.B.normalPower z.val :=
  congrArg P.B.e.symm (P.e_proj z)

theorem isOpen_image_normalPower : IsOpen (P.B.normalPower '' P.U) := by
  let := C.finite
  exact P.B.isOpenMap_normalPower _ P.isOpen_U

/-- The part of the log density which extends continuously over the branch.
Values outside the target of this chart are immaterial. -/
@[expose] noncomputable def logVolumeRemainder : V → ℝ :=
  Function.extend (P.U.domRestrict P.B.normalPower)
    (fun z : P.U ↦ Real.log (C.reducedMatrix z.val).det.re - Real.log ((r : ℝ) ^ 2))
    (fun _ ↦ 0)

/-- A representative of the coarse log density. The convention at the
branch only fixes values on a Lebesgue null set. -/
@[expose] noncomputable def logVolume (b : V) : ℝ :=
  P.logVolumeRemainder b - (1 - 1 / (r : ℝ)) * Real.log (normSq (P.B.e b).1)

variable [T2Space X]
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 1) → ℂ) 𝓘(ℂ, Fin (m + 1) → ℂ) ω
      fun b : X ↦ g • b)
    (hp : ∀ (g : Circle) (q : Chart (m + 1) X) b, b ∈ q.val.target →
      ∀ v p, pullbackPairing w (fun y : X ↦ g • y) q b v p = w.val q b ![v, p])

include hh hp

/-- Invariance under every sheet permutation gives one remainder on the quotient. -/
theorem logVolumeRemainder_normalPower {z : V} (hz : z ∈ P.U) :
    P.logVolumeRemainder (P.B.normalPower z) =
      Real.log (C.reducedMatrix z).det.re - Real.log ((r : ℝ) ^ 2) := by
  let := C.finite
  have h : Function.FactorsThrough
      (fun a : P.U ↦ Real.log (C.reducedMatrix a.val).det.re - Real.log ((r : ℝ) ^ 2))
      (P.U.domRestrict P.B.normalPower) := by
    intro a b hab
    obtain ⟨g, hg⟩ := (P.B.normalPower_eq_iff a.val b.val).mp hab
    dsimp only
    rw [← hg, C.det_reducedMatrix_invariant hh hp (P.subset a.property) g.val]
  exact h.extend_apply (fun _ ↦ 0) ⟨z, hz⟩

theorem contDiffAt_logVolumeRemainder_comp {z : V} (hz : z ∈ P.U) :
    ContDiffAt ℝ ∞ (P.logVolumeRemainder ∘ P.B.normalPower) z := by
  apply ((C.contDiffAt_log_det_reducedMatrix (P.subset hz)).sub
    (contDiffAt_const (c := Real.log ((r : ℝ) ^ 2)))).congr_of_eventuallyEq
  filter_upwards [P.isOpen_U.eventually_mem hz] with b hb
  exact P.logVolumeRemainder_normalPower hh hp hb

theorem continuousOn_logVolumeRemainder :
    ContinuousOn P.logVolumeRemainder (P.B.normalPower '' P.U) := by
  let := C.finite
  rintro _ ⟨z, hz, rfl⟩
  apply ContinuousAt.continuousWithinAt
  change Tendsto _ (𝓝 (P.B.normalPower z)) _
  rw [← P.B.isOpenMap_normalPower.map_nhds_eq (x := z)
    P.B.contDiff_normalPower.continuous.continuousAt, tendsto_map'_iff]
  exact (P.contDiffAt_logVolumeRemainder_comp hh hp hz).continuousAt

theorem logVolume_normalPower {z : V} (hz : z ∈ P.U) (hne : (P.B.e z).1 ≠ 0) :
    P.logVolume (P.B.normalPower z) =
      Real.log (C.reducedMatrix z).det.re -
        Real.log (normSq (fderiv ℂ P.B.normalPower z).toLinearMap.det) := by
  let := C.finite
  rw [logVolume, P.logVolumeRemainder_normalPower hh hp hz,
    P.B.log_normSq_det_fderiv_normalPower hne, sub_sub]

/-- The exponential gives the density whose Jacobian pullback is the
Hermitian determinant of the lifted reduction on the unbranched locus. -/
theorem exp_logVolume_mul_normSq_det {z : V} (hz : z ∈ P.U) (hne : (P.B.e z).1 ≠ 0) :
    Real.exp (P.logVolume (P.B.normalPower z)) *
      normSq (fderiv ℂ P.B.normalPower z).toLinearMap.det = (C.reducedMatrix z).det.re := by
  let := C.finite
  have hj : 0 < normSq (fderiv ℂ P.B.normalPower z).toLinearMap.det := by
    rw [normSq_pos, P.B.det_fderiv_normalPower]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (pow_ne_zero _ hne)
  have hd := (Complex.pos_iff.mp (C.reducedMatrix_spec (P.subset hz)).1.det_pos).1
  rw [P.logVolume_normalPower hh hp hz hne, Real.exp_sub, Real.exp_log hd, Real.exp_log hj,
    div_mul_cancel₀ _ hj.ne']

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart
