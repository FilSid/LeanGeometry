module

public import LeanGeometry.Bridges.Kahler.DirectImageScore
public import LeanGeometry.Bridges.Kahler.DirectImageLogMass
import LeanGeometry.Bridges.Kahler.FiberVarianceStokes

/-! # Semipositivity for the mass of a family of anticanonical metrics

For a compact connected Kähler fiber and a holomorphically trivialized
family, the direct image of the relative canonical bundle tensored with
the anticanonical bundle of the total space has rank one. Its local frame
has squared norm the integral of the density on the fiber.

The logarithmic Hessian identity and the sharp weighted fiber variance
estimate give semipositivity in all base directions. The density need not
come from the auxiliary fiber metric. No soliton equation is used.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Complex Filter Set MeasureTheory Function
open scoped Manifold ContDiff Topology

local notation "V(" m ")" => (Fin m → ℂ)
variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(r) X]
    [IsManifold 𝓘(ℂ, V(r)) ω X] [T2Space X] [CompactSpace X] [PreconnectedSpace X]
    [Nonempty X] {w : ↥(closedForms r X)} {U : Set V(d)} {y : V(d)} {C : ℝ}

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- Semipositivity at a base point requires the curvature hypothesis only
along the fiber over that point. A positive constant multiplying the
squared frame norm has no effect on the Chern curvature. -/
theorem directImageMass_curvature_nonneg (hw : IsPositiveForm w)
    (P : V(n) ≃L[ℂ] (V(d) × V(r))) (Ω : V(d) → PositiveVolume r X)
    (hU : IsOpen U) (hy : y ∈ U)
    (hs : ∀ t ∈ U, ∀ (e : Chart r X) z, z ∈ e.val.target →
      ContDiffAt ℝ ∞ (fun p : V(d) × V(r) ↦ Real.log ((Ω p.1).density e p.2)) (t,z))
    (hn : ∀ (e : Chart r X) z, z ∈ e.val.target →
      let g := fun p : V(n) ↦ Real.log ((Ω (P p).1).density e (P p).2)
      ∀ u, 0 ≤ -(localDDC g (P.symm (y,z)) ![u,I • u]))
    (hC : 0 < C) (v : V(d)) :
    let m := fun t ↦ C * (hw.measureOfVolume (Ω t)).real univ
    0 ≤ -(localDDC (Real.log ∘ m) y ![v,I • v]) := by
  intro m
  let μ := hw.measureOfVolume (Ω y)
  let : IsFiniteMeasure μ := hw.measureOfVolume_finite _
  let : μ.IsOpenPosMeasure := hw.measureOfVolume_isOpenPosMeasure _
  let f := fun t x ↦ volumeLogRatio (Ω t) (Ω y) x
  let M := fun t ↦ ∫ x, Real.exp (f t x) ∂μ
  have hf : IsSmoothFamilyOn V(r) f U := isSmoothFamilyOn_volumeLogRatio Ω (Ω y) hs
  have hz (x : X) : f y x = 0 := by
    change logDensityDiff (Ω y) (Ω y) x = 0
    exact sub_self _
  have hv := hw.variance_le_log_density_curvature P Ω hU hy hs hn v
  have hid := hf.localDDC_log_integral_exp μ hU hy hz v
  dsimp only at hv hid
  rw [hid, add_le_iff_nonpos_right] at hv
  have hm : 0 < μ.real univ := measureReal_univ_pos
  have he : Real.log ∘ m = fun t ↦ Real.log C + (Real.log ∘ M) t := by
    funext t
    simp only [comp_apply, m]
    rw [Real.log_mul hC.ne' (hw.measureOfVolume_real_univ_pos _).ne',
      hw.measureOfVolume_real_univ_eq_integral (Ω t) (Ω y)]
  rw [he, localDDC_const_add, neg_nonneg]
  exact le_of_not_gt fun h ↦ (not_lt_of_ge hv) (mul_pos hm (div_pos h zero_lt_two))

/-- Smooth positive squared frame norm and semipositive curvature on the
entire base domain. Here the full log density is given in the coordinates
of a fixed complex-linear splitting. -/
theorem directImageMass_curvature (hw : IsPositiveForm w)
    (P : V(n) ≃L[ℂ] (V(d) × V(r))) (Ω : V(d) → PositiveVolume r X)
    (hU : IsOpen U)
    (h : ∀ (e : Chart r X) p, (P p).1 ∈ U → (P p).2 ∈ e.val.target →
      let g := fun q : V(n) ↦ Real.log ((Ω (P q).1).density e (P q).2)
      ContDiffAt ℝ ∞ g p ∧ ∀ u, 0 ≤ -(localDDC g p ![u,I • u]))
    (hC : 0 < C) :
    let m := fun t ↦ C * (hw.measureOfVolume (Ω t)).real univ
    ContDiffOn ℝ ∞ m U ∧ ∀ t ∈ U, 0 < m t ∧
      ∀ v, 0 ≤ -(localDDC (Real.log ∘ m) t ![v,I • v]) := by
  intro m
  have hs (t : V(d)) (ht : t ∈ U) (e : Chart r X) (z : V(r)) (hz : z ∈ e.val.target) :
      ContDiffAt ℝ ∞ (fun p : V(d) × V(r) ↦ Real.log ((Ω p.1).density e p.2)) (t,z) := by
    have hp := h e (P.symm (t,z)) (by rw [P.apply_symm_apply]; exact ht)
      (by rw [P.apply_symm_apply]; exact hz)
    simpa only [comp_def, P.apply_symm_apply] using
      hp.1.comp (t,z) (P.symm.contDiff.contDiffAt.restrict_scalars ℝ)
  refine ⟨contDiffOn_const.mul (hw.contDiffOn_measureOfVolume_real_univ Ω hU hs), ?_⟩
  intro t ht
  refine ⟨mul_pos hC (hw.measureOfVolume_real_univ_pos _),
    hw.directImageMass_curvature_nonneg P Ω hU ht hs ?_ hC⟩
  intro e z hz
  exact (h e (P.symm (t,z)) (by rw [P.apply_symm_apply]; exact ht)
    (by rw [P.apply_symm_apply]; exact hz)).2

end LeanGeometry.Kahler.IsPositiveForm
