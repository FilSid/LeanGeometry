module

public import LeanGeometry.Bridges.Kahler.ConeVolume
public import Mathlib.MeasureTheory.Measure.CompleteLattice
import LeanGeometry.Geometry.Kahler.MetricTrace

/-! # Non-pluripolar top product for potentials smooth on the regular locus

On each open superlevel set compute the determinant of the truncated
potential relative to a reference Kähler volume. Take the supremum of
these measures on the smooth locus. The normalization is the top wedge
divided by n!. For smooth strictly plurisubharmonic potentials this
recovers the Riemannian volume of the complex Hessian, independently of
the reference form. No uniform lower bound is needed.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA MeasureTheory Set Filter Real
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff Topology ENNReal

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w b : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "J" => realEuclideanModel n
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- A smooth determinant on the strict superlevel of a truncation.
Only values on the superlevel contribute to the measure. -/
@[expose] noncomputable def truncatedVolume (hb : IsPositiveForm b)
    (u : X → ℝ) (k : ℕ) : @Measure X (borel X) :=
  letI : MeasurableSpace X := borel X
  let μ := riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive b hb)
  (μ.restrict {x | -(k : ℝ) < u x}).withDensity fun x ↦
    let e := achart V x
    let p := (fun y ↦ max (u y) (-(k : ℝ))) ∘ e.val.symm
    let A := leviMatrix (fderiv ℝ (fderiv ℝ p) (e.val x))
    ENNReal.ofReal (A.det.re / (metricMatrix b e (e.val x)).det.re)

/-- Restricting to the strict superlevel removes any derivative of the
truncation at its crease. -/
theorem truncatedVolume_eq (hb : IsPositiveForm b) (hw : IsPositiveForm w)
    {f : FunR} (hf : ddC n X f = w) (k : ℕ) :
    hb.truncatedVolume f k =
      (riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive w hw)).restrict
        {x | -(k : ℝ) < f x} := by
  have ho : IsOpen {x | -(k : ℝ) < f x} := isOpen_lt continuous_const f.contMDiff.continuous
  rw [← hw.measureOfVolume_volume, hb.measureOfVolume_independent hw, measureOfVolume,
    restrict_withDensity ho.measurableSet, truncatedVolume]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
  let e := achart V x
  let z := e.val x
  have hxe : x ∈ e.val.source := mem_chart_source _ _
  have hz : z ∈ e.val.target := e.val.map_source hxe
  have hd : (fun y ↦ max (f y) (-(k : ℝ))) ∘ e.val.symm =ᶠ[𝓝 z] f ∘ e.val.symm := by
    have hs : e.val.symm z ∈ {y | -(k : ℝ) < f y} := by
      rw [show e.val.symm z = x from e.val.left_inv hxe]
      exact hx
    filter_upwards [(e.val.continuousAt_symm hz).eventually (ho.eventually_mem hs)] with y hy
    exact max_eq_left (le_of_lt hy)
  have he := (hd.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
  change ENNReal.ofReal ((leviMatrix (fderiv ℝ (fderiv ℝ
      ((fun y ↦ max (f y) (-(k : ℝ))) ∘ e.val.symm)) z)).det.re /
      (metricMatrix b e z).det.re) =
    ENNReal.ofReal (exp (log (hw.volume.density e z) - log (hb.volume.density e z)))
  rw [he, ← metricMatrix_ddC f e hz, hf, hw.volume_apply e hz, hb.volume_apply e hz,
    exp_sub,exp_log (hw.det_pos e hz),exp_log (hb.det_pos e hz)]

/-- Normalized non-pluripolar top product on the regular manifold,
by increasing strict truncations of a smooth potential. -/
@[expose] noncomputable def nonPluripolarVolume (hb : IsPositiveForm b)
    (u : X → ℝ) : @Measure X (borel X) :=
  ⨆ k, hb.truncatedVolume u k

/-- Every continuous potential with smooth positive complex Hessian in
the indicated smooth class gives precisely its own volume. -/
theorem nonPluripolarVolume_eq (hb : IsPositiveForm b) (hw : IsPositiveForm w)
    {f : FunR} (hf : ddC n X f = w) :
    hb.nonPluripolarVolume f =
      riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive w hw) := by
  let μ := riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive w hw)
  let s := fun k : ℕ ↦ {x | -(k : ℝ) < f x}
  have hs : Monotone s := fun i j hij _ hx ↦ lt_of_le_of_lt (neg_le_neg (Nat.cast_le.mpr hij : (i : ℝ) ≤ (j : ℝ))) hx
  have hu : ⋃ k, s k = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨k,hk⟩ := exists_nat_gt (-f x)
    exact mem_iUnion.mpr ⟨k,neg_lt.mp hk⟩
  unfold nonPluripolarVolume
  simp_rw [hb.truncatedVolume_eq hw hf]
  change (⨆ k, μ.restrict (s k)) = μ
  refine le_antisymm (iSup_le fun _ ↦ Measure.restrict_le_self) ?_
  refine Measure.le_iff.mpr fun t ht ↦ ?_
  have he := Measure.restrict_iUnion_apply_eq_iSup (μ := μ) hs.directed_le ht
  rw [hu, Measure.restrict_univ] at he
  rw [he]
  exact iSup_le fun k ↦ (le_iSup (fun i ↦ μ.restrict (s i)) k) t

end LeanGeometry.Kahler.IsPositiveForm
