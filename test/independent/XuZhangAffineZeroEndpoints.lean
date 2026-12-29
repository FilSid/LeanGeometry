module
import LeanGeometry.Bridges.Kahler.PointCone
import LeanGeometry.Bridges.Kahler.PositiveVolumeChart
import LeanGeometry.Bridges.Kahler.ShrinkerRadialMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open KAWA LeanGeometry.Kahler MeasureTheory Set
local notation "E" => EuclideanSpace ℂ (Fin 0)
local notation "V" => (Fin 0 → ℂ)

theorem affine_zero_base_volume_review :
    (volume : Measure E) = Measure.dirac 0 := by
  let b := stdOrthonormalBasis ℝ E
  have hr : Module.finrank ℝ E = 0 := Module.finrank_zero_of_subsingleton
  have : IsEmpty (Fin (Module.finrank ℝ E)) := by rw [hr]; infer_instance
  rw [← b.measurePreserving_repr_symm.map_eq, volume_euclideanSpace_eq_dirac, Measure.map_dirac,
    map_zero]

theorem affine_zero_normalization_review {X : Type*} [MeasurableSpace X]
    {π : X → V} {μ : Measure X} {C : ℝ}
    (h : μ.map π = ENNReal.ofReal C • (volume : Measure E).map (euclideanModelEquiv 0).symm) :
    μ.map π = ENNReal.ofReal C • Measure.dirac (0 : V) ∧ μ univ = ENNReal.ofReal C := by
  rw [affine_zero_base_volume_review, Measure.map_dirac, map_zero] at h
  refine ⟨h, ?_⟩
  have he := congrArg (fun ν : Measure V => ν univ) h
  rw [Measure.map_apply (measurable_of_subsingleton_codomain π) MeasurableSet.univ] at he
  simpa using he

#print axioms affine_zero_normalization_review

open scoped ContDiff Manifold

theorem affine_zero_fiber_volume_review {F : Type*} [TopologicalSpace F]
    [ChartedSpace V F] [IsManifold 𝓘(ℂ, V) ω F]
    [T2Space F] [ConnectedSpace F] [CompactSpace F]
    {b : ↥(closedForms 0 F)} (hb : IsPositiveForm b) :
    Subsingleton F ∧ (hb.measureOfVolume hb.volume) univ = 1 := by
  have : Subsingleton F := subsingleton_of_chart_zero
  refine ⟨this, ?_⟩
  let : MeasurableSpace F := borel F
  let p : F := Classical.arbitrary F
  let e := achart V p
  let g := euclideanChart e
  have hs : g.source = univ := Set.eq_univ_of_forall (fun x => by
    rw [Subsingleton.elim x p]
    exact mem_chart_source _ _)
  have ht : g.target = univ := Set.eq_univ_of_forall (fun y => by
    rw [Subsingleton.elim y (g p)]
    exact g.map_source (by rw [hs]; exact mem_univ _))
  have hv : ∀ y : E, hb.volume.density e ((euclideanModelEquiv 0).symm y) = 1 := by
    intro y
    have hy : (euclideanModelEquiv 0).symm y ∈ e.val.target := by
      rw [Subsingleton.elim ((euclideanModelEquiv 0).symm y) (e.val p)]
      exact e.val.map_source (mem_chart_source _ _)
    rw [hb.volume_apply e hy, Matrix.det_fin_zero, Complex.one_re]
  have hm := hb.measureOfVolume_chart hb.volume p
  change (hb.measureOfVolume hb.volume).restrict g.source =
    ((volume.restrict g.target).withDensity (fun y => ENNReal.ofReal
      (2 ^ 0 * hb.volume.density e ((euclideanModelEquiv 0).symm y)))).map g.symm at hm
  simp only [hs, ht, hv, pow_zero, one_mul, ENNReal.ofReal_one,
    Measure.restrict_univ, affine_zero_base_volume_review, withDensity_const, one_smul,
    Measure.map_dirac] at hm
  rw [hm, Measure.dirac_apply_of_mem (mem_univ _)]

#print axioms affine_zero_fiber_volume_review
