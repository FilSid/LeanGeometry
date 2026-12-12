module

public import LeanGeometry.GMT.QValued.Sobolev
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Sphere.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
import LeanGeometry.GMT.QValued.DLSHomogeneousMeasure

/-!
# The polar and Riemannian measures of the round sphere

The two finite measures assign the same mass to balls of a given radius,
independently of the center, since ambient orthogonal transformations
preserve both. Their normalizations by total mass thus agree. In particular
polar slicing and intrinsic sphere Sobolev theory use the same null sets.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric TauCeti
open scoped ENNReal Manifold RealInnerProductSpace Pointwise

variable {m : ℕ}
local notation "X" => Source (m+1)
local notation "S" => (sphere (0 : X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)

private theorem sphere_dim (m : ℕ) : Fact (Module.finrank ℝ (Source (m+1)) = m+1) :=
  ⟨by simp [Source]⟩
attribute [local instance] sphere_dim
local notation "ρ" => riemannianVolume 𝓘(ℝ, Source m) S

private theorem sphere_ball_masses (a b : S) (r : ℝ) :
    σ (ball a r) = σ (ball b r) ∧ ρ (ball a r) = ρ (ball b r) := by
  let e := (ℝ ∙ (a.val - b.val))ᗮ.reflection
  have hab : e a.val = b.val := Submodule.reflection_sub (by
    have ha := (show ‖a.val‖ = 1 by simp)
    have hb := (show ‖b.val‖ = 1 by simp)
    exact ha.trans hb.symm)
  have he : e.unitSphereEquiv ⁻¹' ball b r = ball a r := by
    ext y
    change dist (e.unitSphereEquiv y).val b.val < r ↔ dist y.val a.val < r
    rw [e.coe_unitSphereEquiv_apply,← hab,e.dist_map]
  constructor
  · have him : Ioo (0 : ℝ) 1 • (Subtype.val '' ball a r) =
        e ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' ball b r)) := by
      rw [← he]
      ext y
      constructor
      · rintro ⟨t,ht,_,⟨w,hw,rfl⟩,rfl⟩
        exact ⟨t,ht,e w.val,⟨e.unitSphereEquiv w,hw,e.coe_unitSphereEquiv_apply w⟩,(map_smul e t _).symm⟩
      rintro ⟨t,ht,_,⟨w,hw,rfl⟩,hy⟩
      refine ⟨t,ht,e.symm w.val,⟨e.unitSphereEquiv.symm w,?_,by rw [e.unitSphereEquiv_symm,e.symm.coe_unitSphereEquiv_apply]⟩,e.injective ?_⟩
      · exact show e.unitSphereEquiv (e.unitSphereEquiv.symm w) ∈ ball b r by
          rw [Equiv.apply_symm_apply]
          exact hw
      rw [map_smul,e.apply_symm_apply]
      exact hy
    rw [Measure.toSphere_apply' _ measurableSet_ball,
      Measure.toSphere_apply' _ measurableSet_ball,him]
    exact congrArg _ (e.measurePreserving.measure_preimage_emb e.toHomeomorph.measurableEmbedding _)
  · have hm := (e.unitSphereRiemannianIsometry (n := m) (k := m)).measurePreserving_riemannianVolume
    rw [LinearIsometryEquiv.coe_unitSphereRiemannianIsometry] at hm
    rw [← he]
    exact hm.measure_preimage measurableSet_ball.nullMeasurableSet

private theorem riemannian_positive (a : S) (r : ℝ) (hr : 0 < r) : 0 < ρ (ball a r) := by
  have huniv : 0 < ρ univ := by
    have hpos := chartRiemannianVolume_pos (I := 𝓘(ℝ, Source m)) a
    rw [← riemannianVolume_restrict_source,Measure.restrict_eq_self _ (subset_refl _)] at hpos
    exact hpos.trans_le (measure_mono (subset_univ _))
  by_contra! h
  have hz (x : S) : ρ (ball x r) = 0 :=
    (sphere_ball_masses x a r).2.trans (nonpos_iff_eq_zero.mp h)
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover (fun x : S => ball x r)
    (fun _ => isOpen_ball) (fun x _ => mem_iUnion_of_mem x (mem_ball_self hr))
  exact huniv.ne' (measure_mono_null ht
    (measure_biUnion_null_iff t.countable_toSet |>.mpr fun x _ => hz x))

variable (m)

/-- The cone measure from polar coordinates is a positive finite multiple of
Riemannian volume for the induced round metric, with an explicit ratio. -/
theorem dls_toSphere_eq_smul_riemannianVolume :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ (volume : Measure (Source (m+1))).toSphere =
      c • riemannianVolume 𝓘(ℝ, Source m) (sphere (0 : Source (m+1)) 1) := by
  have hσ : σ univ ≠ 0 := (Measure.measure_univ_pos.mpr (Measure.toSphere_ne_zero _)).ne'
  obtain ⟨a,_⟩ := nonempty_of_measure_ne_zero hσ
  have hρ : ρ univ ≠ 0 :=
    ((riemannian_positive a 1 one_pos).trans_le (measure_mono (subset_univ _))).ne'
  have he := dls_homogeneous_measure (μ := σ) (ν := ρ) a
    (fun x r => (sphere_ball_masses x a r).1) (fun x r => (sphere_ball_masses x a r).2)
    (fun r hr => isOpen_ball.measure_pos _ ⟨a,mem_ball_self hr⟩) (riemannian_positive a)
  refine ⟨(ρ univ)⁻¹ * σ univ,mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)) hσ,
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hρ) (measure_ne_top _ _),?_⟩
  rw [mul_smul,← he,← mul_smul,ENNReal.inv_mul_cancel hρ (measure_ne_top _ _),one_smul]

/-- Almost-everywhere statements on the sphere transfer in either direction. -/
theorem dls_ae_toSphere_eq_riemannianVolume :
    ae (volume : Measure (Source (m+1))).toSphere =
      ae (riemannianVolume 𝓘(ℝ, Source m) (sphere (0 : Source (m+1)) 1)) := by
  obtain ⟨c,hc,_,he⟩ := dls_toSphere_eq_smul_riemannianVolume m
  rw [he]
  exact le_antisymm Measure.smul_absolutelyContinuous.ae_le
    (Measure.absolutelyContinuous_smul hc).ae_le

/-- The full Lᵖ scale on the unit sphere is unchanged when switching
between polar area and Riemannian volume. -/
theorem dls_memLp_toSphere_iff_riemannianVolume {Y : Type*} [ENorm Y] [TopologicalSpace Y]
    (f : S → Y) (p : ℝ≥0∞) : MemLp f p σ ↔ MemLp f p ρ := by
  obtain ⟨c,hc,hc',he⟩ := dls_toSphere_eq_smul_riemannianVolume m
  rw [he]
  refine ⟨fun h => ?_,fun h => h.smul_measure hc'⟩
  have hh := h.smul_measure (ENNReal.inv_ne_top.mpr hc)
  rwa [← mul_smul,ENNReal.inv_mul_cancel hc hc',one_smul] at hh

theorem dls_integrable_toSphere_iff_riemannianVolume {Y : Type*} [TopologicalSpace Y]
    [ContinuousENorm Y] (f : S → Y) : Integrable f σ ↔ Integrable f ρ := by
  rw [← memLp_one_iff_integrable,← memLp_one_iff_integrable]
  exact dls_memLp_toSphere_iff_riemannianVolume m f 1

end LeanGeometry.QValued
