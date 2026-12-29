module

public import LeanGeometry.Geometry.Complex.CanonicalLine
public import LeanGeometry.Geometry.Kahler.VolumeRicci
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! # Positive volumes on the maximal analytic atlas

Adapted coordinates of a submersion belong to the maximal analytic
atlas. The coefficient of a positive volume there can be evaluated
using any of the original charts at the point. This gives both the
change of coordinates and the analytic factor of its local expression.
-/

public section
namespace KAWA.PositiveVolume

open Set Filter IsManifold
open scoped ContDiff Manifold Topology

variable {n : ℕ}
local notation "V(" m ")" => (Fin m → ℂ)
local notation "J(" m ")" => 𝓘(ℂ, V(m))
variable {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold J(n) ω X] {z u : OpenPartialHomeomorph X V(n)} {x : X}

/-- The coefficient of a positive volume in a maximal chart, as a
function of the point on the manifold. Only used on its source. -/
@[expose] noncomputable def atlasDensity (Ω : PositiveVolume n X)
    (z : OpenPartialHomeomorph X V(n)) (x : X) : ℝ :=
  let e := achart V(n) x
  Complex.normSq (canonicalTransition z e.val x) * Ω.density e (e.val x)

/-- The maximal chart coefficient in any original local frame. -/
theorem atlasDensity_eq (Ω : PositiveVolume n X)
    (hz : z ∈ maximalAtlas J(n) ω X) (hx : x ∈ z.source)
    (e : Chart n X) (he : x ∈ e.val.source) :
    Ω.atlasDensity z x =
      Complex.normSq (canonicalTransition z e.val x) * Ω.density e (e.val x) := by
  let b := achart V(n) x
  have hb : x ∈ b.val.source := mem_chart_source _ _
  have h := Ω.change e b _ (e.val.map_source he) (by rwa [e.val.left_inv he])
  rw [e.val.left_inv he,chartJac,LinearMap.det_toMatrix'] at h
  rw [h,← mul_assoc,← map_mul]
  exact congrArg (fun t ↦ Complex.normSq t * Ω.density b (b.val x))
    (canonicalTransition_mul hz (subset_maximalAtlas e.property) (subset_maximalAtlas b.property)
      hx he hb).symm

/-- The change of volume coefficient between arbitrary maximal charts. -/
theorem atlasDensity_change (Ω : PositiveVolume n X)
    (hz : z ∈ maximalAtlas J(n) ω X) (hu : u ∈ maximalAtlas J(n) ω X)
    (hx : x ∈ z.source) (hx' : x ∈ u.source) :
    Ω.atlasDensity z x =
      Complex.normSq (canonicalTransition z u x) * Ω.atlasDensity u x := by
  let e := achart V(n) x
  have he : x ∈ e.val.source := mem_chart_source _ _
  rw [Ω.atlasDensity_eq hz hx e he,Ω.atlasDensity_eq hu hx' e he,
    ← mul_assoc,← map_mul,canonicalTransition_mul hz hu (subset_maximalAtlas e.property) hx hx' he]

/-- Positivity in all maximal frames. -/
theorem atlasDensity_pos (Ω : PositiveVolume n X)
    (hz : z ∈ maximalAtlas J(n) ω X) (hx : x ∈ z.source) :
    0 < Ω.atlasDensity z x := by
  let e := achart V(n) x
  have he : x ∈ e.val.source := mem_chart_source _ _
  have h := canonicalTransition_mul hz (subset_maximalAtlas e.property) hz hx he hx
  rw [canonicalTransition_self hx] at h
  rw [Ω.atlasDensity_eq hz hx e he]
  exact mul_pos (Complex.normSq_pos.mpr (left_ne_zero_of_mul_eq_one h))
    (Ω.positive e _ (e.val.map_source he))

/-- The maximal chart density admits a local holomorphic multiplier
against an original frame, including along lower-dimensional slices. -/
theorem atlasDensity_germ {r : ℕ} (Ω : PositiveVolume n X)
    (hz : z ∈ maximalAtlas J(n) ω X) {ι : (Fin r → ℂ) → X} {v : Fin r → ℂ}
    (hi : ContinuousAt ι v) (hx : ι v ∈ z.source) (e : Chart n X) (he : ι v ∈ e.val.source)
    (ha : ContDiffAt ℂ ω (z ∘ ι) v) :
    ∃ b : (Fin r → ℂ) → ℂ, ContDiffAt ℂ ω b v ∧ b v ≠ 0 ∧
      Ω.atlasDensity z ∘ ι =ᶠ[𝓝 v] fun t ↦ Complex.normSq (b t) * Ω.density e (e.val (ι t)) := by
  let b := fun t ↦ LinearMap.det (fderiv ℂ (e.val ∘ z.symm) (z (ι t))).toLinearMap
  have h := canonicalTransition_mul hz (subset_maximalAtlas e.property) hz hx he hx
  rw [canonicalTransition_self hx] at h
  refine ⟨b,?_,left_ne_zero_of_mul_eq_one h,?_⟩
  · have hd := (analytic_maximal_transition hz (subset_maximalAtlas e.property) hx he).fderiv_right
      (m := ω) (by simp)
    have hd' := hd.comp v ha
    simp only [b,← LinearMap.det_toMatrix',Matrix.det_apply']
    refine ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul (contDiffAt_prod fun j _ ↦ ?_)
    exact contDiffAt_pi.mp (hd'.clm_apply (contDiffAt_const (c := Pi.single j 1))) (σ j)
  filter_upwards [hi.eventually (z.open_source.eventually_mem hx),
    hi.eventually (e.val.open_source.eventually_mem he)] with t ht ht'
  exact Ω.atlasDensity_eq hz ht e ht'

end KAWA.PositiveVolume
