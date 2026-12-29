module

public import LeanGeometry.Bridges.Kahler.PrimitiveMaximalVolumeWeight
public import LeanGeometry.Bridges.Kahler.PrimitiveMaximalVolumeChange

/-! # Transport of positive volume weights on a chart overlap -/

public section
namespace LeanGeometry.Kahler

open KAWA Set Function MeasureTheory IsManifold
open scoped Manifold ContDiff Topology ENNReal
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold I(n) ω X] {z u : OpenPartialHomeomorph X V(n)}

/-- The density-weighted Euclidean measures agree under any maximal chart
transition on its entire overlap. -/
theorem maximalVolumeWeight_transition (Ω : PositiveVolume n X) (c : ℝ)
    (hz : z ∈ maximalAtlas I(n) ω X) (hu : u ∈ maximalAtlas I(n) ω X) :
    let T := (maximalEuclideanChart z).symm.trans (maximalEuclideanChart u)
    ((volume.restrict T.source).withDensity (maximalVolumeWeight Ω z c)).map T =
      (volume.restrict T.target).withDensity (maximalVolumeWeight Ω u c) := by
  let a := maximalEuclideanChart z
  let b := maximalEuclideanChart u
  let T := a.symm.trans b
  let F : E(n) → E(n) := T
  have hd : ∀ q ∈ T.source, DifferentiableAt ℝ F q := fun q hq ↦
    (maximalEuclideanChart_transition Ω hz hu hq).1
  have hj := map_withDensity_real_jacobian F T.source T.open_source hd T.injOn
    (maximalVolumeWeight Ω u c) (maximalVolumeWeight_measurable Ω u hu c)
  have hi : F '' T.source = T.target := T.image_source_eq_target
  rw [hi] at hj
  apply Eq.trans _ hj
  apply congrArg (Measure.map F)
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem T.open_source.measurableSet] with q hq
  have hq' : q ∈ a.target ∧ a.symm q ∈ b.source := hq
  have hb := b.map_source hq'.2
  have hb' : F q ∈ (maximalEuclideanChart u).target := hb
  have hinv : b.symm (F q) = a.symm q := b.left_inv hq'.2
  have htrans := (maximalEuclideanChart_transition Ω hz hu hq).2
  have hp : 0 < Ω.atlasDensity u (a.symm q) := Ω.atlasDensity_pos hu hq'.2
  have hp' : 0 < Ω.atlasDensity z (a.symm q) := Ω.atlasDensity_pos hz (a.map_target hq'.1)
  have hdet : 0 < (fderiv ℝ F q).det := (mul_pos_iff_of_pos_right hp).mp (htrans ▸ hp')
  rw [maximalVolumeWeight_apply Ω z c hq'.1, maximalVolumeWeight_apply Ω u c hb', hinv, htrans,
    abs_of_pos hdet, ← ENNReal.ofReal_mul hdet.le]
  have hf : F = b ∘ a.symm := rfl
  rw [hf]
  simp only [a, b]
  congr 1
  ring

end LeanGeometry.Kahler
