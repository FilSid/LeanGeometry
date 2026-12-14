module

public import LeanGeometry.Ilmanen1995.NormalizedFlowCoordinates
public import Mathlib.Topology.Maps.Proper.Basic

/-! # Properness of the actual normalized material track -/

namespace LeanGeometry.Ilmanen1995

open Set

/-- Logarithmic time identifies a closed normalized interval with its
closed negative physical interval. -/
@[expose] public noncomputable def normalizedClosedWindowHomeomorph (u v : ℝ) :
    Icc u v ≃ₜ Icc (normalizedFlowTime u) (normalizedFlowTime v) := by
  let J := Icc (normalizedFlowTime u) (normalizedFlowTime v)
  have hNeg (t : J) : (t : ℝ) < 0 :=
    t.property.2.trans_lt (normalizedFlowTime_lt_zero v)
  have hTime (t : Icc u v) : normalizedFlowTime t ∈ J :=
    ⟨normalizedFlowTime_strictMono.monotone t.property.1,
      normalizedFlowTime_strictMono.monotone t.property.2⟩
  have hClock (t : J) : normalizedFlowClock t ∈ Icc u v := by
    constructor
    · apply normalizedFlowTime_strictMono.le_iff_le.mp
      rw [normalizedFlowTime_clock (hNeg t)]
      exact t.property.1
    · apply normalizedFlowTime_strictMono.le_iff_le.mp
      rw [normalizedFlowTime_clock (hNeg t)]
      exact t.property.2
  refine
    { toFun := fun t ↦ ⟨normalizedFlowTime t, hTime t⟩
      invFun := fun t ↦ ⟨normalizedFlowClock t, hClock t⟩
      left_inv := fun t ↦ Subtype.ext (normalizedFlowClock_time t)
      right_inv := fun t ↦ Subtype.ext (normalizedFlowTime_clock (hNeg t))
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · apply Continuous.subtype_mk _ _
    have ht : Continuous normalizedFlowTime := by unfold normalizedFlowTime; fun_prop
    exact ht.comp continuous_subtype_val
  · apply Continuous.subtype_mk _ _
    apply continuous_iff_continuousAt.mpr
    intro t
    have h0 : -((t : J) : ℝ) ≠ 0 := (neg_pos.mpr (hNeg t)).ne'
    have hi : ContinuousAt (fun z : J ↦ -(z : ℝ)) t := continuous_subtype_val.neg.continuousAt
    exact (ContinuousAt.comp (f := fun z : J ↦ -(z : ℝ)) (Real.continuousAt_log h0) hi).neg

/-- At each normalized time the positive dilation acts by a homeomorphism,
retaining the exact time coordinate. -/
@[expose] public noncomputable def normalizedClosedWindowDilation {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (u v : ℝ) : (Icc u v × E) ≃ₜ (Icc u v × E) :=
  have hs : Continuous (fun z : Icc u v × E ↦ normalizedFlowFactor (z.1 : ℝ)) := by
    unfold normalizedFlowFactor
    fun_prop
  have hn (t : Icc u v) : normalizedFlowFactor t ≠ 0 := (normalizedFlowFactor_pos t).ne'
  { toFun := fun z ↦ (z.1, normalizedFlowFactor z.1 • z.2)
    invFun := fun z ↦ (z.1, (normalizedFlowFactor z.1)⁻¹ • z.2)
    left_inv := fun z ↦ by simp [smul_smul, hn]
    right_inv := fun z ↦ by simp [smul_smul, hn]
    continuous_toFun := continuous_fst.prodMk (hs.smul continuous_snd)
    continuous_invFun := continuous_fst.prodMk ((hs.inv₀ (fun z ↦ hn z.1)).smul continuous_snd) }

/-- Properness of the original spacetime track on the corresponding
closed physical window implies properness on the normalized window. -/
public theorem isProperMap_normalizedFlowPosition_track {M E : Type*} [TopologicalSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (F : ℝ × M → E) (u v : ℝ)
    (hTrack : IsProperMap
      (fun z : Icc (normalizedFlowTime u) (normalizedFlowTime v) × M ↦ (z.1, F (z.1, z.2)))) :
    IsProperMap (fun z : Icc u v × M ↦ (z.1, normalizedFlowPosition F (z.1, z.2))) := by
  let time := normalizedClosedWindowHomeomorph u v
  let fromNormalized := time.prodCongr (Homeomorph.refl M)
  let toNormalized := time.symm.prodCongr (Homeomorph.refl E)
  let scale := normalizedClosedWindowDilation (E := E) u v
  have h := scale.isProperMap.comp
    (toNormalized.isProperMap.comp (hTrack.comp fromNormalized.isProperMap))
  convert h using 1
  funext z
  apply Prod.ext
  · exact (time.symm_apply_apply z.1).symm
  · change normalizedFlowFactor z.1 • F (normalizedFlowTime z.1, z.2) =
      normalizedFlowFactor (time.symm (time z.1)) • F (normalizedFlowTime z.1, z.2)
    rw [time.symm_apply_apply]

/-- Parabolic affine time change identifies the two corresponding closed
time windows whenever the scale is nonzero. -/
@[expose] public noncomputable def parabolicClosedWindowHomeomorph
    (s scale u v : ℝ) (hScale : scale ≠ 0) :
    Icc u v ≃ₜ Icc (s + scale ^ 2 * u) (s + scale ^ 2 * v) := by
  let time := (Homeomorph.mulLeft₀ (scale ^ 2) (pow_ne_zero 2 hScale)).trans (Homeomorph.addLeft s)
  have hMono : StrictMono (fun t : ℝ ↦ s + scale ^ 2 * t) :=
    fun _ _ h ↦ add_lt_add_right (mul_lt_mul_of_pos_left h (sq_pos_of_ne_zero hScale)) _
  refine time.subtype ?_
  intro t
  change (u ≤ t ∧ t ≤ v) ↔ (s + scale ^ 2 * u ≤ s + scale ^ 2 * t ∧
    s + scale ^ 2 * t ≤ s + scale ^ 2 * v)
  exact and_congr hMono.le_iff_le.symm hMono.le_iff_le.symm

/-- The actual spacetime track of a parabolic zoom remains proper on the
closed window corresponding to a proper physical track. -/
public theorem isProperMap_parabolicMaterialPosition_track {M E : Type*} [TopologicalSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (F : ℝ × M → E)
    (y : E) (s scale u v : ℝ) (hScale : scale ≠ 0)
    (hTrack : IsProperMap
      (fun z : Icc (s + scale ^ 2 * u) (s + scale ^ 2 * v) × M ↦ (z.1, F (z.1, z.2)))) :
    IsProperMap (fun z : Icc u v × M ↦ (z.1, parabolicMaterialPosition y s scale F (z.1, z.2))) := by
  let time := parabolicClosedWindowHomeomorph s scale u v hScale
  let fromZoomed := time.prodCongr (Homeomorph.refl M)
  have hSpace : IsProperMap (fun x : E ↦ scale⁻¹ • (x - y)) :=
    (isHomeomorph_smul₀ (α := E) (inv_ne_zero hScale)).isProperMap.comp
      (Homeomorph.subRight y).isProperMap
  have h := (time.symm.isProperMap.prodMap hSpace).comp
    (hTrack.comp fromZoomed.isProperMap)
  convert h using 1
  funext z
  apply Prod.ext
  · exact (time.symm_apply_apply z.1).symm
  · rfl

end LeanGeometry.Ilmanen1995
