module

public import LeanGeometry.Bridges.Kahler.VolumeEquality
public import LeanGeometry.Geometry.Kahler.FiberRegular
import LeanGeometry.Bridges.Kahler.PrimitiveCompactImage
import LeanGeometry.Bridges.Kahler.PrimitiveRestriction
import LeanGeometry.Geometry.Kahler.PrimitiveSaturation
import Mathlib.Tactic.Linarith

/-! # The zero-dimensional regular base

A zero-dimensional regular chart has singleton source. Its inverse
image is a compact open fiber, so preconnectedness gives compactness
of the total space. The limit potential is constant by the compact
maximum principle, and its tensor vanishes almost everywhere. No
projected density or lower estimate is required in this case.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix MeasureTheory Filter Set
open scoped Manifold ContDiff ComplexOrder Topology

variable {n d m r : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X]
    {π : X → Y} {i : Y → Fin m → ℂ}
local notation "V" => (Fin n → ℂ)

/-- A nonempty total space and the full-measure regularity condition
provide a point over a regular value, in any base dimension. -/
theorem exists_regular_point_of_chart_ae [Nonempty X]
    (hregular : ∀ e : Chart n X, ∀ᵐ y ∂volume.restrict (potentialDomain e ⊤),
      π ((euclideanChart e).symm y) ∈ regularValues n d π i) :
    ∃ x, π x ∈ regularValues n d π i := by
  let x : X := Classical.arbitrary X
  let e := achart V x
  let D := potentialDomain e ⊤
  have hx : euclideanModelEquiv n (e.val x) ∈ D := by
    have h : x ∈ e.val.source := mem_chart_source _ _
    refine ⟨?_,trivial⟩
    change (euclideanModelEquiv n).symm (euclideanModelEquiv n (e.val x)) ∈ e.val.target
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact e.val.map_source h
  have hpos := Measure.measure_pos_of_mem_nhds (μ := volume) (D.isOpen.mem_nhds hx)
  obtain ⟨y,hy,h⟩ :=
    ((frequently_ae_mem_iff.mpr hpos.ne').and_eventually (ae_imp_of_ae_restrict (hregular e))).exists
  exact ⟨_,h hy⟩


/-- A proper projection with almost every point over a regular value
of base dimension zero has compact total space. -/
theorem compactSpace_of_zero_regular_base [T2Space X] [PreconnectedSpace X]
    (hπ : IsProperMap π)
    (hregular : ∀ e : Chart n X, ∀ᵐ y ∂volume.restrict (potentialDomain e ⊤),
      π ((euclideanChart e).symm y) ∈ regularValues n 0 π i) :
    CompactSpace X := by
  cases isEmpty_or_nonempty X with
  | inl hX => infer_instance
  | inr hX =>
    obtain ⟨x₀,h⟩ := exists_regular_point_of_chart_ae hregular
    obtain ⟨g,hg⟩ := h.1
    have he : g.source = {π x₀} := by
      ext u
      constructor
      · intro hu
        exact g.injOn hu hg.1 (Subsingleton.elim _ _)
      rintro rfl
      exact hg.1
    have ho := g.open_source.preimage hπ.continuous
    rw [he] at ho
    have hc := hπ.isCompact_preimage (isCompact_singleton (x := π x₀))
    have hu := IsClopen.eq_univ ⟨hc.isClosed,ho⟩ ⟨x₀,rfl⟩
    exact ⟨hu ▸ hc⟩

/-- Over a zero-dimensional regular base the determinant identity
follows from the compact maximum principle alone. -/
theorem horizontalVolumeEquality_of_zero_base [T2Space X] [PreconnectedSpace X]
    [IsManifold 𝓘(ℂ, V) ω X]
    {w : ↥(closedForms n X)} (hw : IsPositiveForm w) (Φ : Flow ℝ X)
    {a : ℝ} (ha : 0 < a) {U : ℝ → X → ℝ} {g : X → ℝ}
    (hU : TendstoLocallyUniformly U g atTop) (hg : Continuous g)
    (hd : ∀ (t : ℝ) (e : Chart n X) z, z ∈ e.val.target →
      ContDiffAt ℝ 2 (U t ∘ e.val.symm) z ∧ ∀ u v,
        Real.exp (-2 * a * t) * pullbackPairing w (Φ t) e z u v =
          Real.exp (-2 * a * t) * w.val e z ![u,v] + localDDC (U t ∘ e.val.symm) z ![u,v])
    (hm : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : V,
      let M (t : ℝ) := Real.exp (-2 * a * t) * pullbackPairing w (Φ t) e z v (Complex.I • v)
      Antitone M ∧ ∀ t, 0 ≤ M t)
    (σ : Fin n ≃ Fin 0 ⊕ Fin r) (hπ : IsProperMap π)
    (hregular : ∀ e : Chart n X, ∀ᵐ y ∂volume.restrict (potentialDomain e ⊤),
      π ((euclideanChart e).symm y) ∈ regularValues n 0 π i) :
    HasHorizontalVolumeEquality w Φ a σ := by
  have : CompactSpace X := compactSpace_of_zero_regular_base hπ hregular
  have ht : Tendsto (fun t : ℝ ↦ Real.exp (-2 * a * t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,id_eq,neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Tendsto.const_mul_atTop (mul_pos zero_lt_two ha) tendsto_id)
  have hc : ∀ x y, g x = g y := by
    refine eq_of_compact_holomorphic_image w hU hg ht (fun _ ↦ (Real.exp_pos _).le) ?_
      id continuous_id (m := n) (fun d e z hz hx ↦ (chart_change_contDiffAt d e hz hx).of_le
        (by simp))
    intro t e z hz
    refine ⟨(hd t e z hz).1,fun v ↦ ?_⟩
    have h : 0 ≤ Real.exp (-2 * a * t) * pullbackPairing w (Φ t) e z v (Complex.I • v) :=
      (hm e z hz v).2 t
    rw [(hd t e z hz).2] at h
    linarith
  intro e
  let D := potentialDomain e ⊤
  by_cases h : e.val.target.Nonempty
  · obtain ⟨z₀,hz₀⟩ := h
    have hlim := ae_eq_pullbacks_of_eqOn w Φ ha hU hd hm D e e id (fun _ ↦ z₀)
      (fun _ hy ↦ ⟨hy.1,contDiffAt_id⟩) (fun _ _ ↦ ⟨hz₀,contDiffAt_const⟩) (fun _ _ ↦ hc _ _)
    filter_upwards [hlim,ae_restrict_mem D.isOpen.measurableSet] with y hy hyD
    intro z
    have hz : z ∈ e.val.target := hyD.1
    let L := limUnder atTop (rescaledMetricMatrix w Φ a e z)
    have hL : L = 0 := by
      simp only [fderiv_id,ContinuousLinearMap.coe_id,LinearMap.toMatrix'_id,conjTranspose_one,
        Matrix.one_mul,Matrix.mul_one,id_eq,fderiv_const_apply,ContinuousLinearMap.toLinearMap_zero,
        map_zero,Matrix.mul_zero] at hy
      exact hy
    let u := fun _ : X ↦ (0 : Fin 0 → ℂ)
    have hu : ∀ (j : Chart n X) v, v ∈ j.val.target →
        ContDiffAt ℂ ω (u ∘ j.val.symm) v := fun _ _ _ ↦ contDiffAt_const
    have hs : Function.Surjective (fderiv ℂ (u ∘ e.val.symm) z) :=
      fun v ↦ ⟨0,Subsingleton.elim _ v⟩
    obtain ⟨J,hJ,hM,hT⟩ := hw.exists_frame_of_vertical_mul_det_eq_one σ ∅ rfl u hu e hz hs 0 L
      (by simp [hL]) (by simp [horizontalMixedDensity,hw.mixedDensity_self,Matrix.det_isEmpty])
    exact ⟨J,0,hJ,hM,hT⟩
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with y hy
  exact (h ⟨_,hy.1⟩).elim

end LeanGeometry.Kahler
