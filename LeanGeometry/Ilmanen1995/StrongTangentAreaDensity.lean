module

public import LeanGeometry.Ilmanen1995.StrongTangentOfLowDefect
public import Mathlib.Geometry.Euclidean.Volume.Measure
import all LeanGeometry.Ilmanen1995.StrongTangentProjectionPatches
import LeanGeometry.Ilmanen1995.C1TangentGraphMetric
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Unit Hausdorff area density from strong tangents

Pass the Besicovitch differentiation limits to open balls by
approximation from inside. Compare a piece with its orthogonal
projection in the intrinsic Euclidean metric of the target plane.
Two differentiations remove the complement of the piece and the
complement of its projected image.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

omit [SecondCountableTopology E] [BorelSpace E] in
private theorem tendsto_ball_ratio_of_closedBall
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {ν : Measure E} {x : E} (hx : x ∈ μ.support)
    {a : ℝ≥0∞} (h : Tendsto (fun r ↦ ν (Metric.closedBall x r) /
      μ (Metric.closedBall x r)) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun r ↦ ν (Metric.ball x r) / μ (Metric.ball x r)) (𝓝[>] 0) (𝓝 a) := by
  intro U hU
  obtain ⟨V,hV,hclosed,hVU⟩ := exists_mem_nhds_isClosed_subset hU
  obtain ⟨δ,hδ,hδV⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h hV)
  change ∀ᶠ r in 𝓝[>] (0:ℝ), ν (Metric.ball x r) / μ (Metric.ball x r) ∈ U
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  obtain ⟨s,hs,hsr,hs0⟩ := exists_seq_strictMono_tendsto r
  have hlim (ρ : Measure E) :
      Tendsto (fun i ↦ ρ (Metric.closedBall x (s i))) atTop (𝓝 (ρ (Metric.ball x r))) := by
    have he : (⋃ i, Metric.closedBall x (s i)) = Metric.ball x r := by
      apply Subset.antisymm (iUnion_subset (fun i ↦ Metric.closedBall_subset_ball (hsr i)))
      intro y hy
      obtain ⟨i,hi⟩ := (hs0.eventually_const_lt (Metric.mem_ball.mp hy)).exists
      exact mem_iUnion.mpr ⟨i,Metric.mem_closedBall.mpr hi.le⟩
    rw [← he]
    exact tendsto_measure_iUnion_atTop (fun _ _ hi ↦ Metric.closedBall_subset_closedBall (hs.monotone hi))
  have hp := (Measure.mem_support_iff_forall _).mp hx _ (Metric.ball_mem_nhds _ hr.1)
  apply hVU
  refine hclosed.mem_of_tendsto (ENNReal.Tendsto.div (hlim ν) (.inr hp.ne')
    (hlim μ) (.inl measure_ball_lt_top.ne)) ?_
  filter_upwards [hs0.eventually_const_lt hr.1] with i hi
  exact hδV (show s i ∈ Ioo 0 δ from ⟨hi, (hsr i).trans hr.2⟩)

private theorem ae_tendsto_restricted_ball_ratio
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ] {D : Set E} (hD : MeasurableSet D) :
    ∀ᵐ x ∂μ.restrict D, Tendsto (fun r ↦
      (μ.restrict D).real (Metric.ball x r) / μ.real (Metric.ball x r)) (𝓝[>] 0) (𝓝 1) := by
  have h := Besicovitch.ae_tendsto_measure_inter_div μ D
  filter_upwards [h, ae_restrict_of_ae (μ := μ) Measure.support_mem_ae] with x hx hs
  have hc : Tendsto (fun r ↦ (μ.restrict D) (Metric.closedBall x r) /
      μ (Metric.closedBall x r)) (𝓝[>] 0) (𝓝 1) := by
    simpa only [Measure.restrict_apply' hD, inter_comm D] using hx
  have hb := tendsto_ball_ratio_of_closedBall hs hc
  simpa only [measureReal_def,comp_def, ENNReal.toReal_div,ENNReal.toReal_one] using
    (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hb

section PatchArea

variable {B : Set E} {L : Submodule ℝ E} {K : ℝ≥0}

omit [SecondCountableTopology E] in
private theorem area_le_projection_area
    (h : ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ K * dist (L.orthogonalProjectionOnto x)
      (L.orthogonalProjectionOnto y)) {C : Set E} (hC : C ⊆ B) :
    μHE[2] C ≤ (K : ℝ≥0∞)^2 * μHE[2] (L.orthogonalProjectionOnto '' C) := by
  obtain ⟨hi,hf⟩ := inverse_projection_patch h
  have hm := euclideanHausdorffMeasure_image_le_of_lipschitzOnWith
    (hf.mono (image_mono hC)) 2
  rw [hi.leftInvOn_invFunOn.image_image' hC] at hm
  exact hm

omit [SecondCountableTopology E] in
private theorem area_projection_disk_bounds
    (hL : Module.finrank ℝ L = 2) (hK : 0 < K)
    (h : ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ K * dist (L.orthogonalProjectionOnto x)
      (L.orthogonalProjectionOnto y)) {x : E} (hx : x ∈ B) {r : ℝ} (hr : 0 < r) :
    let p := L.orthogonalProjectionOnto
    let σ := (μHE[2] : Measure L).restrict (p '' B)
    let ν := (μHE[2] : Measure E).restrict B
    σ.real (Metric.ball (p x) (r/K)) ≤ ν.real (Metric.ball x r) ∧
      ν.real (Metric.ball x r) ≤ (K : ℝ)^2 * (Real.pi * r^2) := by
  intro p σ ν
  have hK0 : 0 < (K : ℝ) := hK
  let C := Metric.ball x r ∩ B
  have hu : p '' C ⊆ Metric.ball (p x) r := by
    rintro _ ⟨y,hy,rfl⟩
    have hd := L.lipschitzWith_orthogonalProjectionOnto.dist_le_mul y x
    rw [NNReal.coe_one,one_mul] at hd
    exact Metric.mem_ball.mpr (hd.trans_lt (Metric.mem_ball.mp hy.1))
  have hl : Metric.ball (p x) (r/K) ∩ (p '' B) ⊆ p '' C := by
    rintro _ ⟨hy,⟨y,hB,rfl⟩⟩
    refine ⟨y,⟨Metric.mem_ball.mpr ((h y hB x hx).trans_lt ?_),hB⟩,rfl⟩
    rw [mul_comm]
    exact (lt_div_iff₀ hK0).mp (Metric.mem_ball.mp hy)
  have hup : μHE[2] C ≤ (K : ℝ≥0∞)^2 * ENNReal.ofReal (Real.pi * r^2) := by
    rw [← euclideanHausdorffArea_ball_of_finrank_two hL (p x) hr.le]
    exact (area_le_projection_area h (show C ⊆ B from inter_subset_right)).trans
      (mul_le_mul_right (measure_mono hu) _)
  have hfin : μHE[2] C ≠ ∞ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) ENNReal.ofReal_ne_top) hup
  have hlow : μHE[2] (Metric.ball (p x) (r/K) ∩ (p '' B)) ≤ μHE[2] C := by
    refine (measure_mono hl).trans ?_
    simpa using euclideanHausdorffMeasure_image_le_of_lipschitzOnWith
      (L.lipschitzWith_orthogonalProjectionOnto.lipschitzOnWith (s := C)) 2
  simp only [σ,ν,measureReal_restrict_apply Metric.isOpen_ball.measurableSet,measureReal_def]
  refine ⟨ENNReal.toReal_mono hfin hlow,?_⟩
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.coe_toReal,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * r^2)] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
      ENNReal.ofReal_ne_top) hup

private theorem ae_tendsto_projected_area_ratio
    (hL : Module.finrank ℝ L = 2) (hB : MeasurableSet B)
    (h : ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ K * dist (L.orthogonalProjectionOnto x)
      (L.orthogonalProjectionOnto y)) :
    let p := L.orthogonalProjectionOnto
    let σ := (μHE[2] : Measure L).restrict (p '' B)
    ∀ᵐ x ∂(μHE[2] : Measure E).restrict B, Tendsto (fun r ↦
      σ.real (Metric.ball (p x) r) / (Real.pi * r^2)) (𝓝[>] 0) (𝓝 1) := by
  intro p σ
  let D := p '' B
  have hD : MeasurableSet D :=
    hB.image_of_continuousOn_injOn p.continuous.continuousOn (inverse_projection_patch h).1
  let ρ : Measure L := μHE[2]
  let : IsFiniteMeasureOnCompacts ρ := by
    change IsFiniteMeasureOnCompacts (μHE[2] : Measure L)
    rw [← hL]
    infer_instance
  let good (y : L) := Tendsto (fun r ↦ σ.real (Metric.ball y r) /
    (Real.pi * r^2)) (𝓝[>] 0) (𝓝 1)
  have hg : ∀ᵐ y ∂σ, good y := by
    filter_upwards [ae_tendsto_restricted_ball_ratio ρ hD] with y hy
    apply hy.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : 0 < r := hr
    have he : ρ.real (Metric.ball y r) = Real.pi * r^2 := by
      rw [measureReal_def, show ρ = μHE[2] from rfl,
        euclideanHausdorffArea_ball_of_finrank_two hL y hr0.le, ENNReal.toReal_ofReal (by positivity)]
    rw [he]
  change ∀ᵐ x ∂(μHE[2] : Measure E).restrict B, good (p x)
  rw [ae_iff, Measure.restrict_apply' hB]
  have hnull : μHE[2] ({y | ¬good y} ∩ D) = 0 := by
    rw [← Measure.restrict_apply' hD]
    exact ae_iff.mp hg
  have hs : p '' ({x | ¬good (p x)} ∩ B) ⊆ {y | ¬good y} ∩ D := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨hx.1,mem_image_of_mem p hx.2⟩
  refine le_bot_iff.mp ((area_le_projection_area h inter_subset_right).trans ?_)
  rw [measure_mono_null hs hnull,mul_zero]
  exact le_rfl

private theorem ae_area_density_bounds_on_patch
    {A : Set E} [IsFiniteMeasureOnCompacts ((μHE[2] : Measure E).restrict A)]
    (hBA : B ⊆ A) (hB : MeasurableSet B)
    (hL : Module.finrank ℝ L = 2) (hK : 0 < K)
    (h : ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ K * dist (L.orthogonalProjectionOnto x)
      (L.orthogonalProjectionOnto y)) :
    let ν := (μHE[2] : Measure E).restrict A
    ∀ᵐ x ∂ν.restrict B,
      (∀ a < ((K:ℝ)^2)⁻¹, ∀ᶠ r in 𝓝[>] (0:ℝ),
        a < ν.real (Metric.ball x r) / (Real.pi * r^2)) ∧
      (∀ b > (K:ℝ)^2, ∀ᶠ r in 𝓝[>] (0:ℝ),
        ν.real (Metric.ball x r) / (Real.pi * r^2) < b) := by
  intro ν
  let p := L.orthogonalProjectionOnto
  let σ := (μHE[2] : Measure L).restrict (p '' B)
  have hK0 : 0 < (K : ℝ) := hK
  have hν : ν.restrict B = (μHE[2] : Measure E).restrict B :=
    Measure.restrict_restrict_of_subset hBA
  have hproj := ae_tendsto_projected_area_ratio hL hB h
  rw [← hν] at hproj
  filter_upwards [ae_restrict_mem hB, hproj, ae_tendsto_restricted_ball_ratio ν hB,
    ae_restrict_of_ae (μ := ν) Measure.support_mem_ae] with x hx hp hr hs
  constructor
  · intro a ha
    have hscale : Tendsto (fun r : ℝ ↦ r/K) (𝓝[>] 0) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · simpa using (tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_id (x := (0:ℝ)))).div_const (K:ℝ)
      filter_upwards [self_mem_nhdsWithin] with r hr0 using div_pos hr0 hK0
    have ht : Tendsto (fun r : ℝ ↦ σ.real (Metric.ball (p x) (r/K)) / (Real.pi * r^2))
        (𝓝[>] 0) (𝓝 (((K:ℝ)^2)⁻¹)) := by
      have hv := (hp.comp hscale).div_const ((K:ℝ)^2)
      rw [one_div] at hv
      apply hv.congr'
      filter_upwards [self_mem_nhdsWithin] with r hr0
      change σ.real (Metric.ball (p x) (r/K)) / (Real.pi * (r/K)^2) / (K:ℝ)^2 = _
      have hr' : 0 < r := hr0
      field_simp
    filter_upwards [ht.eventually_const_lt ha,self_mem_nhdsWithin] with r hn hr0
    apply hn.trans_le
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hle := (area_projection_disk_bounds hL hK h hx hr0).1
    rw [← hν] at hle
    exact hle.trans (ENNReal.toReal_mono measure_ball_lt_top.ne (Measure.restrict_le_self _))
  · intro b hb
    have ht := hr.const_mul b
    rw [mul_one] at ht
    filter_upwards [ht.eventually_const_lt hb,self_mem_nhdsWithin] with r hn hr0
    have hr' : 0 < r := hr0
    have hxpos : 0 < ν.real (Metric.ball x r) := ENNReal.toReal_pos
      ((Measure.mem_support_iff_forall _).mp hs _ (Metric.ball_mem_nhds _ hr')).ne'
      measure_ball_lt_top.ne
    have hub := (area_projection_disk_bounds hL hK h hx hr').2
    rw [← hν] at hub
    rw [← mul_div_assoc, lt_div_iff₀ hxpos] at hn
    apply (div_lt_iff₀ (by positivity : 0 < Real.pi * r^2)).mpr
    apply lt_of_mul_lt_mul_left _ (sq_nonneg (K:ℝ))
    exact hn.trans_le ((mul_le_mul_of_nonneg_left hub ((sq_nonneg (K:ℝ)).trans hb.le)).trans
      (by ring_nf; exact le_rfl))

end PatchArea

/-- A locally finite Hausdorff carrier with a strong tangent two-plane
at every point has unit area density almost everywhere. The proof
compares each Borel piece with its projection and then sends the
distortion to one. -/
public theorem ae_unit_area_density_of_strong_tangent {A : Set E} (hA : MeasurableSet A)
    [IsFiniteMeasureOnCompacts ((μHE[2] : Measure E).restrict A)]
    (ht : ∀ x ∈ A, ∃ P, HasStrongSurfaceTangent A x P) :
    let ν := (μHE[2] : Measure E).restrict A
    ∀ᵐ x ∂ν, Tendsto (fun r ↦ ν.real (Metric.ball x r) / (Real.pi * r^2))
      (𝓝[>] 0) (𝓝 1) := by
  intro ν
  let bound (x : E) (k : ℝ) :=
    (∀ a < (k^2)⁻¹, ∀ᶠ r in 𝓝[>] (0:ℝ),
      a < ν.real (Metric.ball x r) / (Real.pi * r^2)) ∧
    (∀ b > k^2, ∀ᶠ r in 𝓝[>] (0:ℝ),
      ν.real (Metric.ball x r) / (Real.pi * r^2) < b)
  have hbound (k : ℝ) (hk : 1 < k) : ∀ᵐ x ∂ν, bound x k := by
    obtain ⟨ι,hι,B,L,hcov,hproj⟩ := exists_countable_projection_patches_of_strong_tangent hA ht hk
    let K : ℝ≥0 := ⟨k, (zero_lt_one.trans hk).le⟩
    have h (i : ι) : ∀ᵐ x ∂ν, x ∈ B i → bound x k := by
      rw [← ae_restrict_iff' (hproj i).1]
      have hsub : B i ⊆ A := (subset_iUnion B i).trans hcov.subset
      exact ae_area_density_bounds_on_patch hsub (hproj i).1 (hproj i).2.1
        (show 0 < K from zero_lt_one.trans hk) (hproj i).2.2
    filter_upwards [ae_all_iff.mpr h, ae_restrict_mem (μ := (μHE[2] : Measure E)) hA] with x hx hxA
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcov.symm.subset hxA)
    exact hx i hi
  obtain ⟨k,_,hk,hlim⟩ := exists_seq_strictAnti_tendsto (1:ℝ)
  have hu : Tendsto (fun i ↦ (k i)^2) atTop (𝓝 1) := by simpa using hlim.pow 2
  have hl : Tendsto (fun i ↦ ((k i)^2)⁻¹) atTop (𝓝 1) := by
    simpa using hu.inv₀ one_ne_zero
  filter_upwards [ae_all_iff.mpr (fun i ↦ hbound (k i) (hk i))] with x hx
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨i,hi⟩ := (hl.eventually_const_lt ha).exists
    exact (hx i).1 a hi
  · intro b hb
    obtain ⟨i,hi⟩ := (hu.eventually_lt_const hb).exists
    exact (hx i).2 b hi

end LeanGeometry.Ilmanen1995
