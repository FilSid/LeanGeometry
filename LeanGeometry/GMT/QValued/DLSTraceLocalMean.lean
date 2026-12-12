module

public import LeanGeometry.GMT.QValued.DLSBoundaryDirichlet
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-! # Locality and cutoff stability of traces in mean

On a patch where two domains coincide, the restricted Hausdorff
measures agree, and all sufficiently small interior balls coincide.
In particular a cutoff supported in that patch transports zero mean
traces to the second domain, including on the exterior of the patch.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter TauCeti Set Metric
open scoped ContDiff Topology ENNReal

variable {m : ℕ} {Ω V : Opens (Source m)} {s : Set (Source m)}
  {w : W1p volume Ω 2} {v : W1p volume V 2} {a ψ : Source m → ℝ}

private theorem local_surface_le (hs : IsOpen s) (he : ∀ x ∈ s, x ∈ Ω ↔ x ∈ V) :
    (dlsBoundaryMeasure Ω).restrict s ≤ dlsBoundaryMeasure V := by
  unfold dlsBoundaryMeasure
  rw [Measure.restrict_restrict hs.measurableSet]
  apply Measure.restrict_mono _ le_rfl
  rw [Ω.isOpen.frontier_eq,V.isOpen.frontier_eq]
  intro x hx
  refine ⟨?_,fun h => hx.2.2 ((he x hx.1).mpr h)⟩
  have hsub : s ∩ (Ω : Set (Source m)) ⊆ V := fun y hy => (he y hy.1).mp hy.2
  exact closure_mono hsub (hs.inter_closure ⟨hx.1,hx.2.1⟩)

private theorem transfer_mean_on_patch {u z : Source m → ℝ}
    (hs : IsOpen s) (he : ∀ x ∈ s, x ∈ Ω ↔ x ∈ V)
    (hv : z =ᵐ[volume.restrict (s ∩ (V : Set (Source m)))] u)
    (ht : HasMeanTrace V (dlsBoundaryMeasure V) z a) :
    HasMeanTrace Ω ((dlsBoundaryMeasure Ω).restrict s) u a := by
  filter_upwards [ht.filter_mono (ae_mono (local_surface_le hs he)),
    ae_restrict_mem hs.measurableSet] with y hy hys
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hys)
  apply hy.congr'
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  have hr' : ball y r ⊆ s := (ball_subset_ball hr.2.le).trans hsub
  have heq : ball y r ∩ (Ω : Set (Source m)) = ball y r ∩ (V : Set (Source m)) := by
    ext x
    exact and_congr_right fun hx => he x (hr' hx)
  rw [heq]
  apply average_congr
  have hu : z =ᵐ[volume.restrict (ball y r ∩ (V : Set (Source m)))] u :=
    ae_restrict_of_ae_restrict_of_subset (inter_subset_inter_left _ hr') hv
  exact hu.fun_comp (fun b => |b - a y|)

/-- Transfer scalar trace existence from a model domain to an open
patch where the domains and function values agree. -/
theorem dls_local_mean_of_cutoff {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {w : W1p volume Ω p} {v : W1p volume V p} (hs : IsOpen s) (he : ∀ x ∈ s, x ∈ Ω ↔ x ∈ V)
    (hv : (W1p.valueL v : Source m → ℝ) =ᵐ[volume.restrict (s ∩ (V : Set (Source m)))]
      (W1p.valueL w : Source m → ℝ))
    (ha : MemLp a p (dlsBoundaryMeasure V))
    (ht : HasMeanTrace V (dlsBoundaryMeasure V) (W1p.valueL v) a) :
    MemLp a p ((dlsBoundaryMeasure Ω).restrict s) ∧
      HasMeanTrace Ω ((dlsBoundaryMeasure Ω).restrict s) (W1p.valueL w) a :=
  ⟨ha.mono_measure (local_surface_le hs he),transfer_mean_on_patch hs he hv ht⟩

private theorem mul_zero_mean (hw : HasMeanTrace Ω (dlsBoundaryMeasure Ω) (W1p.valueL w) 0)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    HasMeanTrace Ω (dlsBoundaryMeasure Ω) (fun x => ψ x * W1p.valueL w x) 0 := by
  obtain ⟨M,_,hM,_⟩ := (hψ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hc
  filter_upwards [hw] with y hy
  simp only [Pi.zero_apply,sub_zero] at hy ⊢
  have h := hy.const_mul M
  rw [mul_zero] at h
  refine squeeze_zero (fun _ => average_nonneg fun _ => abs_nonneg _) ?_ h
  intro r
  let A := ball y r ∩ (Ω : Set (Source m))
  have hfin : volume A ≠ ⊤ := ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
  let : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.mpr hfin
  have hi : IntegrableOn (W1p.valueL w) A :=
    ((Lp.memLp _).mono_measure (Measure.restrict_mono inter_subset_right le_rfl)).integrable
      (by norm_num)
  rw [← average_const_mul,setAverage_eq,setAverage_eq,smul_eq_mul,smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr measureReal_nonneg)
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
    (hi.abs.const_mul M)
  filter_upwards with x
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hM x) (abs_nonneg _)

/-- A zero-mean trace transfers globally after cutting off on a patch
of agreement. The cutoff vanishes near every boundary point off the
patch, even where the domains are unrelated. -/
theorem dls_zero_mean_of_cutoff (hs : IsOpen s) (he : ∀ x ∈ s, x ∈ Ω ↔ x ∈ V)
    (hw : HasMeanTrace Ω (dlsBoundaryMeasure Ω) (W1p.valueL w) 0)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (ht : tsupport ψ ⊆ s)
    (hv : (W1p.valueL v : Source m → ℝ) =ᵐ[volume.restrict (V : Set (Source m))]
      (fun x => ψ x * W1p.valueL w x)) :
    HasMeanTrace V (dlsBoundaryMeasure V) (W1p.valueL v) 0 := by
  suffices h : HasMeanTrace V (dlsBoundaryMeasure V) (fun x => ψ x * W1p.valueL w x) 0 from
    h.congr hv.symm EventuallyEq.rfl
  apply ae_of_ae_restrict_of_ae_restrict_compl s
  · exact transfer_mean_on_patch hs (fun x hx => (he x hx).symm)
      EventuallyEq.rfl (mul_zero_mean hw hψ hc)
  filter_upwards [ae_restrict_mem hs.measurableSet.compl] with y hy
  have hyt : y ∉ tsupport ψ := fun h => hy (ht h)
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp
    ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hyt)
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  have hz : (fun x => |ψ x * W1p.valueL w x - (0 : Source m → ℝ) y|)
      =ᵐ[volume.restrict (ball y r ∩ (V : Set (Source m)))] (fun _ => (0 : ℝ)) := by
    filter_upwards [ae_restrict_mem (isOpen_ball.inter V.isOpen).measurableSet] with x hx
    have hxt : x ∉ tsupport ψ := hsub (ball_subset_ball hr.2.le hx.1)
    rw [image_eq_zero_of_notMem_tsupport hxt,zero_mul,Pi.zero_apply,sub_zero,abs_zero]
  rw [average_congr hz]
  simp

end LeanGeometry.QValued
