module

public import LeanGeometry.GMT.QValued.DLSApproxConvex
public import LeanGeometry.GMT.QValued.DLSTraceChartGeometry
import TauCeti.Analysis.Sobolev.W1p.Restriction

/-! # Local pointwise estimates in volume-preserving Lipschitz charts -/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Filter Metric Set Topology Module TopologicalSpace
open TauCeti
open scoped ENNReal NNReal

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {ν : Measure F} [ν.IsAddHaarMeasure]
    {Ω V : Opens E} {U : Opens F}

/-- Control of differences on P by the two local gradient bounds.
Only the common null set may depend on the Sobolev function. -/
@[expose] def DLSHajlaszOn (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E) (P : Set E) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ w : W1p μ Ω 1, ∃ S : Set E,
    (∀ᵐ x ∂μ.restrict (Ω : Set E), x ∈ S) ∧
    ∀ x ∈ S ∩ P, ∀ y ∈ S ∩ P, ∀ L : ℝ, 0 ≤ L →
      DLSLocalGradient w x L → DLSLocalGradient w y L →
      |W1p.value w x - W1p.value w y| ≤ C * L * dist x y

private theorem pull_bound {e : F ≃ₜ E} (hmp : MeasurePreserving e ν μ)
    {K : ℝ≥0} (hK : 1 ≤ K) (hl : LipschitzWith K e) (h : e '' (U : Set F) ⊆ Ω)
    (hd : finrank ℝ F = finrank ℝ E) (w : W1p μ Ω 1) (v : W1p ν U 1)
    (hg : ∀ᵐ y ∂ν.restrict (U : Set F), ‖W1p.gradient v y‖ ≤ K * ‖W1p.gradient w (e y)‖)
    {x : F} {L : ℝ} (hx : DLSLocalGradient w (e x) L) :
    DLSLocalGradient v x ((K : ℝ)^(finrank ℝ E + 1) * L) := by
  intro r hr
  let B := (Ω : Set E) ∩ ball (e x) (K*r)
  have hi : (U : Set F) ∩ ball x r ⊆ e ⁻¹' B := by
    intro z hz
    have hk : 0 < (K : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hK)
    exact ⟨h (mem_image_of_mem _ hz.1),mem_ball.mpr
      ((hl.dist_le_mul z x).trans_lt (mul_lt_mul_of_pos_left (mem_ball.mp hz.2) hk))⟩
  have hpr : MeasurePreserving e (ν.restrict (e ⁻¹' B)) (μ.restrict B) :=
    hmp.restrict_preimage (Ω.isOpen.measurableSet.inter measurableSet_ball)
  have hb : Bornology.IsBounded B := isBounded_ball.subset inter_subset_right
  let : IsFiniteMeasure (μ.restrict B) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hint : IntegrableOn (fun y => ‖W1p.gradient w y‖) B μ :=
    (((Lp.memLp (W1p.gradient w)).mono_measure (Measure.restrict_mono
      (show B ⊆ Ω from inter_subset_left) le_rfl)).integrable (by simp)).norm
  have hcomp : IntegrableOn (fun y => ‖W1p.gradient w (e y)‖) (e ⁻¹' B) ν :=
    (hpr.integrable_comp_emb e.measurableEmbedding).mpr hint
  let : IsFiniteMeasure (ν.restrict ((U : Set F) ∩ ball x r)) :=
    isFiniteMeasure_restrict.mpr (isBounded_ball.subset inter_subset_right).measure_lt_top.ne
  have hu : IntegrableOn (fun y => ‖W1p.gradient v y‖) ((U : Set F) ∩ ball x r) ν :=
    (((Lp.memLp (W1p.gradient v)).mono_measure
      (Measure.restrict_mono inter_subset_left le_rfl)).integrable (by simp)).norm
  refine (integral_mono_ae hu ((hcomp.mono_set hi).const_mul (K : ℝ))
    (hg.filter_mono (ae_mono (Measure.restrict_mono inter_subset_left le_rfl)))).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (setIntegral_mono_set hcomp
    (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall hi)) K.coe_nonneg).trans ?_
  rw [hpr.integral_comp e.measurableEmbedding (fun y => ‖W1p.gradient w y‖)]
  have hk : 0 < (K : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hK)
  refine (mul_le_mul_of_nonneg_left (hx (K*r) (by positivity)) K.coe_nonneg).trans_eq ?_
  rw [hd,mul_pow,pow_succ]
  ring

private theorem chart_bound {e : F ≃ₜ E} (hmp : MeasurePreserving e ν μ)
    {K : ℝ≥0} (hK : 1 ≤ K) (hl : LipschitzWith K e) (hl' : LipschitzWith K e.symm)
    (hc : Convex ℝ (U : Set F)) (hb : Bornology.IsBounded (U : Set F))
    (hd : finrank ℝ F = finrank ℝ E)
    {P : Set E} (h : (Ω : Set E) ∩ P = e '' (U : Set F)) :
    DLSHajlaszOn μ Ω P := by
  let V : Opens E := ⟨e '' (U : Set F),e.isOpenMap _ U.isOpen⟩
  have hv : V ≤ Ω := by
    change e '' (U : Set F) ⊆ (Ω : Set E)
    rw [← h]; exact inter_subset_left
  have hu : (U : Set F) = e ⁻¹' (V : Set E) := (e.preimage_image _).symm
  have hp : MeasurePreserving e (ν.restrict (U : Set F)) (μ.restrict (V : Set E)) := by
    rw [hu]; exact hmp.restrict_preimage V.isOpen.measurableSet
  have hlp : LocallyLipschitzOn U e := hl.locallyLipschitz.locallyLipschitzOn
  have hdv : ∀ x ∈ (U : Set F), ‖fderiv ℝ e x‖ ≤ K :=
    fun _ _ => norm_fderiv_le_of_lipschitz ℝ hl
  obtain ⟨C,hC,H⟩ := dls_convex_hajlasz ν hc hb
  refine ⟨C * (K : ℝ)^(finrank ℝ E+1) * K,by positivity,fun w => ?_⟩
  let w' := W1p.restrictL hv w
  let v := W1p.compMeasurePreservingL hmp hu hlp hdv w'
  have hf : W1p.value v =ᵐ[ν.restrict (U : Set F)] fun x => W1p.value w (e x) :=
    (W1p.value_compMeasurePreservingL_ae hmp hu hlp hdv w').trans
      (hp.quasiMeasurePreserving.ae (W1p.value_restrictL_ae hv w))
  have hg : ∀ᵐ y ∂ν.restrict (U : Set F), ‖W1p.gradient v y‖ ≤ K * ‖W1p.gradient w (e y)‖ := by
    filter_upwards [W1p.gradient_compMeasurePreservingL_ae hmp hu hlp hdv w',
      hp.quasiMeasurePreserving.ae (W1p.gradient_restrictL_ae hv w),
      ae_restrict_mem U.isOpen.measurableSet] with y hy hgy hyU
    rw [hy,hgy]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.adjoint.norm_map _).trans_le
        (hdv y hyU)) (norm_nonneg _))
  obtain ⟨s,_,hs,hbound⟩ := H v
  let R := {x | e.symm x ∈ s ∧ W1p.value v (e.symm x) = W1p.value w x}
  have hr : ∀ᵐ x ∂μ.restrict (V : Set E), x ∈ R := by
    rw [← hp.map_eq,e.measurableEmbedding.ae_map_iff]
    simpa [R] using hs.and hf
  refine ⟨{x | x ∈ Ω ∧ (x ∈ P → x ∈ R)}, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,
      ae_restrict_of_ae ((ae_restrict_iff' V.isOpen.measurableSet).mp hr)] with x hx hxr
    exact ⟨hx,fun hxP => hxr (show x ∈ e '' (U : Set F) by rw [← h]; exact ⟨hx,hxP⟩)⟩
  intro x hx y hy L hL hxG hyG
  obtain ⟨hxS,hxv⟩ := hx.1.2 hx.2
  obtain ⟨hyS,hyv⟩ := hy.1.2 hy.2
  rw [← hxv, ← hyv]
  have hloc (z : E) (hz : DLSLocalGradient w z L) :=
    pull_bound hmp hK hl hv hd w v hg (x := e.symm z) (L := L) (by simpa using hz)
  refine (hbound _ hxS _ hyS _ (by positivity) (hloc x hxG) (hloc y hyG)).trans ?_
  exact (mul_le_mul_of_nonneg_left (hl'.dist_le_mul x y) (by positivity)).trans_eq (by ring)


private theorem convex_halfspace (n : ℕ) :
    Convex ℝ (normalHalfSpace (E := Source n) 0 : Set (WithLp 2 (ℝ × Source n))) := by
  intro x hx y hy a b ha hb hab
  replace hx : 0 < x.fst := (mem_normalHalfSpace 0 x).mp hx
  replace hy : 0 < y.fst := (mem_normalHalfSpace 0 y).mp hy
  apply (mem_normalHalfSpace 0 (a • x + b • y)).mpr
  change 0 < (a • x + b • y).fst
  rw [WithLp.add_fst,WithLp.smul_fst,WithLp.smul_fst,smul_eq_mul,smul_eq_mul]
  rcases ha.eq_or_lt with rfl|ha'
  · simpa [show b = 1 by linarith] using hy
  exact add_pos_of_pos_of_nonneg (mul_pos ha' hx) (mul_nonneg hb hy.le)

/-- Near each point in the closure of a Lipschitz domain there is a
patch on which the local gradient estimate controls scalar differences. -/
theorem dls_hajlasz_near {n : ℕ} {Ω : Opens (Source (n+1))}
    (h : HasDLSBoundaryCharts Ω) (z : Source (n+1)) (hz : z ∈ closure (Ω : Set (Source (n+1)))) :
    ∃ P : Set (Source (n+1)), IsOpen P ∧ z ∈ P ∧ DLSHajlaszOn volume Ω P := by
  by_cases hzΩ : z ∈ Ω
  · obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp Ω.isOpen z hzΩ
    refine ⟨ball z r, isOpen_ball,mem_ball_self hr,?_⟩
    exact chart_bound (U := ⟨ball z r,isOpen_ball⟩) (e := Homeomorph.refl _)
      (MeasurePreserving.id volume) le_rfl LipschitzWith.id LipschitzWith.id
      (convex_ball z r) isBounded_ball rfl
      (by simpa using (inter_eq_self_of_subset_right hsub))
  have hz' : z ∈ frontier (Ω : Set (Source (n+1))) :=
    ⟨hz,fun hz'' => hzΩ (interior_subset hz'')⟩
  obtain ⟨c,s,hs,hzs,hΩ⟩ := h z hz'
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp (hs.preimage c.e.continuous)
    (c.e.symm z) (by simpa using hzs)
  let B := ball (c.e.symm z) r
  let U : Opens (WithLp 2 (ℝ × Source n)) :=
    ⟨(normalHalfSpace (E := Source n) 0 : Set (WithLp 2 (ℝ × Source n))) ∩ B,
      (normalHalfSpace (E := Source n) 0).isOpen.inter isOpen_ball⟩
  have hd : finrank ℝ (WithLp 2 (ℝ × Source n)) = finrank ℝ (Source (n+1)) := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × Source n)).finrank_eq,finrank_prod,
      finrank_self,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin,add_comm]
  refine ⟨c.e '' B,c.e.isOpenMap _ isOpen_ball,⟨_,mem_ball_self hr,c.e.apply_symm_apply z⟩,
    chart_bound (U := U) c.mp c.one_le c.lip c.lip_symm
      ((convex_halfspace n).inter (convex_ball _ _)) (isBounded_ball.subset inter_subset_right)
      hd ?_⟩
  ext x
  constructor
  · rintro ⟨hx,y,hy,rfl⟩
    refine ⟨y,⟨?_,hy⟩,rfl⟩
    have hm := (hΩ _ (hsub hy)).mp hx
    simpa [mem_normalHalfSpace] using hm
  · rintro ⟨y,⟨hy,hB⟩,rfl⟩
    exact ⟨(hΩ _ (hsub hB)).mpr (by simpa [mem_normalHalfSpace] using hy), y,hB,rfl⟩

end LeanGeometry.QValued
