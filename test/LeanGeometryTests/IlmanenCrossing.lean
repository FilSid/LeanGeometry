module

import LeanGeometry.Ilmanen1995.MaterialCutsAtDensity
import LeanGeometry.Ilmanen1995.NestedUnitLimits
import LeanGeometry.Ilmanen1995.SmoothGraphLocus
import LeanGeometry.Ilmanen1995.UnitComponentSmoothGraphs
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Tactic.Positivity

/-! # A pair of transverse planes with no single tangent at the origin

This tests the normalized slice-limit theorem, including the extraction of
non-flat tangent varifolds. It does not assume a value for the capped genus.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function Huisken1990 MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "mod" => 𝓘(ℝ, Plane)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

namespace TwoPlanes

local notation "Sheets" => Plane ⊕ Plane

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private noncomputable def L : Plane ≃L[ℝ] ℂ := Complex.equivRealProdCLM.symm

private noncomputable def G (T : ℂ →ₗᵢ[ℝ] E) : Plane →L[ℝ] E :=
  T.toContinuousLinearMap.comp L.toContinuousLinearMap

private noncomputable def C (i : ℕ) : OpenPartialHomeomorph Sheets Plane :=
  if i = 0 then (OpenPartialHomeomorph.refl Plane).lift_openEmbedding IsOpenEmbedding.inl
  else (OpenPartialHomeomorph.refl Plane).lift_openEmbedding IsOpenEmbedding.inr

private def I (i : ℕ) : Plane → Sheets := if i = 0 then Sum.inl else Sum.inr

private theorem target (i : ℕ) : (C i).target = univ := by
  unfold C
  split <;> rfl

private theorem symm (i : ℕ) : ((C i).symm : Plane → Sheets) = I i := by
  unfold C I
  split <;> rfl

private theorem source (i : ℕ) : (C i).source = range (I i) := by
  unfold C I
  split <;> simp [OpenPartialHomeomorph.lift_openEmbedding_source]

private theorem cover (m : Sheets) : ∃ i, m ∈ (C i).source := by
  cases m with
  | inl z => exact ⟨0,by rw [source]; exact ⟨z,rfl⟩⟩
  | inr z => exact ⟨1,by rw [source]; exact ⟨z,rfl⟩⟩

private theorem chartSmooth (i : ℕ) : ContMDiffOn mod mod ∞ (C i).symm (C i).target := by
  rw [symm]
  unfold I
  split
  · exact ContMDiff.inl.contMDiffOn
  · exact ContMDiff.inr.contMDiffOn

private theorem transitions (i j : ℕ) :
    ContDiffOn ℝ 2 ((C i).symm.trans (C j)) ((C i).symm.trans (C j)).source := by
  refine contDiff_id.contDiffOn.congr ?_
  intro z hz
  have h := hz.2
  change (C i).symm z ∈ (C j).source at h
  rw [source,symm] at h
  have hij : I i = I j := by
    unfold I at *
    split at h <;> split at h <;> simp_all
  change C j ((C i).symm z) = z
  rw [symm,hij,← symm j]
  exact (C j).right_inv (by rw [target]; trivial)

private noncomputable def F (T U : ℂ →ₗᵢ[ℝ] E) : Sheets → E := Sum.elim (G T) (G U)

private theorem proper (T U : ℂ →ₗᵢ[ℝ] E) : IsProperMap (F T U) := by
  refine isProperMap_iff_isCompact_preimage.mpr
    ⟨(G T).continuous.sumElim (G U).continuous,?_⟩
  intro K hk
  have hG (A : ℂ →ₗᵢ[ℝ] E) : IsProperMap (G A) :=
    A.isometry.isClosedEmbedding.isProperMap.comp L.toHomeomorph.isProperMap
  rw [show F T U ⁻¹' K =
    Sum.inl '' (G T ⁻¹' K) ∪ Sum.inr '' (G U ⁻¹' K) by
    ext z
    cases z <;> simp [F]]
  exact (((hG T).isCompact_preimage hk).image continuous_inl).union
    (((hG U).isCompact_preimage hk).image continuous_inr)

private theorem basis_eq : (fun i ↦ L (frame i)) = ⇑Complex.orthonormalBasisOneI := by
  rw [Complex.coe_orthonormalBasisOneI]
  apply funext
  rw [Fin.forall_fin_two]
  simp [L,Complex.equivRealProdCLM_symm_apply]

private theorem ortho (T : ℂ →ₗᵢ[ℝ] E) :
    Orthonormal ℝ (fun i ↦ G T (frame i)) := by
  change Orthonormal ℝ (T ∘ (fun i ↦ L (frame i)))
  rw [basis_eq,orthonormal_iff_ite]
  intro i j
  rw [comp_apply,comp_apply,T.inner_map_map]
  exact orthonormal_iff_ite.mp Complex.orthonormalBasisOneI.orthonormal i j

private theorem chart (T U : ℂ →ₗᵢ[ℝ] E) (i : ℕ) :
    F T U ∘ I i = G (if i = 0 then T else U) := by
  unfold I
  split <;> rfl

private noncomputable def area : Measure Sheets :=
  volume.map Sum.inl + volume.map Sum.inr

local instance : BorelSpace Sheets := by
  refine ⟨le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)⟩
  · intro s hs
    obtain ⟨hl,hr⟩ := measurableSet_sum_iff.mp hs
    let : MeasurableSpace Sheets := borel _
    let : BorelSpace Sheets := ⟨rfl⟩
    have h : Sum.inl '' (Sum.inl ⁻¹' s) ∪ Sum.inr '' (Sum.inr ⁻¹' s) = s := by
      rw [image_preimage_eq_inter_range,image_preimage_eq_inter_range,
        ← inter_union_distrib_left,range_inl_union_range_inr,inter_univ]
    rw [← h]
    exact (IsOpenEmbedding.inl.measurableEmbedding.measurableSet_image.mpr hl).union
      (IsOpenEmbedding.inr.measurableEmbedding.measurableSet_image.mpr hr)
  · intro s hs
    exact measurableSet_sum_iff.mpr
      ⟨(IsOpen.preimage continuous_inl hs).measurableSet,
       (IsOpen.preimage continuous_inr hs).measurableSet⟩

private theorem area_compact : IsFiniteMeasureOnCompacts area := by
  constructor
  intro K hK
  rw [area,add_apply,Measure.map_apply measurable_inl hK.measurableSet,
    Measure.map_apply measurable_inr hK.measurableSet]
  exact ENNReal.add_lt_top.mpr
    ⟨(IsClosedEmbedding.inl.isProperMap.isCompact_preimage hK).measure_lt_top,
     (IsClosedEmbedding.inr.isProperMap.isCompact_preimage hK).measure_lt_top⟩

private theorem area_chart (T U : ℂ →ₗᵢ[ℝ] E) (i : ℕ) :
    area.restrict (C i).source =
      (volume.withDensity (coareaAreaDensity (F T U ∘ I i) (C i).target)).map (I i) := by
  have hd (A : ℂ →ₗᵢ[ℝ] E) (z : Plane) : surfaceDensity (G A) frame z = 1 := by
    simp only [surfaceDensity,(G A).fderiv,Matrix.gram_eq_one_iff_orthonormal.mpr (ortho A),
      Matrix.det_one,Real.sqrt_one]
  rw [source,chart,target]
  simp only [coareaAreaDensity,indicator_univ,hd,ENNReal.ofReal_one,
    ← Pi.one_def,withDensity_one]
  rw [area,Measure.restrict_add]
  unfold I
  split
  · rw [Measure.restrict_map measurable_inl measurableSet_range_inl,
      Measure.restrict_map measurable_inr measurableSet_range_inl]
    simp
  · rw [Measure.restrict_map measurable_inl measurableSet_range_inr,
      Measure.restrict_map measurable_inr measurableSet_range_inr]
    simp

private noncomputable def S (T U : ℂ →ₗᵢ[ℝ] E) : ProperImmersedSurfaceSlice Sheets E where
  charts := C
  inverse := I
  cover := cover
  position := F T U
  proper := proper T U
  chartSmooth := chartSmooth
  inverseMeasurable := by
    intro i
    unfold I
    split
    · exact measurable_inl
    · exact measurable_inr
  inverse_eq := fun i ↦ by rw [symm]; exact fun _ _ ↦ rfl
  transitions := transitions
  smooth := fun i ↦ by rw [chart]; exact (G _).contDiff.contDiffOn
  frameIndependent := fun i z _ ↦ by
    rw [chart,(G _).fderiv]
    exact (ortho _).linearIndependent
  area := area
  area_compact_finite := area_compact
  area_chart := area_chart T U

private theorem dG (A : ℂ →ₗᵢ[ℝ] E) : fderiv ℝ (G A) = fun _ ↦ G A :=
  funext fun _ ↦ (G A).fderiv

variable [FiniteDimensional ℝ E]

private theorem hMean (T U : ℂ →ₗᵢ[ℝ] E) : (S T U).meanCurvature = fun _ ↦ 0 := by
  funext m
  let X := S T U
  obtain ⟨i,hi⟩ := X.cover m
  have hm := materialMeanCurvature_eq_chart X.charts X.inverse X.cover X.position
    X.inverse_eq X.transitions X.smooth X.frameIndependent hi
  refine hm.trans ?_
  change chartMeanCurvatureVector (F T U ∘ I i) frame (C i m) = (0:E)
  rw [chart]
  simp [chartMeanCurvatureVector,dG]

private theorem hCurv (T U : ℂ →ₗᵢ[ℝ] E) : (S T U).secondFundamentalSq = fun _ ↦ 0 := by
  apply ProperImmersedSurfaceSlice.secondFundamentalSq_eq_of_chart_formula
  intro i z _
  change (0:ℝ) = chartSecondFundamentalSq (F T U ∘ I i) (Module.Basis.finTwoProd ℝ) z
  rw [chart]
  simp [chartSecondFundamentalSq,chartNormalHessian,dG]

private theorem hNormal (T U : ℂ →ₗᵢ[ℝ] E) (m : Sheets) : (S T U).normalPosition m = 0 := by
  let X := S T U
  obtain ⟨i,hi⟩ := X.cover m
  have hm : X.position m = (X.position ∘ X.inverse i) (X.charts i m) := by
    rw [comp_apply,X.inverse_eq i ((X.charts i).map_source hi),(X.charts i).left_inv hi]
  change X.position m - (X.tangentPlane m).val (X.position m) = 0
  rw [X.tangentPlane_val_eq_chart_range_starProjection hi,sub_eq_zero,eq_comm,
    Submodule.starProjection_eq_self_iff]
  refine ⟨X.charts i m,?_⟩
  rw [hm]
  change fderiv ℝ (F T U ∘ I i) _ _ = (F T U ∘ I i) _
  rw [chart,dG]

private theorem hDef (T U : ℂ →ₗᵢ[ℝ] E) (R : ℝ) : (S T U).defectLIntegral 1 R = 0 := by
  simp [ProperImmersedSurfaceSlice.defectLIntegral,ProperImmersedSurfaceSlice.residual,
    hMean,hNormal]

variable [MeasurableSpace E]

private theorem hEnergy (T U : ℂ →ₗᵢ[ℝ] E) : (S T U).curvatureEnergyMeasure = 0 := by
  simp [ProperImmersedSurfaceSlice.curvatureEnergyMeasure,hCurv,← Pi.zero_def]

variable [BorelSpace E]

private theorem integral (T U : ℂ →ₗᵢ[ℝ] E) :
    IsIntegralSurfaceVarifold (S T U).varifold ∧
      IsWeakStaticSurfaceShrinker (S T U).varifold ∧
      ∃ θ, HasIntegralPlaneTangents (S T U).varifold θ ∧
        ∃ A τ, HasSurfaceTangentGraph (S T U).varifold A θ τ := by
  let X := S T U
  let := X.isFiniteMeasureOnCompacts_varifold
  have hv : VagueMeasureTendsto (fun _ : ℕ ↦ X.varifold) atTop X.varifold :=
    fun _ _ _ ↦ tendsto_const_nhds
  have he : VagueMeasureTendsto (fun _ : ℕ ↦ X.curvatureEnergyMeasure) atTop 0 := by
    simp only [X,hEnergy]
    exact fun _ _ _ ↦ tendsto_const_nhds
  have hd (R : ℝ) (_ : 0 < R) :
      Tendsto (fun _ : ℕ ↦ X.defectLIntegral 1 R) atTop (𝓝 0) := by
    simp only [X,hDef]
    exact tendsto_const_nhds
  have hw := isWeakStaticSurfaceShrinker_of_vague_materialDefect
    (fun _ ↦ X) (fun _ ↦ 1) hv tendsto_const_nhds hd
  have h3 (_ i : ℕ) :
      ContDiffOn ℝ 3 (X.position ∘ X.inverse i) (X.charts i).target := by
    change ContDiffOn ℝ 3 (F T U ∘ I i) _
    rw [chart]
    exact (G _).contDiff.contDiffOn
  obtain ⟨A,θ,τ,hg,hi,ht⟩ := exists_integral_tangent_graph_of_vague_unit_defect
    (fun _ ↦ X) h3 hv he hd hw
  exact ⟨hi,hw,θ,ht,A,τ,hg⟩

private theorem ball (T U : ℂ →ₗᵢ[ℝ] E) (r : ℝ) (hr : 0 < r) :
    surfaceVarifoldMass (S T U).varifold (Metric.ball 0 r) =
      ENNReal.ofReal (2 * (Real.pi*r^2)) := by
  have hv (A : ℂ →ₗᵢ[ℝ] E) :
      volume (G A ⁻¹' (Metric.ball 0 r)) = ENNReal.ofReal (Real.pi*r^2) := by
    have he : G A ⁻¹' Metric.ball 0 r = L ⁻¹' Metric.ball 0 r := by
      ext z
      change A (L z) ∈ Metric.ball 0 r ↔ L z ∈ Metric.ball 0 r
      simp [Metric.mem_ball]
    have h := Complex.volume_preserving_equiv_real_prod.symm.measure_preimage
      (Metric.isOpen_ball (x := (0:ℂ)) (ε := r)).measurableSet.nullMeasurableSet
    rw [he]
    change volume (Complex.measurableEquivRealProd.symm ⁻¹' Metric.ball 0 r) = _
    rw [h,Complex.volume_ball,ENNReal.ofReal_mul Real.pi_nonneg,ENNReal.ofReal_pow hr.le,
      ← NNReal.coe_real_pi,ENNReal.ofReal_coe_nnreal,mul_comm]
  rw [ProperImmersedSurfaceSlice.surfaceVarifoldMass_eq,
    Measure.map_apply (S T U).proper.continuous.measurable Metric.isOpen_ball.measurableSet]
  have hm : MeasurableSet (F T U ⁻¹' Metric.ball 0 r) :=
    (S T U).proper.continuous.measurable Metric.isOpen_ball.measurableSet
  change area (F T U ⁻¹' Metric.ball 0 r) = _
  rw [area,add_apply,Measure.map_apply measurable_inl hm,
    Measure.map_apply measurable_inr hm]
  change volume (G T ⁻¹' Metric.ball 0 r) + volume (G U ⁻¹' Metric.ball 0 r) = _
  rw [hv,hv,← ENNReal.ofReal_add (by positivity) (by positivity),two_mul]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem fixes {A : Set E} {P : SurfacePlane E} (h : HasStrongSurfaceTangent A 0 P)
    {z : E} (hz : ∀ t : ℝ, t • z ∈ A) : P.val z = z := by
  by_contra hn
  have h0 : 0 < ‖z‖ := norm_pos_iff.mpr fun he ↦ hn (by rw [he,map_zero])
  have hd : 0 < ‖z - P.val z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hn))
  let ε := (‖z - P.val z‖ / ‖z‖) / 2
  have hε : 0 < ε := half_pos (div_pos hd h0)
  have ht : Tendsto (fun t : ℝ ↦ t • z) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)).smul_const z
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hc⟩ := (hp.and (ht.eventually (h ε hε))).exists
  have he := hc (hz t)
  rw [sub_zero,map_smul,← smul_sub,norm_smul,norm_smul,mul_left_comm] at he
  exact ((lt_div_iff₀ h0).mp (half_lt_self (div_pos hd h0))).not_ge
    (le_of_mul_le_mul_left he (norm_pos_iff.mpr (ne_of_gt ht)))

local notation "Z" => WithLp 2 (ℂ × ℂ)

private noncomputable def T : ℂ →ₗᵢ[ℝ] Z where
  toLinearMap := (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ).symm.toLinearEquiv.toLinearMap.comp
    (LinearMap.inl ℝ ℂ ℂ)
  norm_map' z := by
    change ‖WithLp.toLp 2 (z, (0:ℂ))‖ = ‖z‖
    rw [WithLp.prod_norm_eq_of_L2]
    simp [Real.sqrt_sq (norm_nonneg _)]

private noncomputable def U : ℂ →ₗᵢ[ℝ] Z where
  toLinearMap := (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ).symm.toLinearEquiv.toLinearMap.comp
    (LinearMap.inr ℝ ℂ ℂ)
  norm_map' z := by
    change ‖WithLp.toLp 2 ((0:ℂ), z)‖ = ‖z‖
    rw [WithLp.prod_norm_eq_of_L2]
    simp [Real.sqrt_sq (norm_nonneg _)]

private theorem origin : (0 : Z) ∈ (surfaceVarifoldMass (S T U).varifold).support := by
  rw [(S T U).support_surfaceVarifoldMass_eq_range]
  exact ⟨Sum.inl 0, (G T).map_zero⟩

private theorem noPlane (P : SurfacePlane Z) :
    ¬HasStrongSurfaceTangent (surfaceVarifoldMass (S T U).varifold).support 0 P := by
  rw [(S T U).support_surfaceVarifoldMass_eq_range]
  intro h
  have hl (z : ℂ) : P.val (T z) = T z := by
    refine fixes h fun t ↦ ⟨Sum.inl (L.symm (t • z)),?_⟩
    change T (L (L.symm (t • z))) = _
    rw [L.apply_symm_apply,map_smul]
  have hr (z : ℂ) : P.val (U z) = U z := by
    refine fixes h fun t ↦ ⟨Sum.inr (L.symm (t • z)),?_⟩
    change U (L (L.symm (t • z))) = _
    rw [L.apply_symm_apply,map_smul]
  obtain ⟨K,hK,hP⟩ := P.property
  have he : K = ⊤ := by
    refine top_unique fun y _ ↦ Submodule.starProjection_eq_self_iff.mp ?_
    have hy : T y.fst + U y.snd = y := by
      apply (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ).injective
      change (y.fst, (0:ℂ)) + (0, y.snd) = (y.fst,y.snd)
      simp
    rw [hP,← hy,map_add,hl,hr]
  rw [he,finrank_top,(WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ).toLinearEquiv.finrank_eq,
    Module.finrank_prod,Complex.finrank_real_complex] at hK
  contradiction

private theorem rescale {r : ℝ} (hr : 0 < r) :
    parabolicAreaRescale 0 r (surfaceVarifoldMass (S T U).varifold) =
      surfaceVarifoldMass (S T U).varifold := by
  have hd : Measurable (fun x : Z ↦ r⁻¹ • x) := (continuous_const_smul r⁻¹).measurable
  have h (A : ℂ →ₗᵢ[ℝ] Z) :
      ENNReal.ofReal (r⁻¹ ^ 2) • (volume.map (G A)).map (fun x ↦ r⁻¹ • x) =
        volume.map (G A) := by
    have hvol : (volume : Measure Plane).map L = volume :=
      Complex.volume_preserving_equiv_real_prod.symm.map_eq
    have hG : (volume : Measure Plane).map (G A) = volume.map A := by
      change volume.map (A ∘ L) = _
      rw [← Measure.map_map A.continuous.measurable L.continuous.measurable,hvol]
    rw [hG]
    have hm : Measurable (fun x : ℂ ↦ r⁻¹ • x) := (continuous_const_smul r⁻¹).measurable
    rw [Measure.map_map hd A.continuous.measurable,show
      (fun x ↦ r⁻¹ • x) ∘ A = A ∘ (fun x ↦ r⁻¹ • x) from
        funext fun x ↦ (A.map_smul _ x).symm,
      ← Measure.map_map A.continuous.measurable hm,
      Measure.map_addHaar_smul (volume : Measure ℂ) (inv_ne_zero hr.ne'),
      Complex.finrank_real_complex,Measure.map_smul _ A.continuous.measurable.aemeasurable,
      smul_smul,abs_of_pos (by positivity),← ENNReal.ofReal_mul (sq_nonneg _),
      mul_inv_cancel₀ (by positivity),ENNReal.ofReal_one,one_smul]
  rw [(S T U).surfaceVarifoldMass_eq]
  have hf : Measurable (F T U) := (proper T U).continuous.measurable
  change parabolicAreaRescale 0 r (area.map (F T U)) = area.map (F T U)
  rw [area,Measure.map_add _ _ hf,Measure.map_map hf measurable_inl,Measure.map_map hf measurable_inr]
  change parabolicAreaRescale 0 r (volume.map (G T) + volume.map (G U)) = _
  simp only [parabolicAreaRescale,sub_zero,Measure.map_add _ _ hd,smul_add,h]
  rfl

private theorem notSingle {V : Measure (SurfaceVarifoldPoint Z)} [V.Regular]
    {r : ℕ → ℝ} (hr : ∀ i, 0 < r i)
    (hv : VagueMeasureTendsto (fun i ↦
      parabolicSurfaceVarifoldRescale 0 (r i) (S T U).varifold) atTop V)
    (P : SurfacePlane Z) (c : ℝ≥0∞) : V ≠ c • P.markedArea := by
  let W := (S T U).varifold
  have ht := hv.surfaceVarifoldMass
  simp only [surfaceVarifoldMass_parabolicSurfaceVarifoldRescale,
    rescale (hr _)] at ht
  let := (S T U).isFiniteMeasureOnCompacts_varifold
  let : IsFiniteMeasureOnCompacts (surfaceVarifoldMass V) :=
    isFiniteMeasureOnCompacts_surfaceVarifoldMass V
  let : IsFiniteMeasureOnCompacts (surfaceVarifoldMass W) :=
    isFiniteMeasureOnCompacts_surfaceVarifoldMass W
  have hm : surfaceVarifoldMass W = surfaceVarifoldMass V :=
    VagueMeasureTendsto.unique (fun _ _ _ ↦ tendsto_const_nhds) ht
  intro he
  rw [he] at hm
  change surfaceVarifoldMass W = (c • P.markedArea).map Prod.fst at hm
  rw [Measure.map_smul _ measurable_fst.aemeasurable,
    SurfacePlane.markedArea,Measure.map_map measurable_fst
      (show Measurable (fun x : Z ↦ (x,P)) from measurable_id.prodMk measurable_const),
    show Prod.fst ∘ (fun x : Z ↦ (x,P)) = id from rfl,Measure.map_id] at hm
  apply noPlane P
  change HasStrongSurfaceTangent (surfaceVarifoldMass W).support 0 P
  rw [hm]
  have hc : IsClosed {x | P.val x = x} := isClosed_eq P.val.continuous continuous_id
  have hs : (c • P.area).support ⊆ {x | P.val x = x} := by
    apply Measure.support_subset_of_isClosed hc
    rw [mem_ae_iff,smul_apply,SurfacePlane.area,Measure.restrict_apply hc.measurableSet.compl,
      compl_inter_self,measure_empty,smul_zero]
  intro ε hε
  filter_upwards with z hz
  have he' : P.val z = z := hs hz
  rw [sub_zero,he',sub_self,norm_zero]
  exact mul_nonneg hε.le (norm_nonneg _)

-- A test of the slice-limit theorem. Neither an a priori density nor
-- a formula for the limiting marked varifold is supplied.
example :
    let W := (S T U).varifold
    (0:Z) ∈ (surfaceVarifoldMass W).support ∧
    (∀ P, ¬HasStrongSurfaceTangent (surfaceVarifoldMass W).support 0 P) ∧
    IsIntegralSurfaceVarifold W ∧
    ∃ θ, HasIntegralPlaneTangents W θ ∧ θ 0 = 2 ∧
      ∀ r : ℕ → ℝ, (∀ i, 0 < r i) → Tendsto r atTop (𝓝 0) →
        ∃ (φ : ℕ → ℕ) (V : Measure (SurfaceVarifoldPoint Z)),
          StrictMono φ ∧ V.Regular ∧
          VagueMeasureTendsto (fun i ↦ parabolicSurfaceVarifoldRescale 0 (r (φ i)) W) atTop V ∧
          IsIntegralPlaneSum V 2 ∧ ∀ (P : SurfacePlane Z) (c : ℝ≥0∞), V ≠ c • P.markedArea := by
  obtain ⟨hi,_,θ,ht,_⟩ := integral T U
  obtain ⟨_,hl,ha⟩ := ht 0 origin
  have he : θ 0 = 2 := by
    refine tendsto_nhds_unique hl (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0 < r := hr
    rw [measureReal_def,ball T U r hr',ENNReal.toReal_ofReal (by positivity),
      mul_div_cancel_right₀ _ (by positivity)]
  refine ⟨origin,noPlane,hi,θ,ht,he,?_⟩
  intro r hr hz
  obtain ⟨φ,V,hφ,hV,hv,hplanes⟩ := (ha r hr hz).1
  rw [he] at hplanes
  exact ⟨φ,V,hφ,hV,hv,hplanes,notSingle (fun i ↦ hr (φ i)) hv⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem disk (A : ℂ →ₗᵢ[ℝ] E) (y : E) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), volume (G A ⁻¹' Metric.ball y r) =
      ENNReal.ofReal ((range A).indicator (fun _ ↦ (1:ℝ)) y * (Real.pi*r^2)) := by
  by_cases hy : y ∈ range A
  · rw [show (range A).indicator (fun _ ↦ (1:ℝ)) y = 1 from indicator_of_mem hy _]
    obtain ⟨x,rfl⟩ := hy
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0 < r := hr
    have he : G A ⁻¹' Metric.ball (A x) r = L ⁻¹' Metric.ball x r := by
      ext z
      change A (L z) ∈ Metric.ball (A x) r ↔ L z ∈ Metric.ball x r
      rw [Metric.mem_ball,Metric.mem_ball,A.isometry.dist_eq]
    have h := Complex.volume_preserving_equiv_real_prod.symm.measure_preimage
      (Metric.isOpen_ball (x := x) (ε := r)).measurableSet.nullMeasurableSet
    rw [he,one_mul]
    change volume (Complex.measurableEquivRealProd.symm ⁻¹' Metric.ball x r) = _
    rw [h,Complex.volume_ball,ENNReal.ofReal_mul Real.pi_nonneg,ENNReal.ofReal_pow hr'.le,
      ← NNReal.coe_real_pi,ENNReal.ofReal_coe_nnreal,mul_comm]
  · obtain ⟨s,hs,h⟩ := Metric.mem_nhds_iff.mp
      (A.isometry.isClosedEmbedding.isClosed_range.isOpen_compl.mem_nhds hy)
    filter_upwards [Ioo_mem_nhdsGT hs] with r hr
    have he : G A ⁻¹' Metric.ball y r = ∅ := eq_empty_of_forall_notMem fun z hz ↦
      h (Metric.ball_subset_ball hr.2.le hz) ⟨L z,rfl⟩
    rw [he,measure_empty,indicator_of_notMem hy,zero_mul,ENNReal.ofReal_zero]

open Classical in
private theorem sheets (A B : ℂ →ₗᵢ[ℝ] E) {θ : E → ℝ}
    (ht : HasIntegralPlaneTangents (S A B).varifold θ) (y : E)
    (hy : y ∈ (surfaceVarifoldMass (S A B).varifold).support) :
    θ y = (range A).indicator (fun _ ↦ (1:ℝ)) y + (range B).indicator (fun _ ↦ (1:ℝ)) y := by
  refine tendsto_nhds_unique (ht y hy).2.1 (tendsto_const_nhds.congr' ?_)
  filter_upwards [disk A y,disk B y,self_mem_nhdsWithin] with r ha hb hr
  have hr' : 0 < r := hr
  rw [measureReal_def,ProperImmersedSurfaceSlice.surfaceVarifoldMass_eq,
    Measure.map_apply (S A B).proper.continuous.measurable Metric.isOpen_ball.measurableSet]
  have hm : MeasurableSet (F A B ⁻¹' Metric.ball y r) :=
    (S A B).proper.continuous.measurable Metric.isOpen_ball.measurableSet
  change _ = (area (F A B ⁻¹' Metric.ball y r)).toReal / _
  rw [area,add_apply,Measure.map_apply measurable_inl hm,Measure.map_apply measurable_inr hm]
  change _ = (volume (G A ⁻¹' Metric.ball y r) + volume (G B ⁻¹' Metric.ball y r)).toReal / _
  have hp (L : ℂ →ₗᵢ[ℝ] E) : 0 ≤ (range L).indicator (fun _ ↦ (1:ℝ)) y :=
    indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have ha' := hp A
  have hb' := hp B
  rw [ha,hb,← ENNReal.ofReal_add (by positivity) (by positivity),← add_mul,
    ENNReal.toReal_ofReal (by positivity),mul_div_cancel_right₀ _ (by positivity)]

-- With two coincident sheets the multiplicity is everywhere two on
-- the support, and the chart describes the whole weighted patch.
example :
    let W := (S T T).varifold
    (0:Z) ∈ (surfaceVarifoldMass W).support ∧
    ∃ θ, HasIntegralPlaneTangents W θ ∧
      ∀ x ∈ (surfaceVarifoldMass W).support, θ x = 2 ∧ HasWeakShrinkerGraphAt W θ x ∧ HasSmoothShrinkerGraphAt W θ x := by
  obtain ⟨_,hw,θ,ht,A,τ,hg⟩ := integral T T
  have he (y : Z) (hy : y ∈ (surfaceVarifoldMass (S T T).varifold).support) : θ y = 2 := by
    rw [sheets T T ht y hy]
    rw [(S T T).support_surfaceVarifoldMass_eq_range] at hy
    have hm : y ∈ range T := by
      obtain ⟨z,rfl⟩ := hy
      cases z with
      | inl z => exact ⟨L z,rfl⟩
      | inr z => exact ⟨L z,rfl⟩
    rw [indicator_of_mem hm]
    norm_num
  refine ⟨?_,θ,ht,fun x hx ↦ ⟨he x hx,?_⟩⟩
  · rw [(S T T).support_surfaceVarifoldMass_eq_range]
    exact ⟨Sum.inl 0, (G T).map_zero⟩
  · have h := hw.exists_weak_graph_of_local_min hg ht hx
      (Eventually.of_forall fun y hy ↦ le_of_eq ((he x hx).trans (he y hy).symm))
    exact ⟨h,h.smooth⟩

-- Crossing sheets have the same central density, but no such graph
-- at the origin. Both punctured planes are covered by the theorem.
example :
    let W := (S T U).varifold
    ∃ θ, HasIntegralPlaneTangents W θ ∧ θ 0 = 2 ∧ ¬HasWeakShrinkerGraphAt W θ 0 ∧
      ¬HasSmoothShrinkerGraphAt W θ 0 ∧
      ∀ x ∈ (surfaceVarifoldMass W).support, x ≠ 0 → θ x = 1 ∧
        HasWeakShrinkerGraphAt W θ x ∧ HasSmoothShrinkerGraphAt W θ x := by
  obtain ⟨_,hw,θ,ht,A,τ,hg⟩ := integral T U
  let := (S T U).isFiniteMeasureOnCompacts_varifold
  have h0 : ¬HasWeakShrinkerGraphAt (S T U).varifold θ 0 := by
    intro h
    obtain ⟨P,hP,_⟩ := h.unique_tangent hw ht
    exact noPlane P ((hP _).mpr rfl)
  refine ⟨θ,ht,?_,h0,fun h ↦ h0 h.weak,?_⟩
  · rw [sheets T U ht 0 origin,indicator_of_mem (show 0 ∈ range T from ⟨0,T.map_zero⟩),
      indicator_of_mem (show 0 ∈ range U from ⟨0,U.map_zero⟩)]
    norm_num
  · intro x hx hx0
    have h1 : θ x = 1 := by
      rw [sheets T U ht x hx]
      have he (hT : x ∈ range T) (hU : x ∈ range U) : False := by
        obtain ⟨z,rfl⟩ := hT
        obtain ⟨w,hw⟩ := hU
        have hz : (0:ℂ) = z := congrArg (fun y : Z ↦ y.fst) hw
        exact hx0 (by rw [← hz,T.map_zero])
      rw [(S T U).support_surfaceVarifoldMass_eq_range] at hx
      obtain ⟨z,rfl⟩ := hx
      cases z with
      | inl z =>
        have hT : (S T U).position (Sum.inl z) ∈ range T := ⟨L z,rfl⟩
        rw [indicator_of_mem hT,indicator_of_notMem (he hT),add_zero]
      | inr z =>
        have hU : (S T U).position (Sum.inr z) ∈ range U := ⟨L z,rfl⟩
        rw [indicator_of_notMem (fun hT ↦ he hT hU),indicator_of_mem hU,zero_add]
    obtain ⟨_,_,_,hg'⟩ := hw.dense_weak_graphs hg ht
    have hs := (hg' x hx).2.2.mp ((hg' x hx).1 h1)
    exact ⟨h1,hs,hs.smooth⟩

open ProperImmersedSurfaceSlice

private theorem cuts (A B : ℂ →ₗᵢ[ℝ] E) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∃ r ∈ Ioo a (a*2),
      HasMaterialCutTopology ((S A B).position ⁻¹' Metric.closedBall 0 r)
        ((S A B).position ⁻¹' Metric.sphere 0 r) 2 := by
  let X := S A B
  let := X.isFiniteMeasureOnCompacts_varifold
  have hsm : ContMDiff mod 𝓘(ℝ, E) ∞ X.position :=
    (G A).contDiff.contMDiff.sumElim (G B).contDiff.contMDiff
  have hv : VagueMeasureTendsto (fun _ : ℕ ↦ X.varifold) atTop X.varifold :=
    fun _ _ _ ↦ tendsto_const_nhds
  have he : VagueMeasureTendsto (fun _ : ℕ ↦ X.curvatureEnergyMeasure) atTop 0 := by
    simp only [X,hEnergy]
    exact fun _ _ _ ↦ tendsto_const_nhds
  have hd : Tendsto (fun r ↦ (surfaceVarifoldMass X.varifold).real (Metric.ball 0 r) /
      (Real.pi*r^2)) (𝓝[>] 0) (𝓝 ((2:ℕ):ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0 < r := hr
    dsimp [X]
    rw [Measure.real,ball A B r hr',ENNReal.toReal_ofReal (by positivity),
      mul_div_cancel_right₀ _ (by positivity)]
  have hh := regular_cuts_of_vague_density (S := fun _ ↦ X) (fun _ ↦ hsm) hv he
    (by decide : 0 < (2:ℕ)) hd (L := 48) (by norm_num) (by simp; positivity)
  filter_upwards [hh] with a h
  obtain ⟨_,r,hr,_,ht⟩ := h.exists
  exact ⟨r,hr,ht⟩

-- This also counts the two material components when their images agree.
example : ∀ᶠ a : ℝ in 𝓝[>] 0, ∃ r ∈ Ioo a (a*2),
    HasMaterialCutTopology ((S T T).position ⁻¹' Metric.closedBall 0 r)
      ((S T T).position ⁻¹' Metric.sphere 0 r) 2 := cuts T T

-- At the crossing, a single support graph is impossible.
example : ∀ᶠ a : ℝ in 𝓝[>] 0, ∃ r ∈ Ioo a (a*2),
    HasMaterialCutTopology ((S T U).position ⁻¹' Metric.closedBall 0 r)
      ((S T U).position ⁻¹' Metric.sphere 0 r) 2 := cuts T U

-- The left sheet of an exactly doubled plane still has density one.
example :
    let X := S T T
    let O := range (Sum.inl : Plane → Sheets)
    Tendsto (fun r : ℝ ↦ X.area.real (O ∩ X.position ⁻¹' Metric.ball 0 r) / (Real.pi*r^2))
      (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun r : ℝ ↦ (surfaceVarifoldMass X.varifold).real (Metric.ball 0 r) / (Real.pi*r^2))
      (𝓝[>] 0) (𝓝 2) := by
  intro X O
  have ho : IsOpen O := IsOpenEmbedding.inl.isOpen_range
  have hc : IsClosed O := IsClosedEmbedding.inl.isClosed_range
  have hf : O ∩ X.position ⁻¹' {0} = {Sum.inl 0} := by
    ext w
    constructor
    · rintro ⟨⟨v,rfl⟩,h⟩
      have hv : T (L v) = 0 := h
      have h0 : v = 0 := L.injective (T.injective (by rw [hv,L.map_zero,T.map_zero]))
      rw [h0]
      rfl
    · rintro rfl
      exact ⟨⟨0,rfl⟩,show T (L 0) = 0 by simp⟩
  have h := X.tendsto_normalized_mass_on_open 0 ho zero_lt_one
    ((X.proper.isCompact_preimage (isCompact_closedBall _ _)).inter_left hc)
  rw [hf] at h
  refine ⟨by simpa using h,?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < r := hr
  dsimp [X]
  rw [Measure.real,ball T T r hr',ENNReal.toReal_ofReal (by positivity),
    mul_div_cancel_right₀ _ (by positivity)]

private theorem prepared (A B : ℂ →ₗᵢ[ℝ] E) :
    let X := S A B
    HasNestedMaterialCuts (fun _ ↦ X) 0 2 ∧
    Tendsto (fun r ↦ (surfaceVarifoldMass X.varifold).real (Metric.ball 0 r) /
      (Real.pi*r^2)) (𝓝[>] 0) (𝓝 ((2:ℕ):ℝ)) ∧
    ∀ R, 0 < R → Tendsto (fun _ : ℕ ↦ X.defectEnergy 1 R) atTop (𝓝 0) := by
  let X := S A B
  let := X.isFiniteMeasureOnCompacts_varifold
  have hsm : ContMDiff mod 𝓘(ℝ, E) ∞ X.position :=
    (G A).contDiff.contMDiff.sumElim (G B).contDiff.contMDiff
  have hv : VagueMeasureTendsto (fun _ : ℕ ↦ X.varifold) atTop X.varifold :=
    fun _ _ _ ↦ tendsto_const_nhds
  have he : VagueMeasureTendsto (fun _ : ℕ ↦ X.curvatureEnergyMeasure) atTop 0 := by
    simp only [X,hEnergy]
    exact fun _ _ _ ↦ tendsto_const_nhds
  have hd : Tendsto (fun r ↦ (surfaceVarifoldMass X.varifold).real (Metric.ball 0 r) /
      (Real.pi*r^2)) (𝓝[>] 0) (𝓝 ((2:ℕ):ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0 < r := hr
    dsimp [X]
    rw [Measure.real,ball A B r hr',ENNReal.toReal_ofReal (by positivity),
      mul_div_cancel_right₀ _ (by positivity)]
  have hh := nested_cuts_of_vague_density (S := fun _ ↦ X) (fun _ ↦ hsm) hv he
    (by decide : 0 < (2:ℕ)) hd (L := 48) (by norm_num) (by simp; positivity)
  have hE : ∀ R, 0 < R → Tendsto (fun _ : ℕ ↦ X.defectEnergy 1 R) atTop (𝓝 0) := by
    intro R _
    apply tendsto_defectEnergy_of_lintegral (fun _ ↦ X) 1 R
    simp only [X,hDef]
    exact tendsto_const_nhds
  exact ⟨hh,hd,hE⟩

-- Arbitrary error, both at a crossing and for coinciding images.
private theorem parts (A B : ℂ →ₗᵢ[ℝ] E) :
    ∀ b > Real.pi, ∀ᶠ a : ℝ in 𝓝[>] 0, ∃ r, (S A B).IsCoveringMaterialCut 0 a r 2 ∧
      ∀ c : ConnectedComponents ↥((S A B).position ⁻¹' Metric.closedBall 0 r),
        IsClosedEmbedding ((materialComponent c).domRestrict (S A B).position) ∧
        ∀ z ∈ Metric.closedBall (0:E) r, ∀ s ∈ Ioc (0:ℝ) r,
          (S A B).area.real (materialComponent c ∩ (S A B).position ⁻¹' Metric.ball z s) < b*s^2 := by
  let X := S A B
  let := X.isFiniteMeasureOnCompacts_varifold
  have hv : VagueMeasureTendsto (fun _ : ℕ ↦ X.varifold) atTop X.varifold :=
    fun _ _ _ ↦ tendsto_const_nhds
  obtain ⟨hh,hd,hE⟩ := prepared A B
  intro b hb
  filter_upwards [hh.embedded_components hv hd hE hb] with a ha
  obtain ⟨_,⟨r,hr⟩,hall⟩ := ha.exists
  exact ⟨r,hr,hall r hr⟩

example :
    ∀ b > Real.pi, ∀ᶠ a : ℝ in 𝓝[>] 0, ∃ r, (S T T).IsCoveringMaterialCut 0 a r 2 ∧
      ∀ c : ConnectedComponents ↥((S T T).position ⁻¹' Metric.closedBall 0 r),
        IsClosedEmbedding ((materialComponent c).domRestrict (S T T).position) ∧
        ∀ z ∈ Metric.closedBall (0:Z) r, ∀ s ∈ Ioc (0:ℝ) r,
          (S T T).area.real (materialComponent c ∩ (S T T).position ⁻¹' Metric.ball z s) < b*s^2 := parts T T

example :
    ∀ b > Real.pi, ∀ᶠ a : ℝ in 𝓝[>] 0, ∃ r, (S T U).IsCoveringMaterialCut 0 a r 2 ∧
      ∀ c : ConnectedComponents ↥((S T U).position ⁻¹' Metric.closedBall 0 r),
        IsClosedEmbedding ((materialComponent c).domRestrict (S T U).position) ∧
        ∀ z ∈ Metric.closedBall (0:Z) r, ∀ s ∈ Ioc (0:ℝ) r,
          (S T U).area.real (materialComponent c ∩ (S T U).position ⁻¹' Metric.ball z s) < b*s^2 := parts T U

private theorem limits (A B : ℂ →ₗᵢ[ℝ] E) :
    let W := (S A B).varifold
    ∃ θ, HasIntegralPlaneTangents W θ ∧ θ 0 = 2 ∧ ∀ η > 0,
      ∀ᶠ a : ℝ in 𝓝[>] 0, ∃ s ∈ Icc a (a*2), ∃ V : Fin 2 → Measure (SurfaceVarifoldPoint E),
        HasEmbeddedComponentSequence (fun _ ↦ S A B) 0 a s η V ∧
        HasLocalUnitComponents W θ 0 s V := by
  intro W
  let X := S A B
  let := X.isFiniteMeasureOnCompacts_varifold
  have hv : VagueMeasureTendsto (fun _ : ℕ ↦ X.varifold) atTop X.varifold :=
    fun _ _ _ ↦ tendsto_const_nhds
  obtain ⟨hh,hd,hE⟩ := prepared A B
  obtain ⟨_,_,θ,ht,_⟩ := integral A B
  have hp : (0:E) ∈ (surfaceVarifoldMass W).support := by
    unfold W
    rw [(S A B).support_surfaceVarifoldMass_eq_range]
    exact ⟨Sum.inl 0,(G A).map_zero⟩
  have hm := tendsto_nhds_unique (ht 0 hp).2.1 hd
  exact ⟨θ,ht,by simpa using hm,fun _ hη ↦ hh.exists_unit_limits hv hE ht hp hm hη⟩

-- There is no single graph at the crossing. Both separate limits
-- pass through it with unit density.
example :
    let W := (S T U).varifold
    ∃ θ, θ 0 = 2 ∧ ¬HasWeakShrinkerGraphAt W θ 0 ∧
      ∀ᶠ a : ℝ in 𝓝[>] 0, ∃ s ∈ Icc a (a*2), ∃ V : Fin 2 → Measure (SurfaceVarifoldPoint Z),
        HasLocalUnitComponents W θ 0 s V ∧
        ∀ j, Tendsto (fun r ↦ (surfaceVarifoldMass (V j)).real (Metric.ball 0 r) /
          (Real.pi*r^2)) (𝓝[>] 0) (𝓝 1) := by
  intro W
  obtain ⟨θ,ht,he,hv⟩ := limits T U
  let := (S T U).isFiniteMeasureOnCompacts_varifold
  refine ⟨θ,he,?_,?_⟩
  · intro h
    obtain ⟨P,hP,_⟩ := h.unique_tangent (integral T U).2.1 ht
    exact noPlane P ((hP _).mpr rfl)
  filter_upwards [hv 1 zero_lt_one] with a ha
  obtain ⟨s,hs,V,_,hc⟩ := ha
  refine ⟨s,hs,V,hc,fun j ↦ ?_⟩
  exact (hc.2.2.1 j).2.2 _ (Metric.mem_ball_self hc.1) (hc.2.2.1 j).1

-- Coincident images must count twice throughout the inner ball.
example :
    let W := (S T T).varifold
    ∃ θ, θ 0 = 2 ∧ ∀ᶠ a : ℝ in 𝓝[>] 0, ∃ s ∈ Icc a (a*2),
      ∃ V : Fin 2 → Measure (SurfaceVarifoldPoint Z),
        HasLocalUnitComponents W θ 0 s V ∧
        ∀ z ∈ Metric.ball (0:Z) s, z ∈ (surfaceVarifoldMass W).support →
          Nat.card {j // z ∈ (surfaceVarifoldMass (V j)).support} = 2 := by
  intro W
  obtain ⟨θ,ht,he,hv⟩ := limits T T
  refine ⟨θ,he,?_⟩
  filter_upwards [hv 1 zero_lt_one] with a ha
  obtain ⟨s,hs,V,_,hc⟩ := ha
  refine ⟨s,hs,V,hc,fun z hz hz' ↦ ?_⟩
  have hm := (hc.2.2.2 z hz).2 hz'
  rw [sheets T T ht z hz'] at hm
  have hmem : z ∈ range T := by
    unfold W at hz'
    rw [(S T T).support_surfaceVarifoldMass_eq_range] at hz'
    obtain ⟨w,rfl⟩ := hz'
    cases w with
    | inl x => exact ⟨L x,rfl⟩
    | inr x => exact ⟨L x,rfl⟩
  rw [indicator_of_mem hmem] at hm
  norm_num at hm
  exact_mod_cast hm.symm

-- At the transverse crossing, the total varifold W admits neither a weak nor
-- a smooth single-sheet shrinker graph at 0, yet every individual unit-density
-- component limit V j admits a smooth unit-multiplicity self-shrinker graph
-- patch on B_s(0), with distinct unique strong tangent planes at 0.
example :
    let W := (S T U).varifold
    ∃ θ, θ 0 = 2 ∧ ¬HasWeakShrinkerGraphAt W θ 0 ∧ ¬HasSmoothShrinkerGraphAt W θ 0 ∧
      ∀ᶠ a : ℝ in 𝓝[>] 0, ∃ s ∈ Icc a (a * 2),
        ∃ V : Fin 2 → Measure (SurfaceVarifoldPoint Z),
          HasLocalUnitComponents W θ 0 s V ∧
          (surfaceVarifoldMass W).support ∩ Metric.ball 0 s =
            ⋃ j, (surfaceVarifoldMass (V j)).support ∩ Metric.ball 0 s ∧
          (∀ j : Fin 2, HasUnitSmoothShrinkerGraphAt (V j) (Metric.ball 0 s) 0 ∧
            ∀ z ∈ (surfaceVarifoldMass (V j)).support ∩ Metric.ball 0 s,
              HasUnitSmoothShrinkerGraphAt (V j) (Metric.ball 0 s) z) ∧
          ∃ P₀ P₁ : SurfacePlane Z, P₀ ≠ P₁ ∧
            (∀ Q, HasStrongSurfaceTangent (surfaceVarifoldMass (V 0)).support 0 Q ↔ Q = P₀) ∧
            (∀ Q, HasStrongSurfaceTangent (surfaceVarifoldMass (V 1)).support 0 Q ↔ Q = P₁) := by
  intro W
  let := (S T U).isFiniteMeasureOnCompacts_varifold
  obtain ⟨hh, hd, hE⟩ := prepared T U
  obtain ⟨_, hw, θ, ht, A₀, τ, hg⟩ := integral T U
  have hv : VagueMeasureTendsto (fun _ : ℕ ↦ (S T U).varifold) atTop W :=
    fun _ _ _ ↦ tendsto_const_nhds
  have hm := tendsto_nhds_unique (ht 0 origin).2.1 hd
  have hnw : ¬HasWeakShrinkerGraphAt W θ 0 := by
    intro h
    obtain ⟨P, hP, _⟩ := h.unique_tangent hw ht
    exact noPlane P ((hP _).mpr rfl)
  refine ⟨θ, by simpa using hm, hnw, fun h ↦ hnw h.weak, ?_⟩
  filter_upwards [hh.exists_unit_limits hv hE ht origin hm zero_lt_one] with a ha
  obtain ⟨s, hs, V, _, hc⟩ := ha
  have hg₀ := hc.smooth_center_graph hg 0
  have hg₁ := hc.smooth_center_graph hg 1
  obtain ⟨_, p₀, _, G₀, h₀, hp₀, _, _, _, _, _, htan₀, _⟩ := hg₀.tangent_graph
  obtain ⟨_, p₁, _, G₁, h₁, hp₁, _, _, _, _, _, htan₁, _⟩ := hg₁.tangent_graph
  let P₀ := chartSurfacePlane G₀ (p₀ 0) (h₀.regular.2.2 (p₀ 0) hp₀).2.2.2
  let P₁ := chartSurfacePlane G₁ (p₁ 0) (h₁.regular.2.2 (p₁ 0) hp₁).2.2.2
  refine ⟨s, hs, V, hc, hc.support_inter_ball,
    fun j ↦ ⟨hc.smooth_center_graph hg j, fun _ hz ↦ hc.smooth_graph hg j hz⟩,
    P₀, P₁, ?_, htan₀, htan₁⟩
  intro hEq
  apply noPlane P₀
  have hst₀ : HasStrongSurfaceTangent (surfaceVarifoldMass (V 0)).support 0 P₀ :=
    (htan₀ P₀).mpr rfl
  have hst₁ : HasStrongSurfaceTangent (surfaceVarifoldMass (V 1)).support 0 P₀ :=
    hEq ▸ (htan₁ P₁).mpr rfl
  intro ε hε
  filter_upwards [hst₀ ε hε, hst₁ ε hε, Metric.ball_mem_nhds (0 : Z) hc.1] with z hz₀ hz₁ hzb hzW
  have hmem : z ∈ ⋃ j, (surfaceVarifoldMass (V j)).support ∩ Metric.ball 0 s := by
    rw [← hc.support_inter_ball]
    exact ⟨hzW, hzb⟩
  obtain ⟨j, hj, _⟩ := mem_iUnion.mp hmem
  rcases (Fin.exists_fin_two (p := fun j ↦ z ∈ (surfaceVarifoldMass (V j)).support)).mp ⟨j, hj⟩ with h0 | h1
  · exact hz₀ h0
  · exact hz₁ h1

-- Coincident doubled sheets also decompose into two unit-multiplicity smooth
-- self-shrinker graph patches on B_s(0), here sharing the same strong tangent plane.
example :
    let W := (S T T).varifold
    ∃ θ, θ 0 = 2 ∧ ∀ᶠ a : ℝ in 𝓝[>] 0, ∃ s ∈ Icc a (a * 2),
      ∃ V : Fin 2 → Measure (SurfaceVarifoldPoint Z),
        HasLocalUnitComponents W θ 0 s V ∧
        (∀ j : Fin 2, HasUnitSmoothShrinkerGraphAt (V j) (Metric.ball 0 s) 0) ∧
        Nat.card {j // (0 : Z) ∈ (surfaceVarifoldMass (V j)).support} = 2 ∧
        ∃ P : SurfacePlane Z, ∀ j : Fin 2, ∀ Q : SurfacePlane Z,
          HasStrongSurfaceTangent (surfaceVarifoldMass (V j)).support 0 Q ↔ Q = P := by
  intro W
  let := (S T T).isFiniteMeasureOnCompacts_varifold
  obtain ⟨hh, hd, hE⟩ := prepared T T
  obtain ⟨_, _, θ, ht, A₀, τ, hg⟩ := integral T T
  have hv : VagueMeasureTendsto (fun _ : ℕ ↦ (S T T).varifold) atTop W :=
    fun _ _ _ ↦ tendsto_const_nhds
  have hp : (0 : Z) ∈ (surfaceVarifoldMass W).support := by
    unfold W
    rw [(S T T).support_surfaceVarifoldMass_eq_range]
    exact ⟨Sum.inl 0, (G T).map_zero⟩
  have hm := tendsto_nhds_unique (ht 0 hp).2.1 hd
  have hθ0 : θ 0 = 2 := by simpa using hm
  let K : Submodule ℝ Z := LinearMap.range T.toLinearMap
  have hK_dim : Module.finrank ℝ K = 2 := by
    have hfr := LinearMap.finrank_range_of_inj T.injective
    have hc : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
    simpa [K, hc] using hfr
  let P : SurfacePlane Z := ⟨K.starProjection, K, hK_dim, rfl⟩
  have hPW : ∀ z ∈ (surfaceVarifoldMass W).support, P.val z = z := by
    intro z hz
    rw [show (surfaceVarifoldMass W).support = range (S T T).position from
      (S T T).support_surfaceVarifoldMass_eq_range] at hz
    obtain ⟨w, rfl⟩ := hz
    refine Submodule.starProjection_eq_self_iff.mpr ?_
    cases w with
    | inl x => exact ⟨L x, rfl⟩
    | inr x => exact ⟨L x, rfl⟩
  refine ⟨θ, hθ0, ?_⟩
  filter_upwards [hh.exists_unit_limits hv hE ht hp hm zero_lt_one] with a ha
  obtain ⟨s, hs, V, _, hc⟩ := ha
  refine ⟨s, hs, V, hc, fun j ↦ hc.smooth_center_graph hg j, ?_, P, ?_⟩
  · have hcount := (hc.2.2.2 0 (Metric.mem_ball_self hc.1)).2 hp
    rw [hθ0] at hcount
    exact_mod_cast hcount.symm
  · intro j
    obtain ⟨_, pⱼ, _, Gⱼ, hⱼ, hpⱼ, _, _, _, _, _, htanⱼ, _⟩ :=
      (hc.smooth_center_graph hg j).tangent_graph
    have hPⱼ : HasStrongSurfaceTangent (surfaceVarifoldMass (V j)).support 0 P := by
      intro ε hε
      filter_upwards [Metric.ball_mem_nhds (0 : Z) hc.1] with z hzb hzV
      have hzW : z ∈ (surfaceVarifoldMass W).support := by
        have hmem : z ∈ ⋃ i, (surfaceVarifoldMass (V i)).support ∩ Metric.ball 0 s :=
          mem_iUnion.mpr ⟨j, hzV, hzb⟩
        rw [← hc.support_inter_ball] at hmem
        exact hmem.1
      rw [sub_zero, hPW z hzW, sub_self, norm_zero]
      exact mul_nonneg hε.le (norm_nonneg z)
    have heq : P = chartSurfacePlane Gⱼ (pⱼ 0) (hⱼ.regular.2.2 (pⱼ 0) hpⱼ).2.2.2 :=
      (htanⱼ P).mp hPⱼ
    simpa [heq] using htanⱼ

end TwoPlanes

end LeanGeometry.Ilmanen1995
