module

public import LeanGeometry.Ilmanen1995.RectifiableLowDefectLimit
public import LeanGeometry.Ilmanen1995.WeakDilationBrakke

/-! # A jointly measurable geometric tangent field on negative times

The parabolic zoom at the transported point differs only by a
reparametrization of its positive radius. This gives the same
calibrated coefficient in the jointly marked tangent and the weight.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]


/-- A spatial zoom at the transported center rescales the original radius. -/
public theorem parabolicSurfaceVarifoldRescale_dilated
    (W : Measure (SurfaceVarifoldPoint E)) (x : E) (r t : ℝ) :
    let a := Real.sqrt (-t)
    parabolicSurfaceVarifoldRescale (a • x) r (weakShrinkerDilatedVarifold W t) =
      parabolicSurfaceVarifoldRescale x (r/a) W := by
  intro a
  let F (q : SurfaceVarifoldPoint E) := (a • q.1,q.2)
  let G (q : SurfaceVarifoldPoint E) := (r⁻¹ • (q.1-a • x),q.2)
  have hF : Measurable F := (measurable_const.smul measurable_fst).prodMk measurable_snd
  have hG : Measurable G :=
    (measurable_const.smul (measurable_fst.sub_const _)).prodMk measurable_snd
  have he : weakShrinkerDilatedVarifold W t = ENNReal.ofReal (a^2) • W.map F := by
    simp only [weakShrinkerDilatedVarifold,parabolicSurfaceVarifoldRescale,inv_inv,sub_zero,F,a]
  have hcomp : G ∘ F =
      (fun q : SurfaceVarifoldPoint E ↦ ((r/a)⁻¹ • (q.1-x),q.2)) := by
    ext q
    · simp only [comp_apply,F,G,← smul_sub,smul_smul]
      rw [inv_div,div_eq_inv_mul]
    · rfl
  rw [he]
  change ENNReal.ofReal (r⁻¹ ^ 2) • (ENNReal.ofReal (a^2) • W.map F).map G = _
  rw [Measure.map_smul _ hG.aemeasurable,Measure.map_map hG hF,hcomp,smul_smul,
    ← ENNReal.ofReal_mul (sq_nonneg _),← mul_pow,parabolicSurfaceVarifoldRescale,inv_div,
    div_eq_inv_mul]

private theorem dilated_joint_eq_graph
    {W : Measure (SurfaceVarifoldPoint E)} {p : E → SurfacePlane E}
    (hp : Measurable p) (hgraph : W = (surfaceVarifoldMass W).map (fun y ↦ (y,p y)))
    {t : ℝ} (ht : t < 0) :
    let a := Real.sqrt (-t)
    weakShrinkerDilatedVarifold W t = (surfaceVarifoldMass (weakShrinkerDilatedVarifold W t)).map
      (fun x ↦ (x,p (a⁻¹ • x))) := by
  intro a
  have ha : 0 < a := Real.sqrt_pos.mpr (neg_pos.mpr ht)
  let Q (q : SurfaceVarifoldPoint E) := (a • q.1,q.2)
  have hQ : Measurable Q := (measurable_const.smul measurable_fst).prodMk measurable_snd
  have hm : Measurable (fun x : E ↦ (x,p (a⁻¹ • x))) :=
    measurable_id.prodMk (hp.comp (measurable_const.smul measurable_id))
  have he : weakShrinkerDilatedVarifold W t = ENNReal.ofReal (a^2) • W.map Q := by
    simp only [weakShrinkerDilatedVarifold,parabolicSurfaceVarifoldRescale,inv_inv,sub_zero,Q,a]
  rw [surfaceVarifoldMass_weakShrinkerDilatedVarifold,he,dilateAreaMeasure,
    Measure.map_smul _ hm.aemeasurable,
    Measure.map_map hm (show Measurable (fun x : E ↦ Real.sqrt (-t) • x) from
      measurable_const.smul measurable_id)]
  conv_lhs => rw [hgraph,Measure.map_map hQ
    (show Measurable (fun y : E ↦ (y,p y)) from measurable_id.prodMk hp)]
  simp only [comp_def,Q,inv_smul_smul₀ ha.ne',show Real.sqrt (-t) = a from rfl]

private theorem hasSurfaceTangentGraph_extension
    [Nonempty (SurfacePlane E)]
    {W : Measure (SurfaceVarifoldPoint E)} {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E}
    (hg : HasSurfaceTangentGraph W A θ τ) :
    ∃ p : E → SurfacePlane E, Measurable p ∧
      W = (surfaceVarifoldMass W).map (fun y ↦ (y,p y)) ∧
      ∀ᵐ x ∂surfaceVarifoldMass W, 0 < θ x ∧
        VagueMeasureTendsto (fun r ↦ parabolicSurfaceVarifoldRescale x r W) (𝓝[>] 0)
          ((ENNReal.ofReal (θ x) • (p x).area).map (fun z ↦ (z,p x))) := by
  obtain ⟨_,hA,_,hτ,hsub,hfull,_,_,_,_,hd,ht,_,hμ,hW⟩ := hg
  have he := MeasurableEmbedding.subtype_coe hA
  obtain ⟨p,hp,hpτ⟩ := he.exists_measurable_extend hτ (fun _ ↦ inferInstance)
  refine ⟨p,hp,?_,?_⟩
  · rw [← hμ,← hpτ] at hW
    refine hW.trans ?_
    have hm : Measurable (fun y : E ↦ (y,p y)) := measurable_id.prodMk hp
    rw [show (fun y : A ↦ (y.val,(p ∘ Subtype.val) y)) = (fun y : E ↦ (y,p y)) ∘
      Subtype.val from rfl,← Measure.map_map hm he.measurable,he.map_comap,Subtype.range_coe,
      Measure.restrict_eq_self_of_ae_mem hfull]
  · filter_upwards [hfull] with x hx
    refine ⟨(hd x).2.1.mpr (hsub hx),?_⟩
    have h : p x = τ ⟨x,hx⟩ := congrFun hpτ ⟨x,hx⟩
    rw [h]
    exact (ht ⟨x,hx⟩).2.2

/-- At every negative time the dilated varifold is a graph over its
weight, with full spatial and joint tangents there almost everywhere.
The field can be chosen jointly Borel. Nonemptiness of the Grassmannian
is used only for its extension off the full-measure carrier. -/
public theorem HasSurfaceTangentGraph.exists_dilated_tangent_field
    [Nonempty (SurfacePlane E)]
    {W : Measure (SurfaceVarifoldPoint E)} {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E}
    (hg : HasSurfaceTangentGraph W A θ τ) :
    ∃ P : ℝ → E → SurfacePlane E, Measurable (uncurry P) ∧ ∀ t < 0,
      let V := weakShrinkerDilatedVarifold W t
      let μ := surfaceVarifoldMass V
      V = μ.map (fun x ↦ (x,P t x)) ∧
      ∀ᵐ x ∂μ, let b := θ ((Real.sqrt (-t))⁻¹ • x)
               0 < b ∧
               VagueMeasureTendsto (fun r ↦ parabolicAreaRescale x r μ) (𝓝[>] 0)
                 (ENNReal.ofReal b • (P t x).area) ∧
               VagueMeasureTendsto (fun r ↦ parabolicSurfaceVarifoldRescale x r V)
                 (𝓝[>] 0) ((ENNReal.ofReal b • (P t x).area).map (fun z ↦ (z,P t x))) := by
  obtain ⟨p,hp,hgraph,hlim⟩ := hasSurfaceTangentGraph_extension hg
  let P (t : ℝ) (x : E) := p ((Real.sqrt (-t))⁻¹ • x)
  have hP : Measurable (uncurry P) :=
    hp.comp ((Real.continuous_sqrt.measurable.comp measurable_fst.neg).inv.smul measurable_snd)
  refine ⟨P,hP,?_⟩
  intro t ht V μ
  refine ⟨dilated_joint_eq_graph hp hgraph ht,?_⟩
  let a := Real.sqrt (-t)
  have ha : 0 < a := Real.sqrt_pos.mpr (neg_pos.mpr ht)
  have he : μ = ENNReal.ofReal (a^2) • (surfaceVarifoldMass W).map (fun x ↦ a • x) :=
    surfaceVarifoldMass_weakShrinkerDilatedVarifold W t
  have hm : MeasurableEmbedding (fun x : E ↦ a • x) :=
    (Homeomorph.smulOfNeZero a ha.ne').measurableEmbedding
  refine Eventually.filter_mono (show ae μ ≤ ae ((surfaceVarifoldMass W).map (fun x ↦ a • x))
    by rw [he]; exact Measure.ae_smul_measure_le _) (hm.ae_map_iff.mpr ?_)
  filter_upwards [hlim] with y hy
  have hscale : Tendsto (fun r : ℝ ↦ r/a) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_id (x := (0:ℝ)))).div_const a
    filter_upwards [self_mem_nhdsWithin] with r hr using div_pos hr ha
  have hv : VagueMeasureTendsto (fun r ↦ parabolicSurfaceVarifoldRescale (a • y) r V)
      (𝓝[>] 0) ((ENNReal.ofReal (θ y) • (p y).area).map (fun z ↦ (z,p y))) := by
    simp only [V,a,parabolicSurfaceVarifoldRescale_dilated]
    exact hy.2.comp hscale
  have hmg : Measurable (fun z : E ↦ (z,p y)) := measurable_id.prodMk measurable_const
  have hmass (ρ : Measure E) : surfaceVarifoldMass (ρ.map (fun z ↦ (z,p y))) = ρ := by
    rw [surfaceVarifoldMass,Measure.map_map measurable_fst hmg]
    exact Measure.map_id
  have hm' := hv.surfaceVarifoldMass
  simp only [surfaceVarifoldMass_parabolicSurfaceVarifoldRescale,hmass] at hm'
  simp only [P,show Real.sqrt (-t) = a from rfl,inv_smul_smul₀ ha.ne']
  exact ⟨hy.1,hm',hv⟩

end LeanGeometry.Ilmanen1995
