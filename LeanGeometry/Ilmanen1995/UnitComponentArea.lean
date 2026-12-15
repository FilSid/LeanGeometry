module

public import LeanGeometry.Ilmanen1995.UnitComponentLimits
import all LeanGeometry.Ilmanen1995.StrongTangentAreaDensity
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! # Unit Hausdorff area and the actual tangent marks for component limits -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {p z : E} {a r b s u δ : ℝ} {m : ℕ}
    {W : Measure (SurfaceVarifoldPoint E)} {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    {U : Set E}

private theorem area_of_unit_density {μ σ : Measure E}
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts σ]
    (hab : μ ≪ σ)
    (hu : ∀ᵐ x ∂σ, Tendsto (fun r ↦ σ.real (Metric.ball x r) / (Real.pi*r^2))
      (𝓝[>] 0) (𝓝 1))
    (hU : MeasurableSet U)
    (hd : ∀ x ∈ U, x ∈ μ.support → Tendsto (fun r ↦ μ.real (Metric.ball x r) /
      (Real.pi*r^2)) (𝓝[>] 0) (𝓝 1)) :
    μ.restrict U = σ.restrict (μ.support ∩ U) := by
  have hm : MeasurableSet μ.support := Measure.isClosed_support.measurableSet
  have he : μ.restrict U = μ.restrict (μ.support ∩ U) := by
    rw [inter_comm,← Measure.restrict_restrict hU,
      Measure.restrict_eq_self_of_ae_mem (μ := μ) (s := μ.support) Measure.support_mem_ae]
  rw [he]
  have h : (σ.withDensity (μ.rnDeriv σ)).restrict (μ.support ∩ U) =
      σ.restrict (μ.support ∩ U) := by
    rw [restrict_withDensity (hm.inter hU)]
    have he : μ.rnDeriv σ =ᵐ[σ.restrict (μ.support ∩ U)] (1 : E → ℝ≥0∞) := by
      filter_upwards [ae_restrict_mem (hm.inter hU),ae_restrict_of_ae hu,
        ae_restrict_of_ae (Measure.support_mem_ae (μ := σ)),
        ae_restrict_of_ae (Besicovitch.ae_tendsto_rnDeriv μ σ),
        ae_restrict_of_ae (Measure.rnDeriv_lt_top μ σ)] with x hx hv hs hr hf
      have h1 : Tendsto (fun r ↦ μ.real (Metric.ball x r) / σ.real (Metric.ball x r))
          (𝓝[>] 0) (𝓝 1) := by
        have ht := (hd x hx.2 hx.1).div hv one_ne_zero
        rw [div_one] at ht
        refine ht.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with r hr
        have hp : 0 < r := hr
        exact div_div_div_cancel_right₀ (by positivity : Real.pi*r^2 ≠ 0) _ _
      have h2 : Tendsto (fun r ↦ μ.real (Metric.ball x r) / σ.real (Metric.ball x r))
          (𝓝[>] 0) (𝓝 ((μ.rnDeriv σ x).toReal)) := by
        simpa only [measureReal_def,comp_def,ENNReal.toReal_div] using
          (ENNReal.tendsto_toReal hf.ne).comp (tendsto_ball_ratio_of_closedBall hs hr)
      exact (ENNReal.ofReal_toReal hf.ne).symm.trans
        ((congrArg ENNReal.ofReal (tendsto_nhds_unique h2 h1)).trans ENNReal.ofReal_one)
    rw [withDensity_congr_ae he,withDensity_one]
  rwa [Measure.withDensity_rnDeriv_eq μ σ hab] at h

variable {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E}

/-- On the inner ball the mass of every component is precisely
Euclidean Hausdorff area on its own support, with no weight. -/
public theorem HasLocalUnitComponents.area (h : HasLocalUnitComponents W θ p a V)
    (hg : HasSurfaceTangentGraph W A θ τ) (j : Fin m) :
    (surfaceVarifoldMass (V j)).restrict (Metric.ball p a) =
      (μHE[2] : Measure E).restrict ((surfaceVarifoldMass (V j)).support ∩ Metric.ball p a) := by
  obtain ⟨_,hA,_,_,hsub,_,_,_,hν,hf,_,ht,_,hμ,_⟩ := hg
  let σ := (μHE[2] : Measure E).restrict A
  let := h.2.1.1 j
  let := isFiniteMeasureOnCompacts_surfaceVarifoldMass (V j)
  let : IsFiniteMeasureOnCompacts σ := hf
  have htan (y : A) : HasStrongSurfaceTangent A y.val (τ y) := by
    intro ε hε
    filter_upwards [((ht y).1 (τ y)).mpr rfl ε hε] with z hz hza using hz (hsub hza)
  have hu := ae_unit_area_density_of_strong_tangent hA (fun x hx ↦ ⟨_,htan ⟨x,hx⟩⟩)
  have ha : surfaceVarifoldMass (V j) ≪ σ := by
    have hm : surfaceVarifoldMass (V j) ≤ surfaceVarifoldMass W :=
      Measure.map_mono (h.2.1.le j) measurable_fst
    rw [hμ] at hm
    exact hm.absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
  have hd := (h.2.2.1 j).2.2
  rw [area_of_unit_density ha hu Metric.isOpen_ball.measurableSet hd]
  unfold σ
  rw [hν,Measure.restrict_restrict_of_subset]
  exact inter_subset_left.trans (h.2.1.support_subset j)

/-- Every submeasure of a marked tangent graph retains its tangent
marks, even if it is acquired by taking a separate weak limit. -/
public theorem HasSurfaceTangentGraph.submeasure_marked
    (hg : HasSurfaceTangentGraph W A θ τ)
    {Z : Measure (SurfaceVarifoldPoint E)} (hl : Z ≤ W) :
    Z = ((surfaceVarifoldMass Z).comap (Subtype.val : A → E)).map (fun y ↦ (y.val,τ y)) := by
  obtain ⟨_,hA,_,hτ,_,_,_,_,_,_,_,_,_,_,he⟩ := hg
  let f := fun y : A ↦ (y.val,τ y)
  have hf : Measurable f := measurable_subtype_coe.prodMk hτ
  have hm := MeasurableEmbedding.subtype_coe hA
  have ha : ∀ᵐ q ∂W, ∃ y, q = f y := by
    let : StandardBorelSpace A := hA.standardBorel
    have hi : Injective f := fun _ _ h ↦ Subtype.ext (congrArg Prod.fst h)
    rw [he]
    exact (hf.measurableEmbedding hi).ae_map_iff.mpr (.of_forall fun y ↦ ⟨y,rfl⟩)
  ext B hB
  rw [Measure.map_apply hf hB,hm.comap_apply,surfaceVarifoldMass,
    Measure.map_apply measurable_fst (hm.measurableSet_image.mpr (hf hB))]
  apply measure_congr
  filter_upwards [ha.filter_mono (ae_mono hl)] with q hq
  obtain ⟨y,rfl⟩ := hq
  change f y ∈ B ↔ y.val ∈ Subtype.val '' (f ⁻¹' B)
  rw [Subtype.val_injective.mem_set_image]
  rfl

/-- On the entire inner ball the joint measure is obtained from the
same ambient tangent field and unit Hausdorff area on this support. -/
public theorem HasLocalUnitComponents.marked_area (h : HasLocalUnitComponents W θ p a V)
    (hg : HasSurfaceTangentGraph W A θ τ) (j : Fin m) :
    (V j).restrict (Prod.fst ⁻¹' Metric.ball p a) =
      (((μHE[2] : Measure E).restrict ((surfaceVarifoldMass (V j)).support ∩ Metric.ball p a)).comap
        (Subtype.val : A → E)).map (fun y ↦ (y.val,τ y)) := by
  have hv : (V j).restrict (Prod.fst ⁻¹' Metric.ball p a) ≤ W :=
    Measure.restrict_le_self.trans (h.2.1.le j)
  rw [hg.submeasure_marked hv,← h.area hg j,surfaceVarifoldMass,surfaceVarifoldMass,
    Measure.restrict_map measurable_fst Metric.isOpen_ball.measurableSet]

end LeanGeometry.Ilmanen1995
