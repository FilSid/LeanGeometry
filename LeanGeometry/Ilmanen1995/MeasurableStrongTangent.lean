module

public import LeanGeometry.Ilmanen1995.StrongTangentOfLowDefect
import LeanGeometry.Ilmanen1995.PrescribedZoomSpatialTangents
import LeanGeometry.Ilmanen1995.PlanarStationaryMarks
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic.Positivity

/-! # Uniqueness and measurability of the tangent field

At a point of positive area density the same nonzero stationary tangent
tests every candidate plane. On a Borel subset of full measure this makes
the position projection injective. Its measurable inverse recovers the
full joint measure even when the Grassmannian is empty.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

/-- A strong secant bound puts the support of any spatial blowup in
the same two-plane. -/
public theorem HasStrongSurfaceTangent.projection_eq_of_vague_rescale
    {μ ν : Measure E} [ν.Regular] {x : E} {P : SurfacePlane E}
    (h : HasStrongSurfaceTangent μ.support x P)
    {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hz : Tendsto r atTop (𝓝 0))
    (hv : VagueMeasureTendsto (fun i ↦ parabolicAreaRescale x (r i) μ) atTop ν)
    {y : E} (hy : y ∈ ν.support) : P.val y = y := by
  by_contra hn
  have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr fun he ↦ hn (by rw [he,map_zero])
  have hd : 0 < ‖y - P.val y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hn))
  let ε := (‖y - P.val y‖ / ‖y‖) / 2
  have hε : 0 < ε := by unfold ε; positivity
  let R := ‖y‖ + 1
  have hR : 0 < R := by unfold R; positivity
  let U := Metric.ball (0 : E) R ∩ {z | ε * ‖z‖ < ‖z - P.val z‖}
  have hU : IsOpen U := Metric.isOpen_ball.inter
    (isOpen_lt (continuous_const.mul continuous_norm) (continuous_id.sub P.val.continuous).norm)
  have hyU : y ∈ U := by
    refine ⟨by simp [Metric.mem_ball,R], ?_⟩
    exact (lt_div_iff₀ hy0).mp (half_lt_self (div_pos hd hy0))
  apply ((Measure.mem_support_iff_forall _).mp hy U (hU.mem_nhds hyU)).not_ge
  apply measure_open_le_of_vague_tendsto hv hU
  obtain ⟨a,ha,hcone⟩ := Metric.eventually_nhds_iff.mp (h ε hε)
  filter_upwards [hz.eventually_lt_const (div_pos ha hR)] with i hi
  have hm : Measurable (fun z : E ↦ (r i)⁻¹ • (z-x)) :=
    measurable_const.smul (measurable_id.sub_const x)
  rw [parabolicAreaRescale, smul_apply, smul_eq_mul, Measure.map_apply hm hU.measurableSet]
  suffices μ ((fun z : E ↦ (r i)⁻¹ • (z-x)) ⁻¹' U) = 0 by rw [this,mul_zero]
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [Measure.support_mem_ae (μ := μ)] with z hz'
  intro hmem
  have hball : (r i)⁻¹ • (z-x) ∈ Metric.ball (0 : E) R := hmem.1
  rw [Metric.mem_ball,dist_zero_right,norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hr i).le),
    inv_mul_lt_iff₀ (hr i)] at hball
  have hclose : dist z x < a := by
    rw [dist_eq_norm]
    exact hball.trans ((lt_div_iff₀ hR).mp hi)
  apply (show ε * ‖(r i)⁻¹ • (z-x)‖ <
      ‖(r i)⁻¹ • (z-x) - P.val ((r i)⁻¹ • (z-x))‖ from hmem.2).not_ge
  rw [map_smul, ← smul_sub, norm_smul, norm_smul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hcone hclose hz') (norm_nonneg _)

private theorem mark_eq_of_strong_tangent
    {W V : Measure (SurfaceVarifoldPoint E)} [V.Regular] {x : E} {P : SurfacePlane E}
    (h : HasStrongSurfaceTangent (surfaceVarifoldMass W).support x P)
    {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hz : Tendsto r atTop (𝓝 0))
    (hv : VagueMeasureTendsto (fun i ↦ parabolicSurfaceVarifoldRescale x (r i) W) atTop V)
    (hstat : IsStationarySurfaceVarifold V) {p : SurfaceVarifoldPoint E} (hp : p ∈ V.support) :
    p.2 = P := by
  let : IsFiniteMeasureOnCompacts (surfaceVarifoldMass V) :=
    isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  have hm := hv.surfaceVarifoldMass
  simp only [surfaceVarifoldMass_parabolicSurfaceVarifoldRescale] at hm
  obtain ⟨L,hL,hLP⟩ := P.property
  have he : P = SurfacePlane.ofSubmodule L hL := Subtype.ext hLP.symm
  rw [he]
  apply hstat.mark_eq_of_support_subset_affinePlane L hL 0 isOpen_univ _ hp (mem_univ _)
  intro z hZ _
  rw [sub_zero, ← Submodule.starProjection_eq_self_iff, hLP]
  exact h.projection_eq_of_vague_rescale hr hz hm hZ

/-- At any point of positive finite density of a weak static shrinker,
two strong tangent planes agree. This uses a nonzero stationary zoom
and identification of its marks, without assuming a planar density model. -/
public theorem HasStrongSurfaceTangent.unique_of_weakStaticShrinker
    {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
    (hW : IsWeakStaticSurfaceShrinker W) {x : E} {θ : ℝ} (hpos : 0 < θ)
    (hθ : Tendsto (fun r ↦ (surfaceVarifoldMass W).real (Metric.ball x r) /
      (Real.pi * r^2)) (𝓝[>] 0) (𝓝 θ))
    {P Q : SurfacePlane E}
    (hP : HasStrongSurfaceTangent (surfaceVarifoldMass W).support x P)
    (hQ : HasStrongSurfaceTangent (surfaceVarifoldMass W).support x Q) : P = Q := by
  obtain ⟨r,_,hr,hz⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  obtain ⟨φ,V,hφ,hreg,hV,hv,hstat,_⟩ :=
    exists_stationary_spatial_tangent_of_positive_density W hW x r hr hz hpos hθ
  obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr (mt Measure.support_eq_empty_iff.mp hV)
  have h (L : SurfacePlane E) (hL : HasStrongSurfaceTangent (surfaceVarifoldMass W).support x L) :
      p.2 = L := mark_eq_of_strong_tangent hL (fun i ↦ hr (φ i))
    (hz.comp hφ.tendsto_atTop) hv hstat hp
  exact (h P hP).symm.trans (h Q hQ)

local notation "Plane" => ℝ × ℝ

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [T2Space M] [SecondCountableTopology M] [BorelSpace M]
    [IsManifold 𝓘(ℝ,Plane) (↑(⊤ : ℕ∞)) M]

set_option maxHeartbeats 1000000 in
/-- The joint varifold is carried by a measurable graph over a Borel
subset of full spatial measure. At each point of this subset the plane
is the unique strong tangent to the whole support. -/
public theorem exists_measurable_strongTangent_of_vague_unit_defect
    (S : ℕ → ProperImmersedSurfaceSlice M E) (W : Measure (SurfaceVarifoldPoint E))
    [IsFiniteMeasureOnCompacts W]
    (hV : VagueMeasureTendsto (fun j ↦ (S j).varifold) atTop W)
    (hDef : ∀ R : ℝ, 0 < R →
      Tendsto (fun j ↦ (S j).defectLIntegral 1 R) atTop (𝓝 0))
    (hW : IsWeakStaticSurfaceShrinker W) :
    ∃ (A : Set E) (τ : A → SurfacePlane E), MeasurableSet A ∧ Measurable τ ∧
      A ⊆ (surfaceVarifoldMass W).support ∧ (∀ᵐ y ∂surfaceVarifoldMass W, y ∈ A) ∧
      (∀ y : A, ∀ P, HasStrongSurfaceTangent (surfaceVarifoldMass W).support y.val P ↔
        P = τ y) ∧
      W = ((surfaceVarifoldMass W).comap (Subtype.val : A → E)).map
        (fun y ↦ (y.val, τ y)) := by
  let μ := surfaceVarifoldMass W
  have hgood : ∀ᵐ q ∂W, q.1 ∈ μ.support ∧ HasStrongSurfaceTangent μ.support q.1 q.2 :=
    (ae_of_ae_map measurable_fst.aemeasurable (Measure.support_mem_ae (μ := μ))).and
      (ae_strongSurfaceTangent_of_vague_unit_defect S W hV hDef hW)
  obtain ⟨D,hD,hDm,hD0⟩ := exists_measurable_superset_of_null (ae_iff.mp hgood)
  let G := Dᶜ
  have hm : MeasurableSet G := hDm.compl
  have hg (p : G) : p.val.1 ∈ μ.support ∧ HasStrongSurfaceTangent μ.support p.val.1 p.val.2 :=
    not_not.mp fun h ↦ p.property (hD h)
  have uniq (p : G) (P : SurfacePlane E) (hp : HasStrongSurfaceTangent μ.support p.val.1 P) :
      P = p.val.2 := by
    obtain ⟨θ,_,hpos,hθ⟩ :=
      exists_positive_weakStaticShrinker_areaDensity_of_vague_unit_defect S W hV hDef hW (hg p).1
    exact HasStrongSurfaceTangent.unique_of_weakStaticShrinker hW hpos hθ hp (hg p).2
  let f (p : G) := p.val.1
  let : StandardBorelSpace G := hm.standardBorel
  have hf : MeasurableEmbedding f := by
    apply (measurable_fst.comp measurable_subtype_coe).measurableEmbedding
    intro p q he
    have he' : p.val.1 = q.val.1 := he
    exact Subtype.ext (Prod.ext he' (uniq q p.val.2 (he' ▸ (hg p).2)))
  let A := range f
  let e : G ≃ᵐ A := hf.equivRange
  let τ (y : A) := (e.symm y).val.2
  have hA : MeasurableSet A := hf.measurableSet_range
  have hτ : Measurable τ :=
    measurable_snd.comp (measurable_subtype_coe.comp e.symm.measurable)
  have hv (p : G) : (e p).val = f p := by simp only [e,hf.equivRange_apply]
  have he (y : A) : (e.symm y).val.1 = y.val :=
    (hv (e.symm y)).symm.trans (congrArg Subtype.val (e.apply_symm_apply y))
  have hEmb := MeasurableEmbedding.subtype_coe hm
  let ρ := W.comap (Subtype.val : G → SurfaceVarifoldPoint E)
  have hw : ρ.map Subtype.val = W := by
    rw [show ρ = W.comap Subtype.val from rfl,hEmb.map_comap,Subtype.range_coe]
    exact Measure.restrict_eq_self_of_ae_mem (measure_eq_zero_iff_ae_notMem.mp hD0)
  have hμ : ρ.map f = μ := by
    rw [show f = Prod.fst ∘ Subtype.val from rfl,
      ← Measure.map_map measurable_fst hEmb.measurable,hw]
    rfl
  refine ⟨A,τ,hA,hτ,?_,?_,?_,?_⟩
  · rintro _ ⟨p,rfl⟩
    exact (hg p).1
  · change ∀ᵐ y ∂μ, y ∈ A
    rw [← hμ]
    exact ae_map_iff hf.measurable.aemeasurable hA |>.mpr (.of_forall fun p ↦ mem_range_self p)
  · intro y P
    rw [← he y]
    exact ⟨uniq (e.symm y) P,fun h ↦ h.symm ▸ (hg (e.symm y)).2⟩
  · have hmap : ρ.map e = μ.comap (Subtype.val : A → E) := by
      have heq : (ρ.map e).map Subtype.val = μ := by
        rw [Measure.map_map measurable_subtype_coe e.measurable, show Subtype.val ∘ e = f from funext hv]
        exact hμ
      rw [← heq, (MeasurableEmbedding.subtype_coe hA).comap_map]
    rw [← hmap,Measure.map_map (measurable_subtype_coe.prodMk hτ) e.measurable]
    convert hw.symm using 2
    ext p
    · exact hv p
    · simp [τ]

end LeanGeometry.Ilmanen1995
