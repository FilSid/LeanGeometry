module

public import LeanGeometry.Ilmanen1995.BlowupChartAtlasOverlap
public import LeanGeometry.Ilmanen1995.MaterialGaussTilt
import all LeanGeometry.Ilmanen1995.LabeledMaterialCuts
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Vanishing area of high-tilt points on a represented material sheet

The marked unit graph near a point gives a neighbourhood with no high-tilt
limit mass. A compactly supported test then controls the area on each closed
subpatch, without choosing a further subsequence of the atlas diagonal.
The squared projection error is controlled by the sum of squared frame errors,
so the smoothing parameter can remain fixed as the tilt cutoff decreases.
-/

namespace LeanGeometry.Ilmanen1995.UnconditionalShrinkerAtlasData

open Filter Function Set MeasureTheory Topology ProperImmersedSurfaceSlice
open scoped ContDiff ENNReal Manifold

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)

private theorem exists_tilt_null_window (i : D.atlas.ι) {x : E}
    (hx : x ∈ D.atlas.D i ∩ D.atlas.U i)
    {P : SurfacePlane E} (htan : HasStrongSurfaceTangent (D.atlas.D i) x P)
    (e : Fin 2 → E) {δ b : ℝ} (hδ : 0 < δ) (hb : gaussTiltScore e δ P.val < b) :
    ∃ O : Set E, IsOpen O ∧ x ∈ O ∧ O ⊆ D.atlas.U i ∧
      D.sheetVarifold i (O ×ˢ {T : SurfacePlane E | b < gaussTiltScore e δ T.val}) = 0 := by
  obtain ⟨U, p, V, G, _, h, hx', hU, _, _, _, _, _, hunique, _, hmark⟩ :=
    D.smooth_graph_at i x hx
  obtain ⟨ha, hG⟩ := h.regular.1 x hx'
  have hP : P = (h.marked ⟨p x, ha⟩).2 := by
    apply (hunique (p x) ha P).mp
    rwa [hG, ← D.D_eq_support]
  let L := {T : SurfacePlane E | gaussTiltScore e δ T.val < b}
  have hL : IsOpen L := isOpen_lt
    ((contDiff_gaussTiltScore e hδ).continuous.comp continuous_subtype_val) continuous_const
  let A : Set V := h.marked ⁻¹' (univ ×ˢ L)
  have hA : IsOpen A := (isOpen_univ.prod hL).preimage h.continuous_marked
  let O := U ∩ p ⁻¹' (Subtype.val '' A)
  have hO : IsOpen O :=
    h.1.inter ((h.2.1.isOpenMap_subtype_val _ hA).preimage p.continuous)
  have haA : (⟨p x, ha⟩ : V) ∈ A := ⟨trivial, hP ▸ hb⟩
  refine ⟨O, hO, ⟨hx'.2, ⟨⟨p x, ha⟩, haA, rfl⟩⟩, inter_subset_left.trans hU, ?_⟩
  let H := {T : SurfacePlane E | b < gaussTiltScore e δ T.val}
  have hH : IsOpen H := isOpen_lt continuous_const
    ((contDiff_gaussTiltScore e hδ).continuous.comp continuous_subtype_val)
  have hmeas := hO.measurableSet.prod hH.measurableSet
  have hsub : O ×ˢ H ⊆ Prod.fst ⁻¹' U := fun _ hq ↦ hq.1.1
  have hempty : h.marked ⁻¹' (O ×ˢ H) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro a hbad
    have hOa : G a.val ∈ O := hbad.1
    have hmem : a.val ∈ Subtype.val '' A := by
      rw [← h.2.2.2.1 a.val a.property]
      exact hOa.2
    obtain ⟨a', ha', heq⟩ := hmem
    have he : a' = a := Subtype.ext heq
    subst a'
    exact (show gaussTiltScore e δ (h.marked a).2.val < b from ha'.2).not_ge
      (show b < gaussTiltScore e δ (h.marked a).2.val from hbad.2).le
  change D.sheetVarifold i (O ×ˢ H) = 0
  have hr := Measure.restrict_apply (μ := D.sheetVarifold i) (s := Prod.fst ⁻¹' U) hmeas
  rw [inter_eq_self_of_subset_left hsub, hmark] at hr
  rw [← hr, Measure.map_apply h.continuous_marked.measurable hmeas, hempty, measure_empty]

private theorem tendsto_partVarifold_of_null_window (i : D.atlas.ι)
    {K O : Set (SurfaceVarifoldPoint E)} (hK : IsCompact K) (hO : IsOpen O)
    (hKO : K ⊆ O) (hnull : D.sheetVarifold i O = 0) :
    Tendsto (fun k ↦ (S (D.diag k)).partVarifold (D.compSet i k) K) atTop (𝓝 0) := by
  obtain ⟨f, hfK, hfO, hfc, h01⟩ := exists_continuous_one_zero_of_isCompact hK
    hO.isClosed_compl (disjoint_compl_right_iff_subset.mpr hKO)
  have hzero : ∫ q, f q ∂D.sheetVarifold i = 0 := by
    have hae : ∀ᵐ q ∂D.sheetVarifold i, f q = 0 := by
      rw [ae_iff]
      exact measure_mono_null (fun q hq ↦ by
        by_contra hqO
        exact hq (hfO hqO)) hnull
    simpa only [integral_zero] using integral_congr_ae hae
  have ht : Tendsto (fun k ↦ ∫ q, f q ∂(S (D.diag k)).partVarifold (D.compSet i k))
      atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat (D.tailIdx i)]
    simpa only [Nat.add_comm, hzero] using D.tendsto_compSet i f f.continuous hfc
  have ht' := ENNReal.tendsto_ofReal ht
  rw [ENNReal.ofReal_zero] at ht'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
    (fun _ ↦ bot_le) fun k ↦ ?_
  let : IsFiniteMeasureOnCompacts ((S (D.diag k)).partVarifold (D.compSet i k)) := part_finite
  exact (f.continuous.integrable_of_hasCompactSupport hfc).measure_le_integral
    (.of_forall fun q ↦ (h01 q).1) (fun _ hq ↦ (hfK hq).ge)

/-- For a frame having tilt strictly below the cutoff at the limiting tangent,
all compact patches in a sufficiently small ball have vanishing high-tilt area.
The component labels and the full atlas diagonal are unchanged. -/
public theorem exists_tendsto_highTilt_area (i : D.atlas.ι) {x : E}
    (hx : x ∈ D.atlas.D i ∩ D.atlas.U i)
    {P : SurfacePlane E} (htan : HasStrongSurfaceTangent (D.atlas.D i) x P)
    (e : Fin 2 → E) {δ b : ℝ} (hδ : 0 < δ) (hb : gaussTiltScore e δ P.val < b) :
    ∃ ρ > 0, Metric.ball x ρ ⊆ D.atlas.U i ∧
      ∀ K : Set E, IsCompact K → K ⊆ Metric.ball x ρ →
        Tendsto (fun k ↦ (S (D.diag k)).area
          (D.compSet i k ∩ (S (D.diag k)).position ⁻¹' K ∩
            {z | b ≤ (S (D.diag k)).gaussTilt e δ z})) atTop (𝓝 0) := by
  obtain ⟨a, ha, hab⟩ := exists_between hb
  obtain ⟨O, hO, hxO, hOU, hnull⟩ := D.exists_tilt_null_window i hx htan e hδ ha
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hxO)
  refine ⟨ρ, hρ, hball.trans hOU, ?_⟩
  intro K hK hKs
  let B := {T : SurfacePlane E | b ≤ gaussTiltScore e δ T.val}
  have hB : IsClosed B := isClosed_le continuous_const
    ((contDiff_gaussTiltScore e hδ).continuous.comp continuous_subtype_val)
  have hH : IsOpen {T : SurfacePlane E | a < gaussTiltScore e δ T.val} :=
    isOpen_lt continuous_const
      ((contDiff_gaussTiltScore e hδ).continuous.comp continuous_subtype_val)
  have ht := D.tendsto_partVarifold_of_null_window i (hK.prod hB.isCompact) (hO.prod hH)
    (fun _ h ↦ ⟨hball (hKs h.1), hab.trans_le h.2⟩) hnull
  refine ht.congr' (.of_forall fun k ↦ ?_)
  have hm : Measurable (fun z ↦ ((S (D.diag k)).position z, (S (D.diag k)).tangentPlane z)) :=
    (S (D.diag k)).proper.continuous.measurable.prodMk
      (S (D.diag k)).continuous_tangentPlane.measurable
  have hKB := hK.measurableSet.prod hB.measurableSet
  rw [partVarifold, materialSurfaceVarifold, Measure.map_apply hm hKB,
    Measure.restrict_apply (hm hKB)]
  congr 1
  ext z
  exact ⟨fun h ↦ ⟨⟨h.2, h.1.1⟩, h.1.2⟩, fun h ↦ ⟨⟨h.1.2, h.2⟩, h.1.1⟩⟩

private theorem exists_tangent_of_retraction (i : D.atlas.ι) {y₀ : D.atlas.manifold}
    (hy₀ : y₀ ∈ range (D.atlas.ιMap i)) (e : Fin 2 → E) (he : Orthonormal ℝ e)
    {r_ret : E → D.atlas.manifold}
    (hleft : ∀ᶠ y in 𝓝 y₀, r_ret (D.atlas.immersion y) = y)
    (hderiv : HasFDerivAt (D.atlas.immersion ∘ r_ret)
      (Submodule.span ℝ (range e)).starProjection (D.atlas.immersion y₀)) :
    D.atlas.immersion y₀ ∈ D.atlas.D i ∩ D.atlas.U i ∧
      ∃ P : SurfacePlane E, HasStrongSurfaceTangent (D.atlas.D i) (D.atlas.immersion y₀) P ∧
        ∀ j, P.val (e j) = e j := by
  obtain ⟨a, rfl⟩ := hy₀
  rw [D.atlas.immersion_comp_ιMap] at hderiv ⊢
  let G := D.atlas.G i
  let A := Submodule.span ℝ (range e)
  let v : Fin 2 → E := fun j ↦ fderiv ℝ G a.val (frame j)
  have hc := D.atlas.chart i
  have hreg := hc.regular.2.2 a.val a.property
  refine ⟨hreg.1, _, hc.strong_tangent a.property, ?_⟩
  have hG : HasFDerivAt G (fderiv ℝ G a.val) a.val :=
    ((D.atlas.smooth i).contDiffAt ((D.atlas.isOpen_V i).mem_nhds a.property)).differentiableAt
      (by simp) |>.hasFDerivAt
  have hfix : (D.atlas.immersion ∘ r_ret) ∘ G =ᶠ[𝓝 a.val] G := by
    have hev := (D.atlas.ιMap_isOpenEmbedding i).continuous.continuousAt.eventually hleft
    have hsub : Subtype.val '' {b : D.atlas.V i |
        r_ret (D.atlas.immersion (D.atlas.ιMap i b)) = D.atlas.ιMap i b} ∈ 𝓝 a.val :=
      (D.atlas.isOpen_V i).isOpenMap_subtype_val.image_mem_nhds hev
    filter_upwards [hsub] with b hb
    obtain ⟨b, hb, rfl⟩ := hb
    change r_ret (D.atlas.immersion (D.atlas.ιMap i b)) = D.atlas.ιMap i b at hb
    change D.atlas.immersion (r_ret (D.atlas.G i b.val)) = D.atlas.G i b.val
    rw [← D.atlas.immersion_comp_ιMap, hb]
  have hcomp : A.starProjection.comp (fderiv ℝ G a.val) = fderiv ℝ G a.val :=
    (hderiv.comp a.val hG).unique (hG.congr_of_eventuallyEq hfix)
  have hle : Submodule.span ℝ (range v) ≤ A := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    exact Submodule.starProjection_eq_self_iff.mp (DFunLike.congr_fun hcomp (frame j))
  have hv : LinearIndependent ℝ v := hreg.2.2.2
  have heq := Submodule.eq_of_le_of_finrank_eq hle
    ((finrank_span_eq_card hv).trans (finrank_span_eq_card he.linearIndependent).symm)
  intro j
  change (Submodule.span ℝ (range v)).starProjection (e j) = e j
  rw [heq]
  exact Submodule.starProjection_eq_self_iff.mpr (Submodule.subset_span (mem_range_self j))

/-- For the frame and retraction at the center of a limit-plane patch,
shrink the window once. On any ball whose closure stays in this window
the area at or above the prescribed positive cutoff tends to zero. -/
public theorem exists_highTilt_area_radius_of_pos (i : D.atlas.ι) {y₀ : D.atlas.manifold}
    (hy₀ : y₀ ∈ range (D.atlas.ιMap i)) (e : Fin 2 → E) (he : Orthonormal ℝ e)
    {r_ret : E → D.atlas.manifold}
    (hleft : ∀ᶠ y in 𝓝 y₀, r_ret (D.atlas.immersion y) = y)
    (hderiv : HasFDerivAt (D.atlas.immersion ∘ r_ret)
      (Submodule.span ℝ (range e)).starProjection (D.atlas.immersion y₀))
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ ρ > 0, ∀ (y : E) (r : ℝ),
      Metric.closedBall y (2 * r) ⊆ Metric.ball (D.atlas.immersion y₀) ρ →
      ∀ η > 0, ∀ᶠ k in atTop, (S (D.diag k)).area
        (D.compSet i k ∩ (S (D.diag k)).position ⁻¹' Metric.ball y (2 * r) ∩
          {z | τ ≤ (S (D.diag k)).gaussTilt e (1 / 256) z}) ≤ ENNReal.ofReal η := by
  obtain ⟨hx, P, htan, hfix⟩ := D.exists_tangent_of_retraction i hy₀ e he hleft hderiv
  have hδ : (0 : ℝ) < 1 / 256 := by norm_num
  have hb : gaussTiltScore e (1 / 256) P.val < τ := by
    rw [(gaussTiltScore_eq_zero_iff e hδ P.val).mpr hfix]
    exact hτ
  obtain ⟨ρ, hρ, _, ht⟩ := D.exists_tendsto_highTilt_area i hx htan e hδ hb
  refine ⟨ρ, hρ, ?_⟩
  intro y r hsub η hη
  filter_upwards [(ht _ (isCompact_closedBall y (2 * r)) hsub).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη))] with k hk
  refine le_trans (measure_mono ?_) (le_of_lt hk)
  exact fun _ h ↦ ⟨⟨h.1.1, Metric.ball_subset_closedBall h.1.2⟩, h.2⟩

/-- For the frame and retraction at the center of a limit-plane patch,
shrink the window once. On any ball whose closure stays in this window
the area above the lower endpoint of the Gauss cut interval is eventually
as small as prescribed. -/
public theorem exists_highTilt_area_radius (i : D.atlas.ι) {y₀ : D.atlas.manifold}
    (hy₀ : y₀ ∈ range (D.atlas.ιMap i)) (e : Fin 2 → E) (he : Orthonormal ℝ e)
    {r_ret : E → D.atlas.manifold}
    (hleft : ∀ᶠ y in 𝓝 y₀, r_ret (D.atlas.immersion y) = y)
    (hderiv : HasFDerivAt (D.atlas.immersion ∘ r_ret)
      (Submodule.span ℝ (range e)).starProjection (D.atlas.immersion y₀)) :
    ∃ ρ > 0, ∀ (y : E) (r : ℝ),
      Metric.closedBall y (2 * r) ⊆ Metric.ball (D.atlas.immersion y₀) ρ →
      ∀ η > 0, ∀ᶠ k in atTop, (S (D.diag k)).area
        (D.compSet i k ∩ (S (D.diag k)).position ⁻¹' Metric.ball y (2 * r) ∩
          {z | 1 / 128 ≤ (S (D.diag k)).gaussTilt e (1 / 256) z}) ≤ ENNReal.ofReal η :=
  D.exists_highTilt_area_radius_of_pos i hy₀ e he hleft hderiv (by norm_num : (0 : ℝ) < 1 / 128)

end LeanGeometry.Ilmanen1995.UnconditionalShrinkerAtlasData

namespace LeanGeometry.Ilmanen1995

open Set
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Interchanging two frames preserves the sum of squared normal errors. -/
private theorem sum_sq_normal_swap {e f : Fin 2 → E} (he : Orthonormal ℝ e)
    (hf : Orthonormal ℝ f) {A B : Submodule ℝ E}
    (hA : Submodule.span ℝ (range e) = A) (hB : Submodule.span ℝ (range f) = B) :
    ∑ i, ‖Aᗮ.starProjection (f i)‖ ^ 2 = ∑ i, ‖Bᗮ.starProjection (e i)‖ ^ 2 := by
  have h (K : Submodule ℝ E) (v : Fin 2 → E) (hv : Orthonormal ℝ v) (i : Fin 2) :
      ‖Kᗮ.starProjection (v i)‖ ^ 2 = 1 - ‖K.starProjection (v i)‖ ^ 2 := by
    have hsq := K.norm_sq_eq_add_norm_sq_starProjection (v i)
    rw [hv.norm_eq_one i, one_pow] at hsq
    exact eq_sub_of_add_eq' hsq.symm
  simp_rw [h A f hf, h B e he, Finset.sum_sub_distrib,
    he.norm_starProjection_sq_eq_sum hA, hf.norm_starProjection_sq_eq_sum hB]
  rw [Finset.sum_comm (f := fun i j ↦ ‖⟪e j, f i⟫_ℝ‖ ^ 2)]
  simp_rw [real_inner_comm (e _) (f _)]

/-- Decompose the projection difference along the second plane and its normal space.
The two resulting estimates use the same sum of squared errors. -/
private theorem norm_sq_sub_starProjection_le {e f : Fin 2 → E} (he : Orthonormal ℝ e)
    (hf : Orthonormal ℝ f) {A B : Submodule ℝ E}
    (hA : Submodule.span ℝ (range e) = A) (hB : Submodule.span ℝ (range f) = B) (x : E) :
    ‖B.starProjection x - A.starProjection x‖ ^ 2 ≤
      (∑ i, ‖Bᗮ.starProjection (e i)‖ ^ 2) * ‖x‖ ^ 2 := by
  have h₁ : ‖Bᗮ.starProjection (A.starProjection x)‖ ^ 2 ≤
      (∑ i, ‖Bᗮ.starProjection (e i)‖ ^ 2) * ‖A.starProjection x‖ ^ 2 := by
    rw [he.norm_starProjection_sq_eq_sum hA x, he.starProjection_apply_eq_sum hA x, map_sum]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    simp_rw [map_smul, norm_smul, mul_comm ‖⟪e _, x⟫_ℝ‖]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h₂ : ‖B.starProjection (Aᗮ.starProjection x)‖ ^ 2 ≤
      (∑ i, ‖Bᗮ.starProjection (e i)‖ ^ 2) * ‖Aᗮ.starProjection x‖ ^ 2 := by
    rw [← sum_sq_normal_swap he hf hA hB, hf.norm_starProjection_sq_eq_sum hB,
      Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h := norm_inner_le_norm (𝕜 := ℝ) (Aᗮ.starProjection (f i)) (Aᗮ.starProjection x)
    rw [Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr (Aᗮ.starProjection_apply_mem x)] at h
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hfix := Submodule.starProjection_eq_self_iff.mpr (B.starProjection_apply_mem x)
  have hb : B.starProjection (B.starProjection x - A.starProjection x) =
      B.starProjection (Aᗮ.starProjection x) := by
    rw [Submodule.starProjection_orthogonal_val, map_sub, map_sub, hfix]
  have hn : Bᗮ.starProjection (B.starProjection x - A.starProjection x) =
      -Bᗮ.starProjection (A.starProjection x) := by
    rw [map_sub, Submodule.starProjection_orthogonal_val, hfix, sub_self, zero_sub]
  rw [B.norm_sq_eq_add_norm_sq_starProjection _, hb, hn, norm_neg,
    A.norm_sq_eq_add_norm_sq_starProjection x, mul_add, add_comm]
  exact add_le_add h₁ h₂

/-- The projection error tends to zero with the tilt cutoff even for fixed smoothing
parameter `δ`. The estimate is in the operator norm on the entire ambient space. -/
public theorem opNorm_sub_lt_of_gaussTiltScore_lt {e : Fin 2 → E} (he : Orthonormal ℝ e)
    {T P : SurfacePlane E} (hT : ∀ i, T.val (e i) = e i) {δ τ : ℝ}
    (hscore : gaussTiltScore e δ P.val < τ) :
    ‖P.val - T.val‖ < Real.sqrt (τ ^ 2 + 2 * δ * τ) := by
  obtain ⟨A, hdimA, hprojA⟩ := T.property
  obtain ⟨B, hdimB, hprojB⟩ := P.property
  let b : OrthonormalBasis (Fin 2) ℝ B := (stdOrthonormalBasis ℝ B).reindex (finCongr hdimB)
  let f : Fin 2 → E := fun i ↦ b i
  have hf : Orthonormal ℝ f := b.orthonormal.comp_linearIsometry B.subtypeₗᵢ
  have hA : Submodule.span ℝ (range e) = A := by
    apply Submodule.eq_of_le_of_finrank_eq
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact Submodule.starProjection_eq_self_iff.mp (by rw [hprojA, hT])
    · rw [finrank_span_eq_card he.linearIndependent, Fintype.card_fin, hdimA]
  have hB : Submodule.span ℝ (range f) = B := by
    apply Submodule.eq_of_le_of_finrank_eq
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact (b i).property
    · rw [finrank_span_eq_card hf.linearIndependent, Fintype.card_fin, hdimB]
  let s := ∑ i, ‖Bᗮ.starProjection (e i)‖ ^ 2
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hs' : s < τ ^ 2 + 2 * δ * τ := by
    have h : Real.sqrt (δ ^ 2 + s) - δ < τ := by
      simpa only [gaussTiltScore, s, Submodule.starProjection_orthogonal_val, hprojB,
        norm_sub_rev (e _) (P.val (e _))] using hscore
    have hsq := pow_lt_pow_left₀ (sub_lt_iff_lt_add.mp h) (Real.sqrt_nonneg _) two_ne_zero
    rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) hs)] at hsq
    nlinarith only [hsq]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) ?_)
    (Real.sqrt_lt_sqrt hs hs')
  intro x
  rw [← hprojA, ← hprojB, sub_apply]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    two_ne_zero).mp ?_
  rw [mul_pow, Real.sq_sqrt hs]
  exact norm_sq_sub_starProjection_le he hf hA hB x

end LeanGeometry.Ilmanen1995
