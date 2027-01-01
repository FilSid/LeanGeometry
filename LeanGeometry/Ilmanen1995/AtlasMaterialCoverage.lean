module

public import LeanGeometry.Ilmanen1995.BlowupChartAtlasOverlap
import all LeanGeometry.Ilmanen1995.ApproximationInteriorMass
import all LeanGeometry.Ilmanen1995.ComponentAreaLower
import all LeanGeometry.Ilmanen1995.LabeledMaterialCuts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Local coverage by the material sheets of a shrinker atlas

Ilmanen (1995), §4, Theorem 1, pp. 23–25. At each regular point we count
disjoint material portions on the **given** diagonal. An omitted portion
meeting a sufficiently small inner ball would force the total area ratio
above the limiting density.
-/

namespace LeanGeometry.Ilmanen1995.UnconditionalShrinkerAtlasData

open Filter Function Set MeasureTheory Topology ProperImmersedSurfaceSlice
open scoped ContDiff ENNReal Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)

private theorem tendsto_sheet_mass (i : D.atlas.ι) :
    VagueMeasureTendsto
      (fun k ↦ surfaceVarifoldMass ((S (D.diag k)).partVarifold (D.compSet i k)))
      atTop (surfaceVarifoldMass (D.sheetVarifold i)) := by
  intro f hf hc
  rw [← tendsto_add_atTop_iff_nat (D.tailIdx i)]
  simpa only [Nat.add_comm] using (D.tendsto_compSet i).surfaceVarifoldMass f hf hc

/-- A positive self-overlap forces compactly supported cutoffs which equal one
on that overlap to have nonzero limiting integral. This supplies local finiteness
even though the chart data do not assume regularity of the sheet measures. -/
private theorem sheet_mass_finite (i : D.atlas.ι) {z : E}
    (hz : z ∈ D.atlas.D i ∩ D.atlas.U i) :
    IsFiniteMeasureOnCompacts (surfaceVarifoldMass (D.sheetVarifold i)) := by
  obtain ⟨r, hr, _, harea⟩ := D.O_imp_area_lower i i z (by rwa [D.atlas.O_refl])
  let c := (3 / 4 : ℝ) * Real.pi * r ^ 2
  have hc : 0 < c := by unfold c; positivity
  let μ (k : ℕ) := surfaceVarifoldMass ((S (D.diag k)).partVarifold (D.compSet i k))
  let : ∀ k, IsFiniteMeasureOnCompacts (μ k) := fun k ↦ by
    let : IsFiniteMeasureOnCompacts ((S (D.diag k)).partVarifold (D.compSet i k)) :=
      part_finite
    exact isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  refine ⟨fun K hK ↦ ?_⟩
  obtain ⟨f, hf, _, hfc, hf01⟩ := exists_continuous_one_zero_of_isCompact
    (hK.union (isCompact_closedBall z r)) isClosed_empty (disjoint_empty _)
  have ht : Tendsto (fun k ↦ ∫ x, f x ∂μ k) atTop
      (𝓝 (∫ x, f x ∂surfaceVarifoldMass (D.sheetVarifold i))) :=
    D.tendsto_sheet_mass i f f.continuous hfc
  have hlim : ENNReal.ofReal c ≤ ENNReal.ofReal
      (∫ x, f x ∂surfaceVarifoldMass (D.sheetVarifold i)) := by
    apply ge_of_tendsto (ENNReal.tendsto_ofReal ht)
    filter_upwards [harea] with k hk
    have hu : μ k (Metric.ball z r) ≤ ENNReal.ofReal (∫ x, f x ∂μ k) :=
      (f.continuous.integrable_of_hasCompactSupport hfc).measure_le_integral
        (.of_forall fun x ↦ (hf01 x).1) (fun x hx ↦ (hf (Or.inr (Metric.ball_subset_closedBall hx))).ge)
    apply le_trans _ hu
    rw [inter_self] at hk
    rwa [show μ k (Metric.ball z r) = _ from
      mass_part (S (D.diag k)) (D.compSet i k) Metric.isOpen_ball.measurableSet]
  have hi : Integrable f (surfaceVarifoldMass (D.sheetVarifold i)) := by
    by_contra hn
    rw [integral_undef hn, ENNReal.ofReal_zero] at hlim
    exact (ENNReal.ofReal_pos.mpr hc).not_ge hlim
  exact (hi.measure_le_integral (.of_forall fun x ↦ (hf01 x).1)
    (fun x hx ↦ (hf (Or.inl hx)).ge)).trans_lt ENNReal.ofReal_lt_top

private theorem eventually_sheet_hits (i : D.atlas.ι) {z : E}
    (hz : z ∈ D.atlas.D i ∩ D.atlas.U i) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ k in atTop, (D.compSet i k ∩ (S (D.diag k)).position ⁻¹' Metric.ball z ρ).Nonempty := by
  let := D.sheet_mass_finite i hz
  have hs : z ∈ (surfaceVarifoldMass (D.sheetVarifold i)).support := by
    rw [← D.D_eq_support]
    exact hz.1
  filter_upwards [(D.tendsto_sheet_mass i).eventually_lt_measure_open Metric.isOpen_ball
    ((Measure.mem_support_iff_forall z).mp hs _ (Metric.ball_mem_nhds z hρ))] with k hk
  rw [mass_part _ _ Metric.isOpen_ball.measurableSet] at hk
  exact nonempty_of_measure_ne_zero hk.ne'

variable [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M]

/-- Apply the interior multiplicity estimate to any open material portion,
including a possible leftover after removing all represented sheets. -/
private theorem area_of_inner_hit (X : ProperImmersedSurfaceSlice M E)
    {z : E} {a δ c : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδ' : δ < 1 / 2)
    (hc : c / (1 - δ) ^ 2 + δ / 16 < (1 - δ) * Real.pi)
    (he : (∫ x in X.position ⁻¹' Metric.ball z a, ‖X.meanCurvature x‖ ^ 2 ∂X.area) ≤ δ ^ 2)
    {U : Set M} (hU : IsOpen U) (hK : IsCompact (U ∩ X.position ⁻¹' Metric.closedBall z a))
    (hhit : (U ∩ X.position ⁻¹' Metric.ball z (a * δ)).Nonempty) :
    c * a ^ 2 ≤ X.area.real (U ∩ X.position ⁻¹' Metric.ball z a) := by
  obtain ⟨x, hx, hpos⟩ := hhit
  by_contra! h
  have hm := (interior_criterion hU hK ha hδ hδ' hc h.le
    ((mean_bound_inside inter_subset_right).trans he) (Metric.ball_subset_closedBall hpos)).1
  let A := U ∩ X.position ⁻¹' {X.position x}
  let := ((X.finite_position_fiber (X.position x)).subset
    (show A ⊆ _ from inter_subset_right)).to_subtype
  have : Nonempty ↥A := ⟨⟨x, hx, rfl⟩⟩
  have hcard : (1 : ℝ) ≤ Nat.card ↥A := by exact_mod_cast Nat.card_pos (α := ↥A)
  exact hm.not_ge (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hcard Real.pi_nonneg)

/-- If all represented portions hit the inner ball, the area budget excludes
any point of that ball outside their union. Openness is only required on the
individual chart windows. -/
private theorem cover_of_area_budget (X : ProperImmersedSurfaceSlice M E)
    {ι : Type*} [Finite ι] (A : ι → Set M) (V : ι → Set E)
    {z : E} {a δ c : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδ' : δ < 1 / 2)
    (hc : c / (1 - δ) ^ 2 + δ / 16 < (1 - δ) * Real.pi)
    (he : (∫ x in X.position ⁻¹' Metric.ball z a, ‖X.meanCurvature x‖ ^ 2 ∂X.area) ≤ δ ^ 2)
    (hm : X.area.real (X.position ⁻¹' Metric.ball z a) < c * ((Nat.card ι : ℝ) + 1) * a ^ 2)
    (hV : ∀ j, Metric.closedBall z a ⊆ V j)
    (hA : ∀ j, IsClosed (A j) ∧ IsOpen (A j ∩ X.position ⁻¹' V j))
    (hd : Pairwise fun i j ↦ Disjoint (A i ∩ X.position ⁻¹' Metric.ball z a)
      (A j ∩ X.position ⁻¹' Metric.ball z a))
    (hhit : ∀ j, (A j ∩ X.position ⁻¹' Metric.ball z (a * δ)).Nonempty) :
    ∀ x, X.position x ∈ Metric.ball z (a * δ) → ∃! j, x ∈ A j := by
  let := Fintype.ofFinite ι
  let K := X.position ⁻¹' Metric.closedBall z a
  let B := X.position ⁻¹' Metric.ball z a
  let Y := ⋃ j, A j
  let U := fun j ↦ A j ∩ X.position ⁻¹' V j
  have hK : IsCompact K := X.proper.isCompact_preimage (isCompact_closedBall _ _)
  have hB : X.area B ≠ ⊤ := material_mass_ne_top z a
  have hBK : B ⊆ K := preimage_mono Metric.ball_subset_closedBall
  have hi : Metric.ball z (a * δ) ⊆ Metric.ball z a :=
    Metric.ball_subset_ball (mul_le_of_le_one_right ha.le (by linarith))
  have hsub (j) : K ⊆ X.position ⁻¹' V j := preimage_mono (hV j)
  have hlow (j) : c * a ^ 2 ≤ X.area.real (A j ∩ B) := by
    have hKj : IsCompact (U j ∩ K) := by
      unfold U
      rw [inter_assoc, inter_eq_self_of_subset_right (hsub j), inter_comm]
      exact hK.inter_right (hA j).1
    obtain ⟨x, hx, hx'⟩ := hhit j
    have hh : (U j ∩ X.position ⁻¹' Metric.ball z (a * δ)).Nonempty :=
      ⟨x, ⟨hx, hsub j (hBK (hi hx'))⟩, hx'⟩
    have hl : c * a ^ 2 ≤ X.area.real (U j ∩ B) :=
      area_of_inner_hit X ha hδ hδ' hc he (hA j).2 hKj hh
    unfold U at hl
    rwa [inter_assoc, inter_eq_self_of_subset_right (hBK.trans (hsub j))] at hl
  have hsum : (Nat.card ι : ℝ) * (c * a ^ 2) ≤ X.area.real (B ∩ Y) := by
    unfold Y
    rw [inter_comm, iUnion_inter,
      measureReal_iUnion_fintype hd (fun j ↦ (hA j).1.measurableSet.inter
        (Metric.isOpen_ball.preimage X.proper.continuous).measurableSet)
        (fun _ ↦ ne_top_of_le_ne_top hB (measure_mono inter_subset_right))]
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
      using Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ hlow j)
  intro x hx
  have hxY : x ∈ Y := by
    by_contra hnot
    have hclosed : IsClosed Y := isClosed_iUnion_of_finite fun j ↦ (hA j).1
    have hcompact : IsCompact (Yᶜ ∩ K) := by
      have heq : Yᶜ ∩ K = K ∩ (⋃ j, U j)ᶜ := by
        ext y
        constructor
        · rintro ⟨hy, hyK⟩
          refine ⟨hyK, fun hyU ↦ ?_⟩
          obtain ⟨j, hj⟩ := mem_iUnion.mp hyU
          exact hy (mem_iUnion.mpr ⟨j, hj.1⟩)
        · rintro ⟨hyK, hy⟩
          refine ⟨fun hyY ↦ ?_, hyK⟩
          obtain ⟨j, hj⟩ := mem_iUnion.mp hyY
          exact hy (mem_iUnion.mpr ⟨j, hj, hsub j hyK⟩)
      rw [heq]
      exact hK.inter_right (isOpen_iUnion (fun j ↦ (hA j).2)).isClosed_compl
    have hres : c * a ^ 2 ≤ X.area.real (Yᶜ ∩ B) :=
      area_of_inner_hit X ha hδ hδ' hc he hclosed.isOpen_compl hcompact ⟨x, hnot, hx⟩
    rw [inter_comm, ← sdiff_eq] at hres
    have hle := (add_le_add hres hsum).trans_eq
      (measureReal_sdiff_add_inter hclosed.measurableSet hB)
    change X.area.real B < _ at hm
    linarith only [hle, hm]
  obtain ⟨j, hj⟩ := mem_iUnion.mp hxY
  exact ⟨j, hj, fun l hl ↦ by
    by_contra hne
    exact disjoint_left.mp (hd hne) ⟨hl, hi hx⟩ ⟨hj, hi hx⟩⟩

variable {F : ℝ × M → E} {μ : ℝ → Measure M} {y : E} {T : ℝ}
    {m : ℝ → Measure E} {k_seq t_seq : ℕ → ℝ}
    {Λ : Measure E} {A : Set E} {τ : A → SurfacePlane E}
    {P : ℝ → E → SurfacePlane E} {d C : ℝ} {B : ℝ → ℝ}

private theorem cover_of_distinct_sheets
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k_seq t_seq S W (ν (-1)) Λ C B)
    {z : E} (hz : z ∈ (ν (-1)).support)
    {J : Type*} [Finite J] (i : J → D.atlas.ι)
    (hi : ∀ j, z ∈ D.atlas.D (i j) ∩ D.atlas.U (i j))
    (hsep : Pairwise fun j l ↦ z ∉ D.atlas.O (i j) (i l))
    (hcard : (Nat.card J : ℝ) = θ z) :
    ∃ ρ > 0, (∀ j, Metric.closedBall z ρ ⊆ D.atlas.U (i j)) ∧
      ∀ᶠ k in atTop,
        (∀ j, (D.compSet (i j) k ∩ (S (D.diag k)).position ⁻¹' Metric.ball z ρ).Nonempty) ∧
        ∀ x, (S (D.diag k)).position x ∈ Metric.ball z ρ → ∃! j, x ∈ D.compSet (i j) k := by
  obtain ⟨_, hW, _, hmass, _, _, htan, _⟩ := h
  have ht := (htan z (by rwa [hmass])).2.1
  -- There is room for a common lower coefficient arbitrarily close to π.
  have hπ : Real.pi * θ z / ((Nat.card J : ℝ) + 1) < Real.pi := by
    rw [← hcard, div_lt_iff₀ (by positivity)]
    linarith [Real.pi_pos]
  obtain ⟨c, hc, hcπ⟩ := exists_between hπ
  obtain ⟨δ, hδ, hδ', hfrac⟩ := choose_inner_fraction hcπ
  have hfull := small_outer_energy (Z := S) (V := W)
    hsel.1.2.2.2.2.1.surfaceVarifoldMass ht hsel.1.unit_defect
    ((div_lt_iff₀ (by positivity : 0 < (Nat.card J : ℝ) + 1)).mp hc) (sq_pos_of_pos hδ)
  have hw (j : J) : ∀ᶠ a : ℝ in 𝓝[>] 0, Metric.closedBall z a ⊆ D.atlas.U (i j) := by
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (D.atlas.chart (i j)).1 z (hi j).2
    filter_upwards [Ioo_mem_nhdsGT hr] with a ha
    exact (Metric.closedBall_subset_ball ha.2).trans hsub
  have hdisj (j l : J) : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ k in atTop, j ≠ l →
      Disjoint (D.compSet (i j) k ∩ (S (D.diag k)).position ⁻¹' Metric.ball z a)
        (D.compSet (i l) k ∩ (S (D.diag k)).position ⁻¹' Metric.ball z a) := by
    by_cases hjl : j = l
    · exact .of_forall fun _ ↦ .of_forall fun _ hne ↦ (hne hjl).elim
    obtain ⟨r, hr, hdr⟩ := D.O_compl_eventually_disjoint (i j) (i l) z
      ⟨hi j, hi l⟩ (hsep hjl)
    filter_upwards [Ioo_mem_nhdsGT hr] with a ha
    filter_upwards [hdr] with k hk _
    refine disjoint_left.mpr fun x hx hx' ↦ ?_
    exact (not_nonempty_iff_eq_empty.mpr hk)
      ⟨x, ⟨hx.1, hx'.1⟩, Metric.ball_subset_ball ha.2.le hx.2⟩
  obtain ⟨a, ha, hma, hva, hda⟩ := ((show ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a from
    self_mem_nhdsWithin).and (hfull.and ((eventually_all.mpr hw).and
      (eventually_all.mpr fun j ↦ eventually_all.mpr (hdisj j))))).exists
  have hA (j) : ∀ᶠ k in atTop, IsClosed (D.compSet (i j) k) ∧
      IsOpen (D.compSet (i j) k ∩ (S (D.diag k)).position ⁻¹' D.atlas.U (i j)) := by
    obtain ⟨_, _, he⟩ := D.eventually_embedded_compSet (i j)
    exact he.mono fun _ hk ↦ ⟨hk.1, hk.2.1⟩
  refine ⟨a * δ, mul_pos ha hδ, fun j ↦ (Metric.closedBall_subset_closedBall
    (mul_le_of_le_one_right ha.le (by linarith : δ ≤ 1))).trans (hva j), ?_⟩
  filter_upwards [D.strictMono_diag.tendsto_atTop.eventually hma, eventually_all.mpr hA,
    eventually_all.mpr fun j ↦ eventually_all.mpr (hda j),
    eventually_all.mpr fun j ↦ D.eventually_sheet_hits (i j) (hi j) (mul_pos ha hδ)]
    with k hk hAk hdk hhit
  obtain ⟨hm, he⟩ := hk
  rw [(S (D.diag k)).surfaceVarifoldMass_eq, measureReal_def,
    Measure.map_apply (S (D.diag k)).proper.continuous.measurable
      Metric.isOpen_ball.measurableSet] at hm
  exact ⟨hhit, cover_of_area_budget (S (D.diag k)) (fun j ↦ D.compSet (i j) k)
    (fun j ↦ D.atlas.U (i j)) ha hδ hδ' hfrac he.le hm hva hAk
    (fun j l ↦ hdk j l) hhit⟩

/-- One chart for each point of the immersion fiber at a regular point.
On a common ball, eventually every material point belongs to exactly one
of those charts' components. Every component occurs, even when distinct
sheets have the same image. All quantifiers use the original diagonal. -/
public theorem exists_fiber_material_cover
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k_seq t_seq S W (ν (-1)) Λ C B)
    {z : E} (hz : z ∈ (ν (-1)).support \ Q) :
    ∃ i : ↥(D.atlas.immersion ⁻¹' {z}) → D.atlas.ι,
      (∀ q, q.val ∈ range (D.atlas.ιMap (i q)) ∧ z ∈ D.atlas.D (i q) ∩ D.atlas.U (i q)) ∧
      (Pairwise fun q q' ↦ z ∉ D.atlas.O (i q) (i q')) ∧
      ∃ ρ > 0, (∀ q, Metric.closedBall z ρ ⊆ D.atlas.U (i q)) ∧
        ∀ᶠ k in atTop,
          (∀ q, (D.compSet (i q) k ∩ (S (D.diag k)).position ⁻¹' Metric.ball z ρ).Nonempty) ∧
          ∀ x, (S (D.diag k)).position x ∈ Metric.ball z ρ → ∃! q, x ∈ D.compSet (i q) k := by
  obtain ⟨hf, hc⟩ :=
    D.atlas.fiber_multiplicity_eq_density (D.fiber_finite z hz) (D.fiber_mult z hz)
  let := hf.to_subtype
  choose i a ha using fun q : ↥(D.atlas.immersion ⁻¹' {z}) ↦ D.atlas.ιMap_surjective q.val
  have hg (q) : D.atlas.G (i q) (a q).val = z := by
    rw [← D.atlas.immersion_comp_ιMap, ha]
    exact q.property
  have hi (q) : z ∈ D.atlas.D (i q) ∩ D.atlas.U (i q) := by
    rw [← hg q]
    exact ((D.atlas.chart (i q)).regular.2.2 _ (a q).property).1
  have hsep : Pairwise fun q q' ↦ z ∉ D.atlas.O (i q) (i q') := by
    intro q q' hne ho
    apply hne
    apply Subtype.ext
    rw [← ha q, ← ha q', D.atlas.ιMap_eq_iff, hg, hg]
    exact ⟨rfl, ho⟩
  exact ⟨i, fun q ↦ ⟨⟨a q, ha q⟩, hi q⟩, hsep,
    D.cover_of_distinct_sheets h hsel hz.1 i hi hsep hc⟩

end LeanGeometry.Ilmanen1995.UnconditionalShrinkerAtlasData
