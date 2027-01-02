module

public import LeanGeometry.Ilmanen1995.BallHypersurfaceSeparation
public import LeanGeometry.Ilmanen1995.EmbeddedRegularLocus
public import LeanGeometry.Ilmanen1995.ProjectionDiskGraphs
import LeanGeometry.Ilmanen1995.CountableSheetContact
import LeanGeometry.Ilmanen1995.SheetCrossing
import all LeanGeometry.Ilmanen1995.LabeledMaterialCuts

/-! # Unconditional closure of the embedded regular locus (Ilmanen 1995, Theorem 2 Step 1)

Assembles the prebuilt helpers from `EmbeddedRegularLocus`,
`EmbeddedHypersurfaceSeparation`, `BallHypersurfaceSeparation`,
`UnitComponentSmoothGraphs`, `LabeledImageLimits`, and `ProjectionDiskGraphs`
to prove `HasIntegralGaussianBlowup.embedded_regular_locus_smooth`.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold NNReal symmDiff Topology
open ProperImmersedSurfaceSlice

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

section TopologicalQuadrant

variable {E : Type*} [TopologicalSpace E]

/-- If two disjoint connected sets `S₁, S₂ ⊆ B` each separate an open preconnected
set `B` as `B ∩ frontier P_k = S_k` (with `P_k ⊆ B` open), then at least one of the
four quadrants `B ∩ (sheetSide P₁ b₁ ∩ sheetSide P₂ b₂)` is empty. -/
public theorem exists_empty_quadrant_of_disjoint_separators
    {B S₁ S₂ P₁ P₂ : Set E}
    (hB_open : IsOpen B) (hB_pre : IsPreconnected B)
    (hS₁_sub : S₁ ⊆ B) (hS₂_sub : S₂ ⊆ B)
    (hS₁_conn : IsConnected S₁) (hS₂_conn : IsConnected S₂)
    (hDisj : Disjoint S₁ S₂)
    (hP₁_open : IsOpen P₁) (hP₂_open : IsOpen P₂)
    (hP₁_sub : P₁ ⊆ B) (hP₂_sub : P₂ ⊆ B)
    (hF₁ : B ∩ frontier P₁ = S₁) (hF₂ : B ∩ frontier P₂ = S₂) :
    ∃ b₁ b₂ : Bool, B ∩ (sheetSide P₁ b₁ ∩ sheetSide P₂ b₂) = ∅ := by
  have hcl_eq : ∀ {S P : Set E}, IsOpen P → P ⊆ B → B ∩ frontier P = S →
      B ∩ closure P = P ∪ S := by
    intro S P hPo hPB hF
    rw [← hF]
    ext z; constructor
    · rintro ⟨hzB, hzC⟩
      by_cases hp : z ∈ P
      · exact Or.inl hp
      · exact Or.inr ⟨hzB, hzC, by rwa [hPo.interior_eq]⟩
    · rintro (hp | ⟨hzB, hzC, _⟩)
      · exact ⟨hPB hp, subset_closure hp⟩
      · exact ⟨hzB, hzC⟩
  have hcl_P₁ : B ∩ closure P₁ = P₁ ∪ S₁ := hcl_eq hP₁_open hP₁_sub hF₁
  have hcl_P₂ : B ∩ closure P₂ = P₂ ∪ S₂ := hcl_eq hP₂_open hP₂_sub hF₂
  have hside_of_conn : ∀ {Sₐ Sᵦ P : Set E},
      Sₐ ⊆ B → IsConnected Sₐ → Disjoint Sₐ Sᵦ → IsOpen P → P ⊆ B → B ∩ frontier P = Sᵦ →
      ∃ b : Bool, Disjoint Sₐ (closure (B ∩ sheetSide P b)) := by
    intro Sₐ Sᵦ P hSₐB hSₐC hD hPo hPB hF
    have hclP : B ∩ closure P = P ∪ Sᵦ := hcl_eq hPo hPB hF
    have hpart : Sₐ ⊆ P ∪ (B \ closure P) := fun z hz ↦ by
      by_cases hp : z ∈ P
      · exact Or.inl hp
      · right; refine ⟨hSₐB hz, fun hcl ↦ ?_⟩
        rcases (hclP ▸ ⟨hSₐB hz, hcl⟩ : z ∈ P ∪ Sᵦ) with h1 | h2
        · exact hp h1
        · exact disjoint_left.mp hD hz h2
    have hdisj_sides : Disjoint P (B \ closure P) :=
      disjoint_left.mpr fun _ hp ⟨_, hnc⟩ ↦ hnc (subset_closure hp)
    by_cases hhit : (Sₐ ∩ P).Nonempty
    · refine ⟨false, disjoint_left.mpr fun z hzS hzCl ↦ ?_⟩
      have hzP : z ∈ P := by
        by_contra hnot
        have hz2 : z ∈ B \ closure P := (hpart hzS).resolve_left hnot
        obtain ⟨x, hxS, hxP⟩ := hhit
        obtain ⟨w, _, hw1, hw2⟩ := hSₐC.isPreconnected P (B \ closure P) hPo
          (hB_open.sdiff isClosed_closure) hpart ⟨x, hxS, hxP⟩ ⟨z, hzS, hz2⟩
        exact disjoint_left.mp hdisj_sides hw1 hw2
      have hsub : B ∩ sheetSide P false ⊆ Pᶜ := fun _ hw ↦ hw.2
      exact (hPo.isClosed_compl.closure_subset_iff.mpr hsub hzCl) hzP
    · refine ⟨true, disjoint_left.mpr fun z hzS hzCl ↦ ?_⟩
      have hzNotP : z ∉ P := fun hp ↦ hhit ⟨z, hzS, hp⟩
      have hzNotSᵦ : z ∉ Sᵦ := disjoint_left.mp hD hzS
      have hsub : B ∩ sheetSide P true ⊆ P := fun _ hw ↦ hw.2
      rcases (hclP ▸ ⟨hSₐB hzS, closure_mono hsub hzCl⟩ : z ∈ P ∪ Sᵦ) with h1 | h2
      · exact hzNotP h1
      · exact hzNotSᵦ h2
  obtain ⟨b₁, hb₁⟩ := hside_of_conn hS₂_sub hS₂_conn hDisj.symm hP₁_open hP₁_sub hF₁
  obtain ⟨b₂, hb₂⟩ := hside_of_conn hS₁_sub hS₁_conn hDisj hP₂_open hP₂_sub hF₂
  refine ⟨b₁, b₂, ?_⟩
  let C : Set E := B ∩ (sheetSide P₁ b₁ ∩ sheetSide P₂ b₂)
  have hC_sub₁ : C ⊆ B ∩ sheetSide P₁ b₁ := fun _ h ↦ ⟨h.1, h.2.1⟩
  have hC_sub₂ : C ⊆ B ∩ sheetSide P₂ b₂ := fun _ h ↦ ⟨h.1, h.2.2⟩
  have hC_open : IsOpen C := by
    refine isOpen_iff_mem_nhds.mpr fun z hzC ↦ ?_
    have hzB : z ∈ B := hzC.1
    have h1 : ∀ᶠ w in 𝓝 z, w ∈ B ∧ w ∈ sheetSide P₁ b₁ := by
      cases b₁ with
      | true => exact (hB_open.inter hP₁_open).mem_nhds ⟨hzB, hzC.2.1⟩
      | false =>
        have hznP : z ∉ P₁ := hzC.2.1
        have hnotcl : z ∉ closure P₁ := fun hc ↦ by
          rcases (hcl_P₁ ▸ ⟨hzB, hc⟩ : z ∈ P₁ ∪ S₁) with h1 | hs₁
          · exact hznP h1
          · exact disjoint_left.mp hb₂ hs₁ (subset_closure (hC_sub₂ hzC))
        filter_upwards [(hB_open.sdiff isClosed_closure).mem_nhds ⟨hzB, hnotcl⟩] with w ⟨hwB, hwn⟩
        exact ⟨hwB, fun hp ↦ hwn (subset_closure hp)⟩
    have h2 : ∀ᶠ w in 𝓝 z, w ∈ sheetSide P₂ b₂ := by
      cases b₂ with
      | true => exact hP₂_open.mem_nhds hzC.2.2
      | false =>
        have hznP : z ∉ P₂ := hzC.2.2
        have hnotcl : z ∉ closure P₂ := fun hc ↦ by
          rcases (hcl_P₂ ▸ ⟨hzB, hc⟩ : z ∈ P₂ ∪ S₂) with h1 | hs₂
          · exact hznP h1
          · exact disjoint_left.mp hb₁ hs₂ (subset_closure (hC_sub₁ hzC))
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnotcl] with w hwn hp
        exact hwn (subset_closure hp)
    filter_upwards [h1, h2] with w ⟨hwB, hw1⟩ hw2
    exact ⟨hwB, hw1, hw2⟩
  have hcl_C_sub : B ∩ closure C ⊆ C := by
    rintro z ⟨hzB, hzCl⟩
    refine ⟨hzB, ?_, ?_⟩
    · cases b₁ with
      | true =>
        have hsub : C ⊆ P₁ := fun _ h ↦ h.2.1
        rcases (hcl_P₁ ▸ ⟨hzB, closure_mono hsub hzCl⟩ : z ∈ P₁ ∪ S₁) with hp | hs₁
        · exact hp
        · exact False.elim (disjoint_left.mp hb₂ hs₁ (closure_mono hC_sub₂ hzCl))
      | false =>
        intro hp
        have hsub : C ⊆ P₁ᶜ := fun _ h ↦ h.2.1
        exact (hP₁_open.isClosed_compl.closure_subset_iff.mpr hsub hzCl) hp
    · cases b₂ with
      | true =>
        have hsub : C ⊆ P₂ := fun _ h ↦ h.2.2
        rcases (hcl_P₂ ▸ ⟨hzB, closure_mono hsub hzCl⟩ : z ∈ P₂ ∪ S₂) with hp | hs₂
        · exact hp
        · exact False.elim (disjoint_left.mp hb₁ hs₂ (closure_mono hC_sub₁ hzCl))
      | false =>
        intro hp
        have hsub : C ⊆ P₂ᶜ := fun _ h ↦ h.2.2
        exact (hP₂_open.isClosed_compl.closure_subset_iff.mpr hsub hzCl) hp
  have hB_diff_open : IsOpen (B \ closure C) := hB_open.sdiff isClosed_closure
  by_contra hne
  have hCne : (B ∩ C).Nonempty := by
    rw [inter_eq_self_of_subset_right (fun (_ : E) (h : _ ∈ C) ↦ h.1)]
    exact nonempty_iff_ne_empty.mpr hne
  obtain ⟨z₀, hz₀⟩ := hS₁_conn.nonempty
  have hz₀_not : z₀ ∈ B \ closure C :=
    ⟨hS₁_sub hz₀, fun hcl ↦ disjoint_left.mp hb₂ hz₀ (closure_mono hC_sub₂ hcl)⟩
  obtain ⟨w, _, hwC, _, hwNC⟩ := hB_pre C (B \ closure C) hC_open hB_diff_open
    (fun z hzB ↦ by
      by_cases hc : z ∈ closure C
      · exact Or.inl (hcl_C_sub ⟨hzB, hc⟩)
      · exact Or.inr ⟨hzB, hc⟩)
    hCne ⟨z₀, hS₁_sub hz₀, hz₀_not⟩
  exact hwNC (subset_closure hwC)

end TopologicalQuadrant

section SlabTrapAndPhaseLimit

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- `frameCylinder e p δ h` is bounded, hence its closure is compact in finite dimensions. -/
public theorem isCompact_closure_frameCylinder
    (e : OrthonormalBasis (Fin 3) ℝ E) (p : E) (δ h : ℝ) :
    IsCompact (closure (frameCylinder e p δ h)) := by
  refine (isCompact_closedBall p (max δ 0 + max δ 0 + max h 0)).of_isClosed_subset
    isClosed_closure (closure_minimal ?_ Metric.isClosed_closedBall)
  intro z hz
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hsum := e.sum_repr' (z - p)
  rw [Fin.sum_univ_three] at hsum
  have h0 : |⟪e 0, z - p⟫_ℝ| ≤ max δ 0 := by
    have heq : ⟪e 0, z - p⟫_ℝ = (frameCoord e z - frameCoord e p).1 := by
      simp [frameCoord, inner_sub_right]
    rw [heq]
    exact ((show |(frameCoord e z - frameCoord e p).1| ≤ ‖frameCoord e z - frameCoord e p‖ from
      le_max_left _ _).trans hz.1.le).trans (le_max_left _ _)
  have h1 : |⟪e 1, z - p⟫_ℝ| ≤ max δ 0 := by
    have heq : ⟪e 1, z - p⟫_ℝ = (frameCoord e z - frameCoord e p).2 := by
      simp [frameCoord, inner_sub_right]
    rw [heq]
    exact ((show |(frameCoord e z - frameCoord e p).2| ≤ ‖frameCoord e z - frameCoord e p‖ from
      le_max_right _ _).trans hz.1.le).trans (le_max_left _ _)
  have h2 : |⟪e 2, z - p⟫_ℝ| ≤ max h 0 := by
    rw [real_inner_comm]
    exact hz.2.le.trans (le_max_left _ _)
  calc ‖z - p‖
      = ‖⟪e 0, z - p⟫_ℝ • e 0 + ⟪e 1, z - p⟫_ℝ • e 1 + ⟪e 2, z - p⟫_ℝ • e 2‖ := by rw [hsum]
    _ ≤ ‖⟪e 0, z - p⟫_ℝ • e 0 + ⟪e 1, z - p⟫_ℝ • e 1‖ + ‖⟪e 2, z - p⟫_ℝ • e 2‖ :=
        norm_add_le _ _
    _ ≤ (‖⟪e 0, z - p⟫_ℝ • e 0‖ + ‖⟪e 1, z - p⟫_ℝ • e 1‖) + ‖⟪e 2, z - p⟫_ℝ • e 2‖ := by
        linarith [norm_add_le (⟪e 0, z - p⟫_ℝ • e 0) (⟪e 1, z - p⟫_ℝ • e 1)]
    _ = |⟪e 0, z - p⟫_ℝ| + |⟪e 1, z - p⟫_ℝ| + |⟪e 2, z - p⟫_ℝ| := by
        simp [norm_smul, e.orthonormal.1]
    _ ≤ max δ 0 + max δ 0 + max h 0 := by linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
public theorem closure_frameCylinder_half_subset
    (e : OrthonormalBasis (Fin 3) ℝ E) (p : E) {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h) :
    closure (frameCylinder e p (δ / 2) (h / 2)) ⊆ frameCylinder e p δ h := by
  have hcl₁ : IsClosed {z : E | ‖frameCoord e z - frameCoord e p‖ ≤ δ / 2} :=
    isClosed_le (continuous_norm.comp ((frameCoord e).continuous.sub continuous_const))
      continuous_const
  have hcl₂ : IsClosed {z : E | |⟪z - p, e 2⟫_ℝ| ≤ h / 2} :=
    isClosed_le (continuous_abs.comp ((continuous_id.sub continuous_const).inner continuous_const))
      continuous_const
  intro z hz
  have h1 : ‖frameCoord e z - frameCoord e p‖ ≤ δ / 2 :=
    closure_minimal (fun w (hw : w ∈ frameCylinder e p (δ / 2) (h / 2)) ↦ hw.1.le) hcl₁ hz
  have h2 : |⟪z - p, e 2⟫_ℝ| ≤ h / 2 :=
    closure_minimal (fun w (hw : w ∈ frameCylinder e p (δ / 2) (h / 2)) ↦ hw.2.le) hcl₂ hz
  exact ⟨h1.trans_lt (half_lt_self hδ), h2.trans_lt (half_lt_self hh)⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
public theorem isOpen_frameCylinder
    (e : OrthonormalBasis (Fin 3) ℝ E) (p : E) (δ h : ℝ) :
    IsOpen (frameCylinder e p δ h) := by
  change IsOpen ({z : E | ‖frameCoord e z - frameCoord e p‖ < δ} ∩
    {z : E | |⟪z - p, e 2⟫_ℝ| < h})
  exact (isOpen_lt (continuous_norm.comp ((frameCoord e).continuous.sub continuous_const))
    continuous_const).inter
    (isOpen_lt (continuous_abs.comp ((continuous_id.sub continuous_const).inner continuous_const))
      continuous_const)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
public theorem convex_frameCylinder
    (e : OrthonormalBasis (Fin 3) ℝ E) (p : E) (δ h : ℝ) :
    Convex ℝ (frameCylinder e p δ h) := by
  intro x hx y hy a b ha hb hab
  have hpos : 0 < a ∨ 0 < b := by
    by_contra hnot; push Not at hnot; linarith
  refine ⟨?_, ?_⟩
  · have heq : frameCoord e (a • x + b • y) - frameCoord e p =
        a • (frameCoord e x - frameCoord e p) + b • (frameCoord e y - frameCoord e p) := by
      simp only [map_add, map_smul, smul_sub]
      rw [← add_sub_add_comm, ← add_smul, hab, one_smul]
    rw [heq]
    refine (norm_add_le _ _).trans_lt ?_
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
    rcases hpos with ha_pos | hb_pos
    · have h1 : a * ‖frameCoord e x - frameCoord e p‖ < a * δ :=
        mul_lt_mul_of_pos_left hx.1 ha_pos
      have h2 : b * ‖frameCoord e y - frameCoord e p‖ ≤ b * δ :=
        mul_le_mul_of_nonneg_left hy.1.le hb
      linarith [show a * δ + b * δ = δ by rw [← add_mul, hab, one_mul]]
    · have h1 : a * ‖frameCoord e x - frameCoord e p‖ ≤ a * δ :=
        mul_le_mul_of_nonneg_left hx.1.le ha
      have h2 : b * ‖frameCoord e y - frameCoord e p‖ < b * δ :=
        mul_lt_mul_of_pos_left hy.1 hb_pos
      linarith [show a * δ + b * δ = δ by rw [← add_mul, hab, one_mul]]
  · have heq : ⟪a • x + b • y - p, e 2⟫_ℝ = a * ⟪x - p, e 2⟫_ℝ + b * ⟪y - p, e 2⟫_ℝ := by
      have : a • x + b • y - p = a • (x - p) + b • (y - p) := by
        calc a • x + b • y - p = a • x + b • y - (a + b) • p := by rw [hab, one_smul]
          _ = a • (x - p) + b • (y - p) := by module
      rw [this, inner_add_left, inner_smul_left, inner_smul_left]
      simp
    rw [heq]
    refine (abs_add_le _ _).trans_lt ?_
    simp only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    rcases hpos with ha_pos | hb_pos
    · have h1 : a * |⟪x - p, e 2⟫_ℝ| < a * h := mul_lt_mul_of_pos_left hx.2 ha_pos
      have h2 : b * |⟪y - p, e 2⟫_ℝ| ≤ b * h := mul_le_mul_of_nonneg_left hy.2.le hb
      linarith [show a * h + b * h = h by rw [← add_mul, hab, one_mul]]
    · have h1 : a * |⟪x - p, e 2⟫_ℝ| ≤ a * h := mul_le_mul_of_nonneg_left hx.2.le ha
      have h2 : b * |⟪y - p, e 2⟫_ℝ| < b * h := mul_lt_mul_of_pos_left hy.2 hb_pos
      linarith [show a * h + b * h = h by rw [← add_mul, hab, one_mul]]

/-- Combine `symmDiff_lowerSheetPhase_subset_slab_of_trap` and `volume_slab_tendsto_zero`
when the slab trap holds for every fixed tolerance `ε > 0`. -/
public theorem tendsto_volume_symmDiff_lowerSheetPhase_of_eventually_trap
    (e : OrthonormalBasis (Fin 3) ℝ E) {p : E} {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h)
    {B₀ : Set E} (hB₀_sub : B₀ ⊆ frameCylinder e p δ h)
    {B S : ℕ → Set E} {u : Plane → ℝ} (hu_meas : Measurable u)
    (hu_bd : ∀ y ∈ Metric.ball (frameCoord e p) δ, |u y - ⟪p, e 2⟫_ℝ| < h / 4)
    (hU_sub : ∀ᶠ i in atTop, frameCylinder e p δ h ⊆ B i)
    (hS_trap : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∀ z ∈ frameCylinder e p δ h ∩ S i, |⟪z, e 2⟫_ℝ - u (frameCoord e z)| < ε)
    (hsep : ∀ᶠ i in atTop,
      frameGraphParam e (fun _ ↦ ⟪p, e 2⟫_ℝ + 3 * h / 4) (frameCoord e p) ∉
        connectedComponentIn (B i \ S i)
          (frameGraphParam e (fun _ ↦ ⟪p, e 2⟫_ℝ - 3 * h / 4) (frameCoord e p))) :
    let P := fun i ↦ connectedComponentIn (B i \ S i)
      (frameGraphParam e (fun _ ↦ ⟪p, e 2⟫_ℝ - 3 * h / 4) (frameCoord e p))
    let L := {z : E | ⟪z, e 2⟫_ℝ < u (frameCoord e z)}
    Tendsto (fun i ↦ (volume : Measure E) (B₀ ∩ (L ∆ P i))) atTop (𝓝 0) := by
  intro P L
  let εk : ℕ → ℝ := fun k ↦ min (h / 8) (1 / ((k : ℝ) + 1))
  have hεk_pos : ∀ k, 0 < εk k := fun k ↦ lt_min (by linarith) (by positivity)
  have hεk_lt : ∀ k, εk k < h / 4 := fun k ↦ (min_le_left _ _).trans_lt (by linarith)
  have hεk_tend : Tendsto εk atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) from
        tendsto_one_div_add_atTop_nhds_zero_nat)
      (fun k ↦ (hεk_pos k).le) (fun k ↦ min_le_right _ _)
  have hslab_tend := volume_slab_tendsto_zero e (p := p) hδ (h := h) hu_meas hεk_tend
  rw [ENNReal.tendsto_nhds_zero]
  intro δ_tol hδ_tol
  obtain ⟨k, hk⟩ := (hslab_tend.eventually (Iio_mem_nhds hδ_tol)).exists
  filter_upwards [hU_sub, hS_trap (εk k) (hεk_pos k), hsep] with i hUi hSi hsepi
  have hsub : B₀ ∩ (L ∆ P i) ⊆
      frameCylinder e p δ h ∩ {z : E | |⟪z, e 2⟫_ℝ - u (frameCoord e z)| < εk k} := by
    intro z ⟨hzB₀, hzSD⟩
    have hzCyl : z ∈ frameCylinder e p δ h := hB₀_sub hzB₀
    have hzSD' : z ∈ P i ∆ L := by rwa [symmDiff_comm] at hzSD
    exact ⟨hzCyl, symmDiff_lowerSheetPhase_subset_slab_of_trap e hδ (hεk_pos k) (hεk_lt k)
      hUi hu_bd hSi hsepi ⟨hzCyl, hzSD'⟩⟩
  exact (measure_mono hsub).trans hk.le

end SlabTrapAndPhaseLimit

section SupportEqFromBallSeparation

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Shrink a graph cylinder `(e, δ, h, u)` around `p` so that the smaller cylinder
`frameCylinder e p δ' h'` fits inside `Metric.ball p r₀` while keeping
`|u y - ⟪p, e 2⟫_ℝ| < h' / 4` on `Metric.ball (frameCoord e p) δ'`. -/
public theorem shrink_frameCylinder_in_ball
    (e : OrthonormalBasis (Fin 3) ℝ E) {p : E} {δ h r₀ : ℝ}
    (hδ : 0 < δ) (hh : 0 < h) (hr₀ : 0 < r₀)
    {u : Plane → ℝ}
    (hu_cont : ContinuousOn u (Metric.ball (frameCoord e p) δ))
    (hu_p : u (frameCoord e p) = ⟪p, e 2⟫_ℝ) :
    ∃ δ' h' : ℝ,
      0 < δ' ∧ δ' ≤ δ / 2 ∧
      0 < h' ∧ h' ≤ min (h / 2) (r₀ / 2) ∧
      frameCylinder e p δ' h' ⊆ Metric.ball p r₀ ∧
      (∀ y ∈ Metric.ball (frameCoord e p) δ', |u y - ⟪p, e 2⟫_ℝ| < h' / 4) := by
  let h' : ℝ := min (h / 2) (r₀ / 2)
  have hh'_pos : 0 < h' := lt_min (half_pos hh) (half_pos hr₀)
  have hh'_le : h' ≤ min (h / 2) (r₀ / 2) := le_rfl
  have hcont_at : ContinuousAt u (frameCoord e p) :=
    hu_cont.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hcont_at (h' / 4) (by linarith)
  let δ' : ℝ := min (δ / 2) (min δ₁ (r₀ / 4))
  have hδ'_pos : 0 < δ' := lt_min (half_pos hδ) (lt_min hδ₁_pos (by linarith))
  have hδ'_le : δ' ≤ δ / 2 := min_le_left _ _
  refine ⟨δ', h', hδ'_pos, hδ'_le, hh'_pos, hh'_le, ?_, ?_⟩
  · intro z hz
    rw [Metric.mem_ball, dist_eq_norm]
    have hsum := e.sum_repr' (z - p)
    rw [Fin.sum_univ_three] at hsum
    have h0 : |⟪e 0, z - p⟫_ℝ| ≤ δ' := by
      have heq : ⟪e 0, z - p⟫_ℝ = (frameCoord e z - frameCoord e p).1 := by
        simp [frameCoord, inner_sub_right]
      rw [heq]
      exact (show |(frameCoord e z - frameCoord e p).1| ≤ ‖frameCoord e z - frameCoord e p‖ from
        le_max_left _ _).trans hz.1.le
    have h1 : |⟪e 1, z - p⟫_ℝ| ≤ δ' := by
      have heq : ⟪e 1, z - p⟫_ℝ = (frameCoord e z - frameCoord e p).2 := by
        simp [frameCoord, inner_sub_right]
      rw [heq]
      exact (show |(frameCoord e z - frameCoord e p).2| ≤ ‖frameCoord e z - frameCoord e p‖ from
        le_max_right _ _).trans hz.1.le
    have h2 : |⟪e 2, z - p⟫_ℝ| < h' := by
      rw [real_inner_comm]
      exact hz.2
    have hδ'_r : δ' ≤ r₀ / 4 := (min_le_right _ _).trans (min_le_right _ _)
    have hh'_r : h' ≤ r₀ / 2 := min_le_right _ _
    calc ‖z - p‖
        = ‖⟪e 0, z - p⟫_ℝ • e 0 + ⟪e 1, z - p⟫_ℝ • e 1 + ⟪e 2, z - p⟫_ℝ • e 2‖ := by rw [hsum]
      _ ≤ ‖⟪e 0, z - p⟫_ℝ • e 0 + ⟪e 1, z - p⟫_ℝ • e 1‖ + ‖⟪e 2, z - p⟫_ℝ • e 2‖ :=
          norm_add_le _ _
      _ ≤ (‖⟪e 0, z - p⟫_ℝ • e 0‖ + ‖⟪e 1, z - p⟫_ℝ • e 1‖) + ‖⟪e 2, z - p⟫_ℝ • e 2‖ := by
          linarith [norm_add_le (⟪e 0, z - p⟫_ℝ • e 0) (⟪e 1, z - p⟫_ℝ • e 1)]
      _ = |⟪e 0, z - p⟫_ℝ| + |⟪e 1, z - p⟫_ℝ| + |⟪e 2, z - p⟫_ℝ| := by
          simp [norm_smul, e.orthonormal.1]
      _ < r₀ / 4 + r₀ / 4 + r₀ / 2 := by linarith
      _ = r₀ := by ring
  · intro y hy
    have hdy : dist y (frameCoord e p) < δ₁ :=
      (Metric.mem_ball.mp hy).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have h := hδ₁ hdy
    rwa [Real.dist_eq, hu_p] at h

omit [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M] [BorelSpace M] [BorelSpace E] in
public theorem isCompact_component_of_labeling
    {S : ProperImmersedSurfaceSlice M E} {p : E} {a r : ℝ} {m : ℕ} {A : Fin m → Set M}
    (hl : S.IsComponentLabeling p a r m A) (j : Fin m) :
    IsCompact (A j) := by
  obtain ⟨_, e_comp, he_comp⟩ := hl
  obtain ⟨x₀, hx₀⟩ := ConnectedComponents.surjective_coe (e_comp j)
  have hsub : A j ⊆ S.position ⁻¹' Metric.closedBall p r := by
    rw [he_comp j]
    rintro _ ⟨y, _, rfl⟩
    exact y.property
  have hK_cl : IsClosed (S.position ⁻¹' Metric.closedBall p r) :=
    Metric.isClosed_closedBall.preimage S.proper.continuous
  have hcl_comp : IsClosed (A j) := by
    rw [he_comp j]
    change IsClosed (Subtype.val '' (ConnectedComponents.mk ⁻¹' {e_comp j}))
    have hcomp_eq : Subtype.val '' (ConnectedComponents.mk ⁻¹' {e_comp j}) =
        connectedComponentIn (S.position ⁻¹' Metric.closedBall p r) x₀.val := by
      ext y; rw [connectedComponentIn_eq_image x₀.property]
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w, ConnectedComponents.coe_eq_coe'.mp (by simpa [hx₀] using hw), rfl⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w, by simpa [hx₀] using ConnectedComponents.coe_eq_coe'.mpr hw, rfl⟩
    rw [hcomp_eq]
    exact closure_eq_iff_isClosed.mp (Subset.antisymm (by
      have hconn := (isConnected_connectedComponentIn_iff.mpr x₀.property).closure
      have hsub' := hK_cl.closure_subset_iff.mpr (connectedComponentIn_subset _ x₀.val)
      have hmem := subset_closure (mem_connectedComponentIn x₀.property)
      exact hconn.2.subset_connectedComponentIn hmem hsub') subset_closure)
  exact (S.proper.isCompact_preimage (isCompact_closedBall p r)).of_isClosed_subset hcl_comp hsub

/-- At arbitrarily late common cuts, on each pair one of the four phase
quadrants has arbitrarily small volume. This suffices for the strong
maximum principle on the limiting smooth shrinker graphs. -/
public theorem multiplicity_smooth_of_small_cut_quadrants
    (hdim : Module.finrank ℝ E = 3)
    {W : Measure (SurfaceVarifoldPoint E)} [W.Regular]
    {A_tan : Set E} {θ : E → ℝ} {τ : A_tan → SurfacePlane E}
    (hg : HasSurfaceTangentGraph W A_tan θ τ)
    (hθ : HasIntegralPlaneTangents W θ)
    {S : ℕ → ProperImmersedSurfaceSlice M E}
    {p : E} {a s : ℝ} {m : ℕ} (hm : 0 < m)
    {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    (hL : HasLocalUnitComponents W θ p s V)
    (hcount : ∀ z ∈ Metric.ball p s, θ z =
      (Nat.card {j // z ∈ (surfaceVarifoldMass (V j)).support} : ℝ))
    (hgr : ∀ j, HasUnitSmoothShrinkerGraphAt (V j) (Metric.ball p s) p)
    {φ : ℕ → ℕ} {t : ℕ → ℝ} {A : ℕ → Fin m → Set M}
    (hV_reg : ∀ j, (V j).Regular)
    (ht : Tendsto t atTop (𝓝 s))
    (hl : ∀ i, (S (φ i)).IsComponentLabeling p a (t i) m (A i))
    (hEmb : ∀ i j, IsClosedEmbedding ((A i j).domRestrict (S (φ i)).position))
    (hPart : ∀ j, VagueMeasureTendsto (fun i ↦ (S (φ i)).partVarifold (A i j)) atTop (V j))
    (hv : VagueMeasureTendsto (fun i ↦ (S (φ i)).varifold) atTop W)
    (he : ∀ R, 0 < R → Tendsto (fun i ↦ (S (φ i)).defectEnergy 1 R) atTop (𝓝 0))
    (hsmall : ∀ j l, j ≠ l → ∀ δ > 0, ∃ᶠ i in atTop, ∀ P Q : Set E,
      Metric.ball p (t i) ∩ frontier P = (S (φ i)).position ''
        (A i j ∩ (S (φ i)).position ⁻¹' Metric.ball p (t i)) →
      Metric.ball p (t i) ∩ frontier Q = (S (φ i)).position ''
        (A i l ∩ (S (φ i)).position ⁻¹' Metric.ball p (t i)) →
      ∃ b c, (volume : Measure E) (Metric.ball p (t i) ∩ (sheetSide P b ∩ sheetSide Q c)) ≤ δ)
    (hsep_all :
      ∀ (e : Fin m → OrthonormalBasis (Fin 3) ℝ E)
        (δ h : Fin m → ℝ) (u : Fin m → Plane → ℝ),
      (∀ j, 0 < δ j ∧ 0 < h j ∧
        frameCylinder (e j) p (δ j) (h j) ⊆ Metric.ball p (s / 2) ∧
        ContDiffOn ℝ ∞ (u j) (Metric.ball (frameCoord (e j) p) (δ j)) ∧
        u j (frameCoord (e j) p) = ⟪p, e j 2⟫_ℝ ∧
        fderiv ℝ (u j) (frameCoord (e j) p) = 0 ∧
        (∀ y ∈ Metric.ball (frameCoord (e j) p) (δ j), |u j y - ⟪p, e j 2⟫_ℝ| ≤ h j / 4) ∧
        (∀ Q : SurfacePlane E,
          HasStrongSurfaceTangent (surfaceVarifoldMass (V j)).support p Q →
            ∀ v : E, ⟪Q.val v, e j 2⟫_ℝ = 0) ∧
        (surfaceVarifoldMass (V j)).support ∩ frameCylinder (e j) p (δ j) (h j) =
          {z ∈ frameCylinder (e j) p (δ j) (h j) | ⟪z, e j 2⟫_ℝ = u j (frameCoord (e j) z)}) →
      ∀ (δ' h' : Fin m → ℝ),
      (∀ j, 0 < δ' j ∧ δ' j ≤ δ j / 2 ∧ 0 < h' j ∧ h' j ≤ h j / 2 ∧
        frameCylinder (e j) p (δ' j) (h' j) ⊆ Metric.ball p (s / 2) ∧
        ∀ y ∈ Metric.ball (frameCoord (e j) p) (δ' j), |u j y - ⟪p, e j 2⟫_ℝ| < h' j / 4) →
      ∀ j,
        ∀ᶠ i in atTop,
          let B_i := Metric.ball p (t i)
          let A₀_i := A i j ∩ (S (φ i)).position ⁻¹' B_i
          let z_bot := frameGraphParam (e j) (fun _ ↦ ⟪p, e j 2⟫_ℝ - 3 * h' j / 4) (frameCoord (e j) p)
          let z_top := frameGraphParam (e j) (fun _ ↦ ⟪p, e j 2⟫_ℝ + 3 * h' j / 4) (frameCoord (e j) p)
          let P_i := connectedComponentIn (B_i \ (S (φ i)).position '' A₀_i) z_bot
          z_top ∉ P_i ∧ B_i ∩ frontier P_i = (S (φ i)).position '' A₀_i) :
    IsMultiplicitySmoothEmbeddedShrinkerAt W θ p ∧ IsSmoothEmbeddedShrinkerAt W p := by
  have hs_pos : 0 < s := hL.1
  choose e δ h u hdata using fun j : Fin m ↦ frame_graph_cylinder_setup hdim hs_pos (hgr j)
  choose δ' h' hshrink using fun j : Fin m ↦
    shrink_frameCylinder_in_ball (e j) (hdata j).1 (hdata j).2.1 (half_pos hs_pos)
      (hdata j).2.2.2.1.continuousOn (hdata j).2.2.2.2.1
  have hsep_j := hsep_all e δ h u hdata δ' h' (fun j ↦
    ⟨(hshrink j).1, (hshrink j).2.1, (hshrink j).2.2.1,
     (hshrink j).2.2.2.1.trans (min_le_left _ _),
     (hshrink j).2.2.2.2.1, (hshrink j).2.2.2.2.2⟩)
  let B_i (i : ℕ) : Set E := Metric.ball p (t i)
  let A₀ (i : ℕ) (j : Fin m) : Set M := A i j ∩ (S (φ i)).position ⁻¹' B_i i
  let z_bot (j : Fin m) : E :=
    frameGraphParam (e j) (fun _ ↦ ⟪p, e j 2⟫_ℝ - 3 * h' j / 4) (frameCoord (e j) p)
  let P (i : ℕ) (j : Fin m) : Set E :=
    connectedComponentIn (B_i i \ (S (φ i)).position '' A₀ i j) (z_bot j)
  let u_ext (j : Fin m) : Plane → ℝ :=
    (Metric.ball (frameCoord (e j) p) (δ' j)).indicator (u j)
  let L_ext (j : Fin m) : Set E := {z : E | ⟪z, e j 2⟫_ℝ < u_ext j (frameCoord (e j) z)}
  have ht_gt : ∀ᶠ i in atTop, s / 2 < t i := ht.eventually (lt_mem_nhds (half_lt_self hs_pos))
  have hphase_lim : ∀ j : Fin m,
      Tendsto (fun i ↦ (volume : Measure E) (frameCylinder (e j) p (δ' j) (h' j) ∩ (L_ext j ∆ P i j)))
        atTop (𝓝 0) := by
    intro j
    have _ : (V j).Regular := hV_reg j
    have hH_j := (IsComponentLabeling.image_limits (X := fun i ↦ S (φ i)) hθ hl ht hv he j
      (fun i ↦ hEmb i j) (hPart j)).2
    have hK_cyl : closure (frameCylinder (e j) p (δ' j) (h' j)) ⊆
        frameCylinder (e j) p (δ j) (h j) := by
      refine (closure_mono ?_).trans
        (closure_frameCylinder_half_subset (e j) p (hdata j).1 (hdata j).2.1)
      intro z hz
      exact ⟨hz.1.trans_le (hshrink j).2.1,
        hz.2.trans_le ((hshrink j).2.2.2.1.trans (min_le_left _ _))⟩
    have hK_comp : IsCompact (closure (frameCylinder (e j) p (δ' j) (h' j))) :=
      isCompact_closure_frameCylinder (e j) p (δ' j) (h' j)
    have hK_sub : closure (frameCylinder (e j) p (δ' j) (h' j)) ⊆ Metric.ball p s :=
      hK_cyl.trans ((hdata j).2.2.1.trans (Metric.ball_subset_ball (by linarith)))
    have hS_trap_ext : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
        ∀ z ∈ frameCylinder (e j) p (δ' j) (h' j) ∩ (S (φ i)).position '' A₀ i j,
          |⟪z, e j 2⟫_ℝ - u_ext j (frameCoord (e j) z)| < ε := by
      intro ε hε
      let K : Set E := closure (frameCylinder (e j) p (δ' j) (h' j))
      let F : Set E := {z ∈ K | ε ≤ |⟪z, e j 2⟫_ℝ - u j (frameCoord (e j) z)|}
      have hcont_gap : ContinuousOn (fun z : E ↦ |⟪z, e j 2⟫_ℝ - u j (frameCoord (e j) z)|) K := by
        have h1 : ContinuousOn (fun z : E ↦ ⟪z, e j 2⟫_ℝ) K :=
          (continuous_id.inner continuous_const).continuousOn
        have h2 : ContinuousOn (u j ∘ frameCoord (e j)) K :=
          (hdata j).2.2.2.1.continuousOn.comp (frameCoord (e j)).continuous.continuousOn
            fun z hz ↦ by simpa [Metric.mem_ball, dist_eq_norm] using (hK_cyl hz).1
        exact (h1.sub h2).abs
      have hF_closed : IsClosed F :=
        hcont_gap.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici
      have hF_comp : IsCompact F := hK_comp.of_isClosed_subset hF_closed (fun _ hx ↦ hx.1)
      have hF_disj : Disjoint F (surfaceVarifoldMass (V j)).support := by
        refine disjoint_left.mpr fun z ⟨hzK, hzge⟩ hzN ↦ ?_
        have hmem : z ∈ (surfaceVarifoldMass (V j)).support ∩ frameCylinder (e j) p (δ j) (h j) :=
          ⟨hzN, hK_cyl hzK⟩
        rw [(hdata j).2.2.2.2.2.2.2.2] at hmem
        have h0 : |⟪z, e j 2⟫_ℝ - u j (frameCoord (e j) z)| = 0 := by
          rw [hmem.2, sub_self, abs_zero]
        linarith
      obtain ⟨r, hr_pos, hr_disj⟩ :
          ∃ r > 0, Disjoint F (Metric.thickening r (surfaceVarifoldMass (V j)).support) := by
        by_cases hFne : F.Nonempty
        · obtain ⟨r, hr_pos, hr_sub⟩ := hF_comp.exists_thickening_subset_open
            Measure.isClosed_support.isOpen_compl
            (fun z hzF hzN ↦ disjoint_left.mp hF_disj hzF hzN)
          refine ⟨r, hr_pos, disjoint_left.mpr fun z hzF hzT ↦ ?_⟩
          obtain ⟨w, hwN, hwdist⟩ := Metric.mem_thickening_iff.mp hzT
          exact hr_sub (Metric.mem_thickening_iff.mpr ⟨z, hzF, by rwa [dist_comm]⟩) hwN
        · exact ⟨1, one_pos, by rw [not_nonempty_iff_eq_empty.mp hFne]; exact empty_disjoint _⟩
      filter_upwards [hH_j K hK_comp hK_sub r hr_pos] with i hi z ⟨hzU, hx⟩
      obtain ⟨x, hxA₀, rfl⟩ := hx
      have hy : frameCoord (e j) ((S (φ i)).position x) ∈ Metric.ball (frameCoord (e j) p) (δ' j) := by
        simpa [Metric.mem_ball, dist_eq_norm] using hzU.1
      simp only [u_ext, indicator_of_mem hy]
      by_contra hnot
      have hzF : (S (φ i)).position x ∈ F := ⟨subset_closure hzU, le_of_not_gt hnot⟩
      have hzT := hi.1 ⟨hzF.1, x, hxA₀.1, rfl⟩
      exact disjoint_left.mp hr_disj hzF hzT
    have hu_ext_meas : Measurable (u_ext j) := by
      have hsub_ball : Metric.ball (frameCoord (e j) p) (δ' j) ⊆
          Metric.ball (frameCoord (e j) p) (δ j) :=
        Metric.ball_subset_ball ((hshrink j).2.1.trans (half_le_self (hdata j).1.le))
      have hcont : ContinuousOn (u j) (Metric.ball (frameCoord (e j) p) (δ' j)) :=
        (hdata j).2.2.2.1.continuousOn.mono hsub_ball
      have hB : IsOpen (Metric.ball (frameCoord (e j) p) (δ' j)) := Metric.isOpen_ball
      refine measurable_of_isOpen fun U hU ↦ ?_
      by_cases h0 : (0 : ℝ) ∈ U
      · have h1 : (u_ext j ⁻¹' U) =
            (Metric.ball (frameCoord (e j) p) (δ' j) ∩ u j ⁻¹' U) ∪
              (Metric.ball (frameCoord (e j) p) (δ' j))ᶜ := by
          ext y; by_cases hy : y ∈ Metric.ball (frameCoord (e j) p) (δ' j) <;>
            simp [u_ext, hy, h0]
        rw [h1]
        exact (hcont.isOpen_inter_preimage hB hU).measurableSet.union hB.isClosed_compl.measurableSet
      · have h1 : (u_ext j ⁻¹' U) = Metric.ball (frameCoord (e j) p) (δ' j) ∩ u j ⁻¹' U := by
          ext y; by_cases hy : y ∈ Metric.ball (frameCoord (e j) p) (δ' j) <;>
            simp [u_ext, hy, h0]
        rw [h1]
        exact (hcont.isOpen_inter_preimage hB hU).measurableSet
    have hu_ext_bd : ∀ y ∈ Metric.ball (frameCoord (e j) p) (δ' j),
        |u_ext j y - ⟪p, e j 2⟫_ℝ| < h' j / 4 := by
      intro y hy
      simp only [u_ext, indicator_of_mem hy]
      exact (hshrink j).2.2.2.2.2 y hy
    have hU_in_Bi : ∀ᶠ i in atTop, frameCylinder (e j) p (δ' j) (h' j) ⊆ B_i i := by
      filter_upwards [ht_gt] with i hi
      exact (hshrink j).2.2.2.2.1.trans (Metric.ball_subset_ball hi.le)
    exact tendsto_volume_symmDiff_lowerSheetPhase_of_eventually_trap
      (e j) (hshrink j).1 (hshrink j).2.2.1 Subset.rfl hu_ext_meas
      hu_ext_bd hU_in_Bi hS_trap_ext ((hsep_j j).mono fun _ h ↦ h.1)
  let j₀ : Fin m := ⟨0, hm⟩
  refine hL.multiplicity_smooth_of_pairwise_support_eq hm hcount
    (fun j ↦ ?_)
    (fun hUo _ hUsub hsup j ↦ hL.marked_eq_of_support_eq hg hUo hUsub j j₀ (hsup j))
    (fun hUo hpU hUsub ↦ (hgr j₀).shrink hUo hpU hUsub)
  by_cases hj : j = j₀
  · subst hj
    exact ⟨Metric.ball p s, Metric.isOpen_ball, Metric.mem_ball_self hs_pos, Subset.rfl, rfl⟩
  · let U_pair : Set E :=
      frameCylinder (e j₀) p (δ' j₀) (h' j₀) ∩ frameCylinder (e j) p (δ' j) (h' j)
    have hU_pair_open : IsOpen U_pair :=
      (isOpen_frameCylinder (e j₀) p (δ' j₀) (h' j₀)).inter
        (isOpen_frameCylinder (e j) p (δ' j) (h' j))
    have hpU_pair : p ∈ U_pair :=
      ⟨⟨by simpa using (hshrink j₀).1, by simpa using (hshrink j₀).2.2.1⟩,
       ⟨by simpa using (hshrink j).1, by simpa using (hshrink j).2.2.1⟩⟩
    have hU_pair_sub_half : U_pair ⊆ Metric.ball p (s / 2) :=
      inter_subset_left.trans (hshrink j₀).2.2.2.2.1
    have hP0_pair :
        Tendsto (fun i ↦ (volume : Measure E) (U_pair ∩ (L_ext j₀ ∆ P i j₀))) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hphase_lim j₀)
        (fun _ ↦ zero_le) (fun _ ↦ measure_mono (inter_subset_inter_left _ inter_subset_left))
    have hP1_pair :
        Tendsto (fun i ↦ (volume : Measure E) (U_pair ∩ (L_ext j ∆ P i j))) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hphase_lim j)
        (fun _ ↦ zero_le) (fun _ ↦ measure_mono (inter_subset_inter_left _ inter_subset_right))
    have hnull_pair : ∃ b₁ b₂, (volume : Measure E)
        (U_pair ∩ (sheetSide (L_ext j₀) b₁ ∩ sheetSide (L_ext j) b₂)) = 0 := by
      by_contra! hpos
      obtain ⟨η, hη, hfour⟩ := eventually_four_sheet_quadrants volume hP0_pair hP1_pair hpos
      obtain ⟨i, htest, hti, hi₀, hi, hηi⟩ :=
        ((hsmall j₀ j (Ne.symm hj) η hη).and_eventually
          (ht_gt.and ((hsep_j j₀).and ((hsep_j j).and hfour)))).exists
      obtain ⟨b, c, hbc⟩ := htest (P i j₀) (P i j) hi₀.2 hi.2
      exact (hηi b c).not_ge ((measure_mono (inter_subset_inter_left _
        (hU_pair_sub_half.trans (Metric.ball_subset_ball hti.le)))).trans hbc)
    obtain ⟨b₁, b₂, hnull⟩ := hnull_pair
    have hnull' : (volume : Measure E)
        (U_pair ∩ (sheetSide {z : E | ⟪z, e j₀ 2⟫_ℝ < u j₀ (frameCoord (e j₀) z)} b₁ ∩
          sheetSide {z : E | ⟪z, e j 2⟫_ℝ < u j (frameCoord (e j) z)} b₂)) = 0 := by
      have heq_set :
          U_pair ∩ (sheetSide {z : E | ⟪z, e j₀ 2⟫_ℝ < u j₀ (frameCoord (e j₀) z)} b₁ ∩
            sheetSide {z : E | ⟪z, e j 2⟫_ℝ < u j (frameCoord (e j) z)} b₂) =
          U_pair ∩ (sheetSide (L_ext j₀) b₁ ∩ sheetSide (L_ext j) b₂) := by
        ext z; refine and_congr_right fun hz ↦ and_congr ?_ ?_
        · have hy : frameCoord (e j₀) z ∈ Metric.ball (frameCoord (e j₀) p) (δ' j₀) := by
            simpa [Metric.mem_ball, dist_eq_norm] using hz.1.1
          cases b₁ <;> simp [sheetSide, L_ext, u_ext, indicator_of_mem hy]
        · have hy : frameCoord (e j) z ∈ Metric.ball (frameCoord (e j) p) (δ' j) := by
            simpa [Metric.mem_ball, dist_eq_norm] using hz.2.1
          cases b₂ <;> simp [sheetSide, L_ext, u_ext, indicator_of_mem hy]
      rwa [heq_set]
    have hU_in_cyls :
        U_pair ⊆ frameCylinder (e j₀) p (δ j₀) (h j₀) ∩ frameCylinder (e j) p (δ j) (h j) :=
      inter_subset_inter
        (fun z hz ↦ ⟨hz.1.trans_le ((hshrink j₀).2.1.trans (half_le_self (hdata j₀).1.le)),
          hz.2.trans_le ((hshrink j₀).2.2.2.1.trans ((min_le_left _ _).trans (half_le_self (hdata j₀).2.1.le)))⟩)
        (fun z hz ↦ ⟨hz.1.trans_le ((hshrink j).2.1.trans (half_le_self (hdata j).1.le)),
          hz.2.trans_le ((hshrink j).2.2.2.1.trans ((min_le_left _ _).trans (half_le_self (hdata j).2.1.le)))⟩)
    obtain ⟨U_eq, hU_eq_open, hp_eq, hU_eq_sub, hsup_eq⟩ :=
      support_eq_of_null_sheetSide_inter hdim (e j₀) (e j)
        (hgr j₀) (hgr j)
        (hdata j₀).2.2.2.2.2.2.2.1 (hdata j).2.2.2.2.2.2.2.1
        (hdata j₀).1 (hdata j).1
        (hdata j₀).2.2.2.1 (hdata j).2.2.2.1
        (hdata j₀).2.2.2.2.1 (hdata j).2.2.2.2.1
        (hdata j₀).2.2.2.2.2.1 (hdata j).2.2.2.2.2.1
        hU_pair_open hpU_pair hU_in_cyls
        (hdata j₀).2.2.2.2.2.2.2.2 (hdata j).2.2.2.2.2.2.2.2 hnull'
    exact ⟨U_eq, hU_eq_open, hp_eq,
      hU_eq_sub.trans (hU_pair_sub_half.trans (Metric.ball_subset_ball (by linarith))), hsup_eq.symm⟩

/-- Given ball separation on the regular-cut ball `B_i = Metric.ball p (t i)` for every
component and countable contacts on arbitrarily late common cuts for each
pair of distinct labels, conclude pairwise
support equality near `p` and therefore multiplicity-`m` smooth embedded
self-shrinker structure at `p`. -/
public theorem multiplicity_smooth_of_countable_cut_contacts
    (hdim : Module.finrank ℝ E = 3)
    {W : Measure (SurfaceVarifoldPoint E)} [W.Regular]
    {A_tan : Set E} {θ : E → ℝ} {τ : A_tan → SurfacePlane E}
    (hg : HasSurfaceTangentGraph W A_tan θ τ)
    (hθ : HasIntegralPlaneTangents W θ)
    {S : ℕ → ProperImmersedSurfaceSlice M E}
    {p : E} {a s : ℝ} {m : ℕ} (hm : 0 < m)
    {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    (hL : HasLocalUnitComponents W θ p s V)
    (hcount : ∀ z ∈ Metric.ball p s, θ z =
      (Nat.card {j // z ∈ (surfaceVarifoldMass (V j)).support} : ℝ))
    (hgr : ∀ j, HasUnitSmoothShrinkerGraphAt (V j) (Metric.ball p s) p)
    {φ : ℕ → ℕ} {t : ℕ → ℝ} {A : ℕ → Fin m → Set M}
    (hV_reg : ∀ j, (V j).Regular)
    (ht : Tendsto t atTop (𝓝 s))
    (hl : ∀ i, (S (φ i)).IsComponentLabeling p a (t i) m (A i))
    (hEmb : ∀ i j, IsClosedEmbedding ((A i j).domRestrict (S (φ i)).position))
    (hPart : ∀ j, VagueMeasureTendsto (fun i ↦ (S (φ i)).partVarifold (A i j)) atTop (V j))
    (hv : VagueMeasureTendsto (fun i ↦ (S (φ i)).varifold) atTop W)
    (he : ∀ R, 0 < R → Tendsto (fun i ↦ (S (φ i)).defectEnergy 1 R) atTop (𝓝 0))
    (hcontacts : ∀ j l, j ≠ l → ∃ᶠ i in atTop,
      (Metric.ball p (t i) ∩ ((S (φ i)).position '' A i j ∩ (S (φ i)).position '' A i l)).Countable)
    (hsep_all :
      ∀ (e : Fin m → OrthonormalBasis (Fin 3) ℝ E)
        (δ h : Fin m → ℝ) (u : Fin m → Plane → ℝ),
      (∀ j, 0 < δ j ∧ 0 < h j ∧
        frameCylinder (e j) p (δ j) (h j) ⊆ Metric.ball p (s / 2) ∧
        ContDiffOn ℝ ∞ (u j) (Metric.ball (frameCoord (e j) p) (δ j)) ∧
        u j (frameCoord (e j) p) = ⟪p, e j 2⟫_ℝ ∧
        fderiv ℝ (u j) (frameCoord (e j) p) = 0 ∧
        (∀ y ∈ Metric.ball (frameCoord (e j) p) (δ j), |u j y - ⟪p, e j 2⟫_ℝ| ≤ h j / 4) ∧
        (∀ Q : SurfacePlane E,
          HasStrongSurfaceTangent (surfaceVarifoldMass (V j)).support p Q →
            ∀ v : E, ⟪Q.val v, e j 2⟫_ℝ = 0) ∧
        (surfaceVarifoldMass (V j)).support ∩ frameCylinder (e j) p (δ j) (h j) =
          {z ∈ frameCylinder (e j) p (δ j) (h j) | ⟪z, e j 2⟫_ℝ = u j (frameCoord (e j) z)}) →
      ∀ (δ' h' : Fin m → ℝ),
      (∀ j, 0 < δ' j ∧ δ' j ≤ δ j / 2 ∧ 0 < h' j ∧ h' j ≤ h j / 2 ∧
        frameCylinder (e j) p (δ' j) (h' j) ⊆ Metric.ball p (s / 2) ∧
        ∀ y ∈ Metric.ball (frameCoord (e j) p) (δ' j), |u j y - ⟪p, e j 2⟫_ℝ| < h' j / 4) →
      ∀ j,
        ∀ᶠ i in atTop,
          let B_i := Metric.ball p (t i)
          let A₀_i := A i j ∩ (S (φ i)).position ⁻¹' B_i
          let z_bot := frameGraphParam (e j) (fun _ ↦ ⟪p, e j 2⟫_ℝ - 3 * h' j / 4) (frameCoord (e j) p)
          let z_top := frameGraphParam (e j) (fun _ ↦ ⟪p, e j 2⟫_ℝ + 3 * h' j / 4) (frameCoord (e j) p)
          let P_i := connectedComponentIn (B_i \ (S (φ i)).position '' A₀_i) z_bot
          z_top ∉ P_i ∧ B_i ∩ frontier P_i = (S (φ i)).position '' A₀_i) :
    IsMultiplicitySmoothEmbeddedShrinkerAt W θ p ∧ IsSmoothEmbeddedShrinkerAt W p := by
  refine multiplicity_smooth_of_small_cut_quadrants hdim hg hθ hm hL hcount hgr hV_reg
    ht hl hEmb hPart hv he ?_ hsep_all
  intro j l hj δ hδ
  apply ((hcontacts j l hj).and_eventually (ht.eventually (Ioi_mem_nhds hL.1))).mono
  rintro i ⟨hct, hti⟩ P Q hp hq
  let f := (S (φ i)).position
  let U (v : Fin m) := A i v ∩ f ⁻¹' Metric.ball p (t i)
  have hinj (v : Fin m) : InjOn f (U v) :=
    (injOn_iff_injective.mpr (hEmb i v).injective).mono inter_subset_left
  have hcont : (f '' U j ∩ f '' U l).Countable := by
    apply hct.mono
    rintro _ ⟨⟨x, hx, rfl⟩, y, hy, heq⟩
    exact ⟨hx.2, ⟨x, hx.1, rfl⟩, y, hy.1, heq⟩
  have hc := (S (φ i)).proper.continuous
  obtain ⟨b, c, hbc⟩ := exists_sheetSide_inter_subset_contact
    (show 1 < Module.finrank ℝ Plane by simp) (show 1 < Module.finrank ℝ E by omega)
    (show 0 < t i from hti) (IsComponentLabeling.open_part (hl i) j)
    (isConnected_open_part_of_regular_cut (hl i) j) hc.continuousOn (hinj j)
    (IsComponentLabeling.open_part (hl i) l) (isConnected_open_part_of_regular_cut (hl i) l)
    hc.continuousOn (hinj l) hp hq hcont
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  exact ⟨b, c, ((hcont.mono hbc).measure_zero volume).trans_le hδ.le⟩

/-- Given ball separation on the regular-cut ball `B_i = Metric.ball p (t i)` for every
component `j : Fin m` of a unit-density component sequence, conclude pairwise
support equality near `p` and therefore multiplicity-`m` smooth embedded
self-shrinker structure at `p`. -/
public theorem multiplicity_smooth_of_component_ball_separation
    (hdim : Module.finrank ℝ E = 3)
    {W : Measure (SurfaceVarifoldPoint E)} [W.Regular]
    {A_tan : Set E} {θ : E → ℝ} {τ : A_tan → SurfacePlane E}
    (hg : HasSurfaceTangentGraph W A_tan θ τ)
    (hθ : HasIntegralPlaneTangents W θ)
    {S : ℕ → ProperImmersedSurfaceSlice M E}
    (hInj : ∀ k, Injective (S k).position)
    {p : E} {a s : ℝ} {m : ℕ} (hm : 0 < m)
    {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    (hL : HasLocalUnitComponents W θ p s V)
    (hcount : ∀ z ∈ Metric.ball p s, θ z =
      (Nat.card {j // z ∈ (surfaceVarifoldMass (V j)).support} : ℝ))
    (hgr : ∀ j, HasUnitSmoothShrinkerGraphAt (V j) (Metric.ball p s) p)
    {φ : ℕ → ℕ} {t : ℕ → ℝ} {A : ℕ → Fin m → Set M}
    (hV_reg : ∀ j, (V j).Regular)
    (ht : Tendsto t atTop (𝓝 s))
    (hl : ∀ i, (S (φ i)).IsComponentLabeling p a (t i) m (A i))
    (hEmb : ∀ i j, IsClosedEmbedding ((A i j).domRestrict (S (φ i)).position))
    (hPart : ∀ j, VagueMeasureTendsto (fun i ↦ (S (φ i)).partVarifold (A i j)) atTop (V j))
    (hv : VagueMeasureTendsto (fun i ↦ (S (φ i)).varifold) atTop W)
    (he : ∀ R, 0 < R → Tendsto (fun i ↦ (S (φ i)).defectEnergy 1 R) atTop (𝓝 0))
    (hsep_all :
      ∀ (e : Fin m → OrthonormalBasis (Fin 3) ℝ E)
        (δ h : Fin m → ℝ) (u : Fin m → Plane → ℝ),
      (∀ j, 0 < δ j ∧ 0 < h j ∧
        frameCylinder (e j) p (δ j) (h j) ⊆ Metric.ball p (s / 2) ∧
        ContDiffOn ℝ ∞ (u j) (Metric.ball (frameCoord (e j) p) (δ j)) ∧
        u j (frameCoord (e j) p) = ⟪p, e j 2⟫_ℝ ∧
        fderiv ℝ (u j) (frameCoord (e j) p) = 0 ∧
        (∀ y ∈ Metric.ball (frameCoord (e j) p) (δ j), |u j y - ⟪p, e j 2⟫_ℝ| ≤ h j / 4) ∧
        (∀ Q : SurfacePlane E,
          HasStrongSurfaceTangent (surfaceVarifoldMass (V j)).support p Q →
            ∀ v : E, ⟪Q.val v, e j 2⟫_ℝ = 0) ∧
        (surfaceVarifoldMass (V j)).support ∩ frameCylinder (e j) p (δ j) (h j) =
          {z ∈ frameCylinder (e j) p (δ j) (h j) | ⟪z, e j 2⟫_ℝ = u j (frameCoord (e j) z)}) →
      ∀ (δ' h' : Fin m → ℝ),
      (∀ j, 0 < δ' j ∧ δ' j ≤ δ j / 2 ∧ 0 < h' j ∧ h' j ≤ h j / 2 ∧
        frameCylinder (e j) p (δ' j) (h' j) ⊆ Metric.ball p (s / 2) ∧
        ∀ y ∈ Metric.ball (frameCoord (e j) p) (δ' j), |u j y - ⟪p, e j 2⟫_ℝ| < h' j / 4) →
      ∀ j,
        ∀ᶠ i in atTop,
          let B_i := Metric.ball p (t i)
          let A₀_i := A i j ∩ (S (φ i)).position ⁻¹' B_i
          let z_bot := frameGraphParam (e j) (fun _ ↦ ⟪p, e j 2⟫_ℝ - 3 * h' j / 4) (frameCoord (e j) p)
          let z_top := frameGraphParam (e j) (fun _ ↦ ⟪p, e j 2⟫_ℝ + 3 * h' j / 4) (frameCoord (e j) p)
          let P_i := connectedComponentIn (B_i \ (S (φ i)).position '' A₀_i) z_bot
          z_top ∉ P_i ∧ B_i ∩ frontier P_i = (S (φ i)).position '' A₀_i) :
    IsMultiplicitySmoothEmbeddedShrinkerAt W θ p ∧ IsSmoothEmbeddedShrinkerAt W p := by
  refine multiplicity_smooth_of_countable_cut_contacts hdim hg hθ hm hL hcount hgr
    hV_reg ht hl hEmb hPart hv he ?_ hsep_all
  intro j l hj
  apply Eventually.frequently
  refine Eventually.of_forall fun i ↦ (countable_empty : (∅ : Set E).Countable).mono ?_
  rintro z ⟨_, ⟨x, hx, hxz⟩, y, hy, hyz⟩
  have heq : x = y := hInj (φ i) (hxz.trans hyz.symm)
  subst y
  obtain ⟨_, e, he⟩ := hl i
  rw [he j] at hx
  rw [he l] at hy
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨d, hd, hdc⟩ := hy
  have hcd : c = d := Subtype.ext hdc.symm
  exact (hj (e.injective (hc.symm.trans (hcd.symm ▸ hd)))).elim

end SupportEqFromBallSeparation

section SingleTransverseSegment

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Lift `(y, h)` to a point of `E` in the orthonormal frame `e`. -/
@[expose] public noncomputable def frameLift (e : OrthonormalBasis (Fin 3) ℝ E) (y : Plane) (h : ℝ) : E :=
  y.1 • e 0 + y.2 • e 1 + h • e 2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
public theorem norm_sub_frameLift_lt_two_mul
    (e : OrthonormalBasis (Fin 3) ℝ E) {x : E} {c : Plane} {h d : ℝ}
    (hd : 0 < d)
    (hy : dist (frameCoord e x) c ≤ d)
    (hz : |⟪x, e 2⟫_ℝ - h| ≤ d) :
    x ∈ Metric.ball (frameLift e c h) (2 * d) := by
  rw [Metric.mem_ball, dist_eq_norm]
  have hsum := e.sum_repr' (x - frameLift e c h)
  rw [Fin.sum_univ_three] at hsum
  have h0 : ⟪e 0, x - frameLift e c h⟫_ℝ = (frameCoord e x).1 - c.1 := by
    simp [frameLift, frameCoord, inner_sub_right, inner_add_right, inner_smul_right,
      e.orthonormal.1]
  have h1 : ⟪e 1, x - frameLift e c h⟫_ℝ = (frameCoord e x).2 - c.2 := by
    simp [frameLift, frameCoord, inner_sub_right, inner_add_right, inner_smul_right,
      e.orthonormal.1]
  have h2 : ⟪e 2, x - frameLift e c h⟫_ℝ = ⟪x, e 2⟫_ℝ - h := by
    simp [frameLift, inner_sub_right, inner_add_right, inner_smul_right,
      e.orthonormal.1, real_inner_comm]
  have ha0 : |(frameCoord e x).1 - c.1| ≤ d := by
    have : |(frameCoord e x - c).1| ≤ ‖frameCoord e x - c‖ := le_max_left _ _
    exact this.trans (by simpa [dist_eq_norm] using hy)
  have ha1 : |(frameCoord e x).2 - c.2| ≤ d := by
    have : |(frameCoord e x - c).2| ≤ ‖frameCoord e x - c‖ := le_max_right _ _
    exact this.trans (by simpa [dist_eq_norm] using hy)
  have hsq : ‖x - frameLift e c h‖ ^ 2 ≤ 3 * d ^ 2 := by
    have hP : ∑ i : Fin 3, ‖⟪e i, x - frameLift e c h⟫_ℝ‖ ^ 2 = ‖x - frameLift e c h‖ ^ 2 := by
      have := e.sum_sq_norm_inner_right (x - frameLift e c h)
      simpa only [Fin.sum_univ_three] using this
    rw [← hP, Fin.sum_univ_three, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, sq_abs, h0, h1, h2]
    have s0 : ((frameCoord e x).1 - c.1) ^ 2 ≤ d ^ 2 := by nlinarith [abs_le.mp ha0]
    have s1 : ((frameCoord e x).2 - c.2) ^ 2 ≤ d ^ 2 := by nlinarith [abs_le.mp ha1]
    have s2 : (⟪x, e 2⟫_ℝ - h) ^ 2 ≤ d ^ 2 := by nlinarith [abs_le.mp hz]
    linarith
  nlinarith [norm_nonneg (x - frameLift e c h)]

omit [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M] [BorelSpace M]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Slab-slicing area bound: for any closed disk `closedBall c d` in the frame plane
and slab of half-height `ε`, the density bound `area(A ∩ ball z s) ≤ π (1 + η) s²`
implies `area(A ∩ g⁻¹(closedBall c d) ∩ slab) ≤ 4 π (1 + η) (ε d + d²)`,
linearly in `d` with no dependence on the number of disks. -/
public theorem area_preimage_closedBall_slab_le
    {S : ProperImmersedSurfaceSlice M E} {A : Set M}
    (e : OrthonormalBasis (Fin 3) ℝ E) {q : E} {c : Plane} {d ε η t_max : ℝ}
    (hd : 0 ≤ d) (hε : 0 < ε) (hη : 0 ≤ η) (ht_pos : 0 < t_max) (h2d : 2 * d ≤ t_max)
    (hDens : ∀ z : E, ∀ s ∈ Ioc (0 : ℝ) t_max,
      S.area (A ∩ S.position ⁻¹' Metric.ball z s) ≤ ENNReal.ofReal (Real.pi * (1 + η) * s ^ 2)) :
    S.area (A ∩ {x : M | dist (frameCoord e (S.position x)) c ≤ d ∧
      |⟪S.position x - q, e 2⟫_ℝ| ≤ ε}) ≤
      ENNReal.ofReal (4 * Real.pi * (1 + η) * (ε * d + d ^ 2)) := by
  set T : Set M := A ∩ {x : M | dist (frameCoord e (S.position x)) c ≤ d ∧
    |⟪S.position x - q, e 2⟫_ℝ| ≤ ε}
  rcases hd.eq_or_lt with rfl | hd_pos
  · -- d = 0: cover the vertical segment by N balls of radius 2ε/N and let N → ∞.
    simp only [mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0), ENNReal.ofReal_zero]
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    rw [zero_add]
    have hδ_pos : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
    let N : ℕ := Nat.ceil (max (4 * Real.pi * (1 + η) * ε ^ 2 / (δ : ℝ)) (2 * ε / t_max)) + 1
    have hN_pos : 0 < N := Nat.succ_pos _
    have hN_gt : max (4 * Real.pi * (1 + η) * ε ^ 2 / (δ : ℝ)) (2 * ε / t_max) < N := by
      have h1 : max (4 * Real.pi * (1 + η) * ε ^ 2 / (δ : ℝ)) (2 * ε / t_max) ≤
          (Nat.ceil (max (4 * Real.pi * (1 + η) * ε ^ 2 / (δ : ℝ)) (2 * ε / t_max)) : ℝ) :=
        Nat.le_ceil _
      push_cast [N]
      linarith
    let rN : ℝ := ε / N
    have hrN_pos : 0 < rN := div_pos hε (Nat.cast_pos.mpr hN_pos)
    have h2rN_le : 2 * rN ≤ t_max := by
      have h1 : 2 * ε / t_max < N := (le_max_right _ _).trans_lt hN_gt
      have hN_ge : 2 * ε ≤ N * t_max := ((div_lt_iff₀ ht_pos).mp h1).le
      change 2 * (ε / N) ≤ t_max
      rw [mul_div_assoc', div_le_iff₀ (Nat.cast_pos.mpr hN_pos)]
      linarith
    have hsub : T ⊆ ⋃ k : Fin N, A ∩ S.position ⁻¹'
        Metric.ball (frameLift e c (⟪q, e 2⟫_ℝ - ε + (2 * (k : ℝ) + 1) * rN)) (2 * rN) := by
      intro x ⟨hxA, hxy, hxz⟩
      have hxz' : |⟪S.position x, e 2⟫_ℝ - ⟪q, e 2⟫_ℝ| ≤ ε := by
        rwa [← inner_sub_left]
      have hlo : -ε ≤ ⟪S.position x, e 2⟫_ℝ - ⟪q, e 2⟫_ℝ := (abs_le.mp hxz').1
      have hhi : ⟪S.position x, e 2⟫_ℝ - ⟪q, e 2⟫_ℝ ≤ ε := (abs_le.mp hxz').2
      let s : ℝ := (⟪S.position x, e 2⟫_ℝ - ⟪q, e 2⟫_ℝ + ε) / (2 * rN)
      have hs0 : 0 ≤ s := div_nonneg (by linarith) (by positivity)
      have hsN : s ≤ N := by
        rw [div_le_iff₀ (by positivity)]
        have : (N : ℝ) * (2 * rN) = 2 * ε := by dsimp [rN]; field_simp
        linarith
      let k0 : ℕ := min (Nat.floor s) (N - 1)
      have hk0_lt : k0 < N := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hN_pos Nat.one_pos)
      refine mem_iUnion.mpr ⟨⟨k0, hk0_lt⟩, hxA, ?_⟩
      refine norm_sub_frameLift_lt_two_mul e hrN_pos (hxy.trans hrN_pos.le) ?_
      rw [abs_le]
      have hfl_le : (k0 : ℝ) ≤ s := (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le hs0)
      have hfl_gt : s ≤ (k0 : ℝ) + 1 := by
        rcases le_or_gt (Nat.floor s) (N - 1) with hle | hgt
        · rw [show k0 = Nat.floor s from min_eq_left hle]
          exact (Nat.lt_floor_add_one s).le
        · have hk0_eq : k0 = N - 1 := min_eq_right hgt.le
          rw [hk0_eq, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hN_pos.ne'), Nat.cast_one]
          linarith
      have h2rN_pos : 0 < 2 * rN := by positivity
      have hl1 : (k0 : ℝ) * (2 * rN) ≤ ⟪S.position x, e 2⟫_ℝ - ⟪q, e 2⟫_ℝ + ε :=
        (le_div_iff₀ h2rN_pos).mp hfl_le
      have hl2 : ⟪S.position x, e 2⟫_ℝ - ⟪q, e 2⟫_ℝ + ε ≤ ((k0 : ℝ) + 1) * (2 * rN) :=
        (div_le_iff₀ h2rN_pos).mp hfl_gt
      constructor <;> linarith
    calc S.area T
        ≤ S.area (⋃ k : Fin N, A ∩ S.position ⁻¹'
            Metric.ball (frameLift e c (⟪q, e 2⟫_ℝ - ε + (2 * (k : ℝ) + 1) * rN)) (2 * rN)) :=
          measure_mono hsub
      _ ≤ ∑ k : Fin N, S.area (A ∩ S.position ⁻¹'
            Metric.ball (frameLift e c (⟪q, e 2⟫_ℝ - ε + (2 * (k : ℝ) + 1) * rN)) (2 * rN)) :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ _k : Fin N, ENNReal.ofReal (Real.pi * (1 + η) * (2 * rN) ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ hDens _ _ ⟨by positivity, h2rN_le⟩
      _ = ENNReal.ofReal ((N : ℝ) * (Real.pi * (1 + η) * (2 * rN) ^ 2)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (δ : ℝ) := by
          apply ENNReal.ofReal_le_ofReal
          have heq : (N : ℝ) * (Real.pi * (1 + η) * (2 * rN) ^ 2) =
              4 * Real.pi * (1 + η) * ε ^ 2 / N := by
            dsimp [rN]; field_simp; ring
          rw [heq, div_le_iff₀ (Nat.cast_pos.mpr hN_pos)]
          have h1 : 4 * Real.pi * (1 + η) * ε ^ 2 / (δ : ℝ) < N :=
            (le_max_left _ _).trans_lt hN_gt
          have := (div_lt_iff₀ hδ_pos).mp h1
          linarith
      _ = (δ : ℝ≥0∞) := by simp [ENNReal.ofReal]
  · -- d > 0: slice [-ε, ε] into m = ⌈ε / d⌉ slabs of thickness 2d.
    let m : ℕ := Nat.ceil (ε / d)
    have hm_pos : 0 < m := Nat.ceil_pos.mpr (div_pos hε hd_pos)
    have hm_ge : ε ≤ (m : ℝ) * d := (div_le_iff₀ hd_pos).mp (Nat.le_ceil (ε / d))
    have hm_le : (m : ℝ) ≤ ε / d + 1 := (Nat.ceil_lt_add_one (div_pos hε hd_pos).le).le
    have hsub : T ⊆ ⋃ k : Fin m, A ∩ S.position ⁻¹'
        Metric.ball (frameLift e c (⟪q, e 2⟫_ℝ - ε + (2 * (k : ℝ) + 1) * d)) (2 * d) := by
      intro x ⟨hxA, hxy, hxz⟩
      have hxz' : |⟪S.position x, e 2⟫_ℝ - ⟪q, e 2⟫_ℝ| ≤ ε := by
        rwa [← inner_sub_left]
      have hlo : -ε ≤ ⟪S.position x, e 2⟫_ℝ - ⟪q, e 2⟫_ℝ := (abs_le.mp hxz').1
      have hhi : ⟪S.position x, e 2⟫_ℝ - ⟪q, e 2⟫_ℝ ≤ ε := (abs_le.mp hxz').2
      let s : ℝ := (⟪S.position x, e 2⟫_ℝ - ⟪q, e 2⟫_ℝ + ε) / (2 * d)
      have hs0 : 0 ≤ s := div_nonneg (by linarith) (by positivity)
      have hsm : s ≤ m := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      let k0 : ℕ := min (Nat.floor s) (m - 1)
      have hk0_lt : k0 < m := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hm_pos Nat.one_pos)
      refine mem_iUnion.mpr ⟨⟨k0, hk0_lt⟩, hxA, ?_⟩
      refine norm_sub_frameLift_lt_two_mul e hd_pos hxy ?_
      rw [abs_le]
      have hfl_le : (k0 : ℝ) ≤ s := (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le hs0)
      have hfl_gt : s ≤ (k0 : ℝ) + 1 := by
        rcases le_or_gt (Nat.floor s) (m - 1) with hle | hgt
        · rw [show k0 = Nat.floor s from min_eq_left hle]
          exact (Nat.lt_floor_add_one s).le
        · have hk0_eq : k0 = m - 1 := min_eq_right hgt.le
          rw [hk0_eq, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hm_pos.ne'), Nat.cast_one]
          linarith
      have h2d_pos : 0 < 2 * d := by positivity
      have hl1 : (k0 : ℝ) * (2 * d) ≤ ⟪S.position x, e 2⟫_ℝ - ⟪q, e 2⟫_ℝ + ε :=
        (le_div_iff₀ h2d_pos).mp hfl_le
      have hl2 : ⟪S.position x, e 2⟫_ℝ - ⟪q, e 2⟫_ℝ + ε ≤ ((k0 : ℝ) + 1) * (2 * d) :=
        (div_le_iff₀ h2d_pos).mp hfl_gt
      constructor <;> linarith
    calc S.area T
        ≤ S.area (⋃ k : Fin m, A ∩ S.position ⁻¹'
            Metric.ball (frameLift e c (⟪q, e 2⟫_ℝ - ε + (2 * (k : ℝ) + 1) * d)) (2 * d)) :=
          measure_mono hsub
      _ ≤ ∑ k : Fin m, S.area (A ∩ S.position ⁻¹'
            Metric.ball (frameLift e c (⟪q, e 2⟫_ℝ - ε + (2 * (k : ℝ) + 1) * d)) (2 * d)) :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ _k : Fin m, ENNReal.ofReal (Real.pi * (1 + η) * (2 * d) ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ hDens _ _ ⟨by positivity, h2d⟩
      _ = ENNReal.ofReal ((m : ℝ) * (Real.pi * (1 + η) * (2 * d) ^ 2)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (4 * Real.pi * (1 + η) * (ε * d + d ^ 2)) := by
          apply ENNReal.ofReal_le_ofReal
          have h1 : (m : ℝ) * (Real.pi * (1 + η) * (2 * d) ^ 2) ≤
              (ε / d + 1) * (Real.pi * (1 + η) * (2 * d) ^ 2) :=
            mul_le_mul_of_nonneg_right hm_le (by positivity)
          have h2 : (ε / d + 1) * (Real.pi * (1 + η) * (2 * d) ^ 2) =
              4 * Real.pi * (1 + η) * (ε * d + d ^ 2) := by
            field_simp; ring
          linarith

/-- For any finite-on-compacts measure `Λ` on `E` and any continuous map `f : Plane → E`
that is injective on `Metric.ball c r` (`r > 0`), there exists `y ∈ Metric.ball c r`
with `Λ {f y} = 0`. -/
public theorem exists_zero_atom_on_graph
    (Λ : Measure E) [IsFiniteMeasureOnCompacts Λ]
    {f : Plane → E} {c : Plane} {r : ℝ} (hr : 0 < r)
    (hf_cont : ContinuousOn f (Metric.ball c r))
    (hf_inj : InjOn f (Metric.ball c r)) :
    ∃ y ∈ Metric.ball c r, Λ {f y} = 0 := by
  let K : Set Plane := Metric.closedBall c (r / 2)
  have hK_sub : K ⊆ Metric.ball c r := Metric.closedBall_subset_ball (half_lt_self hr)
  have hK_comp : IsCompact K := isCompact_closedBall c (r / 2)
  have hΛ_fin : Λ (f '' K) < ⊤ :=
    (hK_comp.image_of_continuousOn (hf_cont.mono hK_sub)).measure_lt_top
  by_contra hAll
  push Not at hAll
  let L : ℕ → Set Plane := fun k ↦ {y ∈ K | ENNReal.ofReal (1 / ((k : ℝ) + 1)) ≤ Λ {f y}}
  have hL_fin : ∀ k : ℕ, (L k).Finite := by
    intro k
    by_contra hinf
    obtain ⟨s, hs_sub, hs_card⟩ := Set.Infinite.exists_subset_card_eq hinf
      (Nat.floor (Λ (f '' K)).toReal * (k + 1) + k + 2)
    have hsum_le : ∑ y ∈ s, Λ {f y} ≤ Λ (f '' K) := by
      calc ∑ y ∈ s, Λ {f y}
          = ∑ y ∈ s, Λ (f '' {y}) := by simp
        _ = Λ (⋃ y ∈ s, f '' {y}) := by
            rw [measure_biUnion_finset]
            · intro a ha b hb hab
              change Disjoint (f '' {a}) (f '' {b})
              rw [image_singleton, image_singleton, disjoint_singleton]
              exact fun heq ↦ hab (hf_inj (hK_sub (hs_sub ha).1) (hK_sub (hs_sub hb).1) heq)
            · intro a _; simp [image_singleton]
        _ ≤ Λ (f '' K) := measure_mono (iUnion₂_subset fun y hy ↦
            image_mono (singleton_subset_iff.mpr (hs_sub hy).1))
    have hsum_ge : (s.card : ℝ≥0∞) * ENNReal.ofReal (1 / ((k : ℝ) + 1)) ≤ ∑ y ∈ s, Λ {f y} := by
      calc (s.card : ℝ≥0∞) * ENNReal.ofReal (1 / ((k : ℝ) + 1))
          = ∑ _y ∈ s, ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by simp [nsmul_eq_mul]
        _ ≤ ∑ y ∈ s, Λ {f y} := Finset.sum_le_sum fun y hy ↦ (hs_sub hy).2
    have hle := hsum_ge.trans hsum_le
    rw [hs_card, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hle
    have hle_r : ((Nat.floor (Λ (f '' K)).toReal * (k + 1) + k + 2 : ℕ) : ℝ) *
        (1 / ((k : ℝ) + 1)) ≤ (Λ (f '' K)).toReal := by
      have hle' : ENNReal.ofReal (((Nat.floor (Λ (f '' K)).toReal * (k + 1) + k + 2 : ℕ) : ℝ) *
          (1 / ((k : ℝ) + 1))) ≤ ENNReal.ofReal (Λ (f '' K)).toReal := by
        simpa [ENNReal.ofReal_toReal hΛ_fin.ne] using hle
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle'
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hfl : (Λ (f '' K)).toReal < (Nat.floor (Λ (f '' K)).toReal : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hmul : ((Nat.floor (Λ (f '' K)).toReal * (k + 1) + k + 2 : ℕ) : ℝ) =
        ((Nat.floor (Λ (f '' K)).toReal : ℝ) + 1) * ((k : ℝ) + 1) + 1 := by push_cast; ring
    rw [hmul, mul_one_div, add_div, mul_div_cancel_right₀ _ hk_pos.ne'] at hle_r
    linarith [div_pos one_pos hk_pos]
  have hK_cnt : K.Countable := by
    have hcov : K ⊆ ⋃ k : ℕ, L k := by
      intro y hy
      have hne : Λ {f y} ≠ 0 := hAll y (hK_sub hy)
      have hlt : Λ {f y} < ⊤ := (measure_mono (singleton_subset_iff.mpr (mem_image_of_mem f hy))).trans_lt hΛ_fin
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / (Λ {f y}).toReal)
      refine mem_iUnion.mpr ⟨k, hy, ?_⟩
      rw [← ENNReal.ofReal_toReal hlt.ne]
      apply ENNReal.ofReal_le_ofReal
      have hpos : 0 < (Λ {f y}).toReal := ENNReal.toReal_pos hne hlt.ne
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      have := (div_lt_iff₀ hpos).mp hk
      linarith
    exact (countable_iUnion fun k ↦ (hL_fin k).countable).mono hcov
  have hI_sub : (fun t : ℝ ↦ (c.1 + t, c.2)) '' Ioo (0 : ℝ) (r / 2) ⊆ K := by
    rintro _ ⟨t, ht, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    simp [Prod.norm_def, abs_of_pos ht.1, ht.2.le, (half_pos hr).le]
  have hI_inj : Injective (fun t : ℝ ↦ (c.1 + t, c.2)) := fun a b hab ↦ by
    have := congrArg Prod.fst hab; linarith
  have hI_cnt : (Ioo (0 : ℝ) (r / 2)).Countable := by
    have hpre := (hK_cnt.mono hI_sub).preimage hI_inj
    rwa [preimage_image_eq _ hI_inj] at hpre
  exact (not_le_of_gt Cardinal.aleph0_lt_continuum) (by
    simpa [Cardinal.mk_Ioo_real (half_pos hr)] using Cardinal.le_aleph0_iff_set_countable.mpr hI_cnt)

omit [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M] [BorelSpace M]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Summing `area_preimage_closedBall_slab_le` over any finite family of closed
disks gives a bound depending only on `∑ d k`, independent of `t.card`. -/
public theorem area_preimage_finset_closedBall_slab_le
    {ι : Type*} {t : Finset ι}
    {S : ProperImmersedSurfaceSlice M E} {A : Set M}
    (e : OrthonormalBasis (Fin 3) ℝ E) {q : E}
    (c : ι → Plane) (d : ι → ℝ) {ε η t_max S_tot : ℝ}
    (hd : ∀ k ∈ t, 0 ≤ d k) (hε : 0 < ε) (hη : 0 ≤ η) (ht_pos : 0 < t_max)
    (hsum : ∑ k ∈ t, d k ≤ S_tot) (h2S : 2 * S_tot ≤ t_max)
    (hDens : ∀ z : E, ∀ s ∈ Ioc (0 : ℝ) t_max,
      S.area (A ∩ S.position ⁻¹' Metric.ball z s) ≤ ENNReal.ofReal (Real.pi * (1 + η) * s ^ 2)) :
    S.area (A ∩ {x : M | (frameCoord e (S.position x) ∈ ⋃ k ∈ t, Metric.closedBall (c k) (d k)) ∧
      |⟪S.position x - q, e 2⟫_ℝ| ≤ ε}) ≤
      ENNReal.ofReal (4 * Real.pi * (1 + η) * (ε * S_tot + S_tot ^ 2)) := by
  have hS_nn : 0 ≤ S_tot := (Finset.sum_nonneg hd).trans hsum
  have hsub : A ∩ {x : M | (frameCoord e (S.position x) ∈ ⋃ k ∈ t, Metric.closedBall (c k) (d k)) ∧
      |⟪S.position x - q, e 2⟫_ℝ| ≤ ε} ⊆
      ⋃ k ∈ t, A ∩ {x : M | dist (frameCoord e (S.position x)) (c k) ≤ d k ∧
        |⟪S.position x - q, e 2⟫_ℝ| ≤ ε} := by
    intro x ⟨hxA, hxy, hxz⟩
    obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hxy
    exact mem_iUnion₂.mpr ⟨k, hk, hxA, Metric.mem_closedBall.mp hxk, hxz⟩
  have hsum_sq : ∑ k ∈ t, d k ^ 2 ≤ S_tot ^ 2 := by
    calc ∑ k ∈ t, d k ^ 2
        ≤ (∑ k ∈ t, d k) ^ 2 := by
            have := Finset.sum_sq_le_sq_sum_of_nonneg (s := t) (f := d) hd
            exact this
      _ ≤ S_tot ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg hd) hsum 2
  calc S.area (A ∩ {x : M | (frameCoord e (S.position x) ∈ ⋃ k ∈ t, Metric.closedBall (c k) (d k)) ∧
          |⟪S.position x - q, e 2⟫_ℝ| ≤ ε})
      ≤ S.area (⋃ k ∈ t, A ∩ {x : M | dist (frameCoord e (S.position x)) (c k) ≤ d k ∧
          |⟪S.position x - q, e 2⟫_ℝ| ≤ ε}) := measure_mono hsub
    _ ≤ ∑ k ∈ t, S.area (A ∩ {x : M | dist (frameCoord e (S.position x)) (c k) ≤ d k ∧
          |⟪S.position x - q, e 2⟫_ℝ| ≤ ε}) := measure_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ t, ENNReal.ofReal (4 * Real.pi * (1 + η) * (ε * d k + d k ^ 2)) :=
        Finset.sum_le_sum fun k hk ↦ by
          have hdk_le : d k ≤ S_tot := (Finset.single_le_sum hd hk).trans hsum
          exact area_preimage_closedBall_slab_le e (hd k hk) hε hη ht_pos (by linarith) hDens
    _ = ENNReal.ofReal (∑ k ∈ t, 4 * Real.pi * (1 + η) * (ε * d k + d k ^ 2)) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun k hk ↦ by
          have := hd k hk; positivity]
    _ ≤ ENNReal.ofReal (4 * Real.pi * (1 + η) * (ε * S_tot + S_tot ^ 2)) := by
        apply ENNReal.ofReal_le_ofReal
        have heq : ∑ k ∈ t, 4 * Real.pi * (1 + η) * (ε * d k + d k ^ 2) =
            4 * Real.pi * (1 + η) * (ε * (∑ k ∈ t, d k) + ∑ k ∈ t, d k ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [heq]
        have h1 : ε * (∑ k ∈ t, d k) + ∑ k ∈ t, d k ^ 2 ≤ ε * S_tot + S_tot ^ 2 := by
          nlinarith
        exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- In `ℝ × ℝ` (with max norm, so closed balls are closed axis-aligned squares),
removing finitely many pairwise disjoint closed balls that stay strictly inside
an open ball leaves a connected set. -/
public theorem isConnected_ball_sdiff_disjoint_closedBalls
    {ι : Type*} [DecidableEq ι] (t : Finset ι) (y : Plane) (r : ℝ)
    (c : ι → Plane) (d : ι → ℝ)
    (hd : ∀ k ∈ t, 0 ≤ d k)
    (hSub : ∀ k ∈ t, Metric.closedBall (c k) (d k) ⊆ Metric.ball y r)
    (hDisj : ∀ k ∈ t, ∀ l ∈ t, k ≠ l →
      Disjoint (Metric.closedBall (c k) (d k)) (Metric.closedBall (c l) (d l)))
    (hr : 0 < r) :
    IsConnected (Metric.ball y r \ ⋃ k ∈ t, Metric.closedBall (c k) (d k)) := by
  classical
  -- Induction on `t`: removing one more closed square `Q = closedBall c₀ d₀` strictly inside
  -- `ball y r \ ⋃ k ∈ s, closedBall (c k) (d k)` keeps the set connected because a slightly
  -- enlarged open square around `Q` still avoids all other squares and `frontier (ball y r)`,
  -- and its square boundary is connected and contained in the new complement.
  induction t using Finset.induction_on with
  | empty =>
      simp [(convex_ball y r).isConnected (Metric.nonempty_ball.mpr hr)]
  | @insert a s has ih =>
      have hd_s : ∀ k ∈ s, 0 ≤ d k := fun k hk ↦ hd k (Finset.mem_insert_of_mem hk)
      have hSub_s : ∀ k ∈ s, Metric.closedBall (c k) (d k) ⊆ Metric.ball y r :=
        fun k hk ↦ hSub k (Finset.mem_insert_of_mem hk)
      have hDisj_s : ∀ k ∈ s, ∀ l ∈ s, k ≠ l →
          Disjoint (Metric.closedBall (c k) (d k)) (Metric.closedBall (c l) (d l)) :=
        fun k hk l hl hkl ↦ hDisj k (Finset.mem_insert_of_mem hk) l (Finset.mem_insert_of_mem hl) hkl
      have hconn_s := ih hd_s hSub_s hDisj_s
      set U_s : Set Plane := Metric.ball y r \ ⋃ k ∈ s, Metric.closedBall (c k) (d k)
      set Q : Set Plane := Metric.closedBall (c a) (d a)
      have hU_open : IsOpen U_s :=
        Metric.isOpen_ball.sdiff (isClosed_biUnion_finset fun k _ ↦ Metric.isClosed_closedBall)
      have hQ_sub : Q ⊆ U_s := fun z hz ↦
        ⟨hSub a (Finset.mem_insert_self a s) hz, by
          intro hmem
          obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.mp hmem
          have hne : a ≠ k := fun heq ↦ has (heq ▸ hk)
          exact Set.disjoint_left.mp (hDisj a (Finset.mem_insert_self a s) k
            (Finset.mem_insert_of_mem hk) hne) hz hzk⟩
      have hda : 0 ≤ d a := hd a (Finset.mem_insert_self a s)
      -- Choose a slightly larger radius `R > d a` such that `closedBall (c a) R ⊆ U_s`.
      have hQ_comp : IsCompact Q := isCompact_closedBall (c a) (d a)
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := hQ_comp.exists_cthickening_subset_open hU_open hQ_sub
      let R : ℝ := d a + δ / 2
      have hR_gt : d a < R := by dsimp [R]; linarith
      have hR_pos : 0 < R := by linarith
      have hB_sub : Metric.closedBall (c a) R ⊆ U_s := fun z hz ↦
        hδ_sub (Metric.mem_cthickening_iff.mpr <| by
          have hz_le : dist z (c a) ≤ R := Metric.mem_closedBall.mp hz
          by_cases hzQ : z ∈ Q
          · exact (Metric.infEDist_zero_of_mem hzQ).trans_le (bot_le)
          · have hz_gt : d a < dist z (c a) := not_le.mp (fun hle ↦ hzQ (Metric.mem_closedBall.mpr hle))
            let q : Plane := c a + (d a / dist z (c a)) • (z - c a)
            have hqQ : q ∈ Q := by
              rw [Metric.mem_closedBall, dist_eq_norm]
              simp only [q, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
                abs_of_nonneg (div_nonneg hda (lt_of_le_of_lt hda hz_gt).le)]
              rw [show ‖z - c a‖ = dist z (c a) from (dist_eq_norm z (c a)).symm,
                div_mul_cancel₀ _ (lt_of_le_of_lt hda hz_gt).ne']
            have hzq : dist z q ≤ δ := by
              have h1 : z - q = (1 - d a / dist z (c a)) • (z - c a) := by
                simp only [q]; module
              rw [dist_eq_norm, h1, norm_smul, Real.norm_eq_abs]
              have hcoef_nn : 0 ≤ 1 - d a / dist z (c a) :=
                sub_nonneg.mpr ((div_le_one (lt_of_le_of_lt hda hz_gt)).mpr hz_gt.le)
              rw [abs_of_nonneg hcoef_nn, show ‖z - c a‖ = dist z (c a) from (dist_eq_norm z (c a)).symm,
                sub_mul, one_mul, div_mul_cancel₀ _ (lt_of_le_of_lt hda hz_gt).ne']
              dsimp [R] at hz_le; linarith
            exact (Metric.infEDist_le_edist_of_mem hqQ).trans (by
              rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hzq))
      have hSph_sub : Metric.sphere (c a) R ⊆ U_s \ Q := fun z hz ↦
        ⟨hB_sub (Metric.sphere_subset_closedBall hz), by
          intro hmem
          have := Metric.mem_closedBall.mp hmem
          have := Metric.mem_sphere.mp hz
          linarith⟩
      have hSph_conn : IsConnected (Metric.sphere (c a) R) := by
        -- Square boundary in `ℝ × ℝ` is the union of 4 closed segments forming a cycle.
        let p0 : Plane := (c a + (-R, -R))
        let p1 : Plane := (c a + (R, -R))
        let p2 : Plane := (c a + (R, R))
        let p3 : Plane := (c a + (-R, R))
        have heq_sph : Metric.sphere (c a) R =
            segment ℝ p0 p1 ∪ segment ℝ p1 p2 ∪ segment ℝ p2 p3 ∪ segment ℝ p3 p0 := by
          ext z; simp only [Metric.mem_sphere, dist_eq_norm, Prod.norm_def,
            mem_union, segment_eq_image, mem_image, mem_Icc, p0, p1, p2, p3]
          constructor
          · intro hmax
            have h1 : |z.1 - (c a).1| ≤ R := (le_max_left _ _).trans_eq hmax
            have h2 : |z.2 - (c a).2| ≤ R := (le_max_right _ _).trans_eq hmax
            rcases max_choice |(z - c a).1| |(z - c a).2| with hl | hr'
            · have heq1 : |z.1 - (c a).1| = R := by simpa using hl.symm.trans hmax
              rcases eq_or_eq_neg_of_abs_eq heq1 with hx | hx
              · left; left; right
                refine ⟨(z.2 - (c a).2 + R) / (2 * R),
                  ⟨div_nonneg (by linarith [(abs_le.mp h2).1]) (by linarith),
                   (div_le_one (by linarith)).mpr (by linarith [(abs_le.mp h2).2])⟩, ?_⟩
                ext <;> simp <;> field_simp <;> nlinarith
              · right
                refine ⟨((c a).2 + R - z.2) / (2 * R),
                  ⟨div_nonneg (by linarith [(abs_le.mp h2).2]) (by linarith),
                   (div_le_one (by linarith)).mpr (by linarith [(abs_le.mp h2).1])⟩, ?_⟩
                ext <;> simp <;> field_simp <;> nlinarith
            · have heq2 : |z.2 - (c a).2| = R := by simpa using hr'.symm.trans hmax
              rcases eq_or_eq_neg_of_abs_eq heq2 with hy | hy
              · left; right
                refine ⟨((c a).1 + R - z.1) / (2 * R),
                  ⟨div_nonneg (by linarith [(abs_le.mp h1).2]) (by linarith),
                   (div_le_one (by linarith)).mpr (by linarith [(abs_le.mp h1).1])⟩, ?_⟩
                ext <;> simp <;> field_simp <;> nlinarith
              · left; left; left
                refine ⟨(z.1 - (c a).1 + R) / (2 * R),
                  ⟨div_nonneg (by linarith [(abs_le.mp h1).1]) (by linarith),
                   (div_le_one (by linarith)).mpr (by linarith [(abs_le.mp h1).2])⟩, ?_⟩
                ext <;> simp <;> field_simp <;> nlinarith
          · rintro (((⟨θ, ⟨h0, h1⟩, rfl⟩ | ⟨θ, ⟨h0, h1⟩, rfl⟩) | ⟨θ, ⟨h0, h1⟩, rfl⟩) | ⟨θ, ⟨h0, h1⟩, rfl⟩)
            · simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
              have hA : |((1 - θ) * ((c a).1 + -R) + θ * ((c a).1 + R)) - (c a).1| ≤ R := by
                rw [abs_le]; constructor <;> nlinarith
              have hB : |((1 - θ) * ((c a).2 + -R) + θ * ((c a).2 + -R)) - (c a).2| = R := by
                have : ((1 - θ) * ((c a).2 + -R) + θ * ((c a).2 + -R)) - (c a).2 = -R := by ring
                rw [this, abs_neg, abs_of_pos hR_pos]
              exact max_eq_right (hA.trans_eq hB.symm) |>.trans hB
            · simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
              have hA : |((1 - θ) * ((c a).1 + R) + θ * ((c a).1 + R)) - (c a).1| = R := by
                have : ((1 - θ) * ((c a).1 + R) + θ * ((c a).1 + R)) - (c a).1 = R := by ring
                rw [this, abs_of_pos hR_pos]
              have hB : |((1 - θ) * ((c a).2 + -R) + θ * ((c a).2 + R)) - (c a).2| ≤ R := by
                rw [abs_le]; constructor <;> nlinarith
              exact max_eq_left (hB.trans_eq hA.symm) |>.trans hA
            · simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
              have hA : |((1 - θ) * ((c a).1 + R) + θ * ((c a).1 + -R)) - (c a).1| ≤ R := by
                rw [abs_le]; constructor <;> nlinarith
              have hB : |((1 - θ) * ((c a).2 + R) + θ * ((c a).2 + R)) - (c a).2| = R := by
                have : ((1 - θ) * ((c a).2 + R) + θ * ((c a).2 + R)) - (c a).2 = R := by ring
                rw [this, abs_of_pos hR_pos]
              exact max_eq_right (hA.trans_eq hB.symm) |>.trans hB
            · simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
              have hA : |((1 - θ) * ((c a).1 + -R) + θ * ((c a).1 + -R)) - (c a).1| = R := by
                have : ((1 - θ) * ((c a).1 + -R) + θ * ((c a).1 + -R)) - (c a).1 = -R := by ring
                rw [this, abs_neg, abs_of_pos hR_pos]
              have hB : |((1 - θ) * ((c a).2 + R) + θ * ((c a).2 + -R)) - (c a).2| ≤ R := by
                rw [abs_le]; constructor <;> nlinarith
              exact max_eq_left (hB.trans_eq hA.symm) |>.trans hA
        rw [heq_sph]
        have hs01 : IsConnected (segment ℝ p0 p1) := (convex_segment p0 p1).isConnected ⟨p0, left_mem_segment ℝ p0 p1⟩
        have hs12 : IsConnected (segment ℝ p1 p2) := (convex_segment p1 p2).isConnected ⟨p1, left_mem_segment ℝ p1 p2⟩
        have hs23 : IsConnected (segment ℝ p2 p3) := (convex_segment p2 p3).isConnected ⟨p2, left_mem_segment ℝ p2 p3⟩
        have hs30 : IsConnected (segment ℝ p3 p0) := (convex_segment p3 p0).isConnected ⟨p3, left_mem_segment ℝ p3 p0⟩
        exact ((hs01.union ⟨p1, right_mem_segment _ _ _, left_mem_segment _ _ _⟩ hs12).union
          ⟨p2, Or.inr (right_mem_segment _ _ _), left_mem_segment _ _ _⟩ hs23).union
          ⟨p3, Or.inr (right_mem_segment _ _ _), left_mem_segment _ _ _⟩ hs30
      have heq_goal : Metric.ball y r \ ⋃ k ∈ insert a s, Metric.closedBall (c k) (d k) = U_s \ Q := by
        ext z; simp [U_s, Q, Finset.mem_insert]
        tauto
      rw [heq_goal]
      refine ⟨⟨c a + (R, 0), hSph_sub (by simp [Prod.norm_def, abs_of_pos hR_pos, hR_pos.le])⟩, ?_⟩
      intro V₁ V₂ hV₁ hV₂ hcov hne₁ hne₂
      -- Helper for the symmetric case: `sphere (c a) R ⊆ A`, `x ∈ (U_s \ Q) ∩ B`, gives intersection.
      have hstep : ∀ {A B : Set Plane}, IsOpen A → IsOpen B →
          U_s \ Q ⊆ A ∪ B → Metric.sphere (c a) R ⊆ A →
          ((U_s \ Q) ∩ A).Nonempty → ((U_s \ Q) ∩ B).Nonempty →
          ((U_s \ Q) ∩ (A ∩ B)).Nonempty := by
        intro A B hA hB hAB hSphA ⟨xA, hxA, hxAA⟩ ⟨xB, hxB, hxBB⟩
        by_cases hxB_in : xB ∈ Metric.closedBall (c a) R
        · have hxB_gt : d a < dist xB (c a) :=
            not_le.mp fun hle ↦ hxB.2 (Metric.mem_closedBall.mpr hle)
          have hxB_pos : 0 < dist xB (c a) := lt_of_le_of_lt hda hxB_gt
          let xSph : Plane := c a + (R / dist xB (c a)) • (xB - c a)
          have hxSph_mem : xSph ∈ Metric.sphere (c a) R := by
            rw [Metric.mem_sphere, dist_eq_norm]
            simp only [xSph, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg (div_nonneg hR_pos.le hxB_pos.le)]
            rw [show ‖xB - c a‖ = dist xB (c a) from (dist_eq_norm xB (c a)).symm,
              div_mul_cancel₀ _ hxB_pos.ne']
          have hseg_sub : segment ℝ xB xSph ⊆ U_s \ Q := by
            intro w hw
            obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := segment_eq_image ℝ xB xSph ▸ hw
            have hcoef_ge : 1 ≤ (1 - θ) + θ * (R / dist xB (c a)) := by
              have : 1 ≤ R / dist xB (c a) :=
                (one_le_div hxB_pos).mpr (Metric.mem_closedBall.mp hxB_in)
              nlinarith
            have hcoef_le : (1 - θ) + θ * (R / dist xB (c a)) ≤ R / dist xB (c a) := by
              have : 1 ≤ R / dist xB (c a) :=
                (one_le_div hxB_pos).mpr (Metric.mem_closedBall.mp hxB_in)
              nlinarith
            have hdiff : (1 - θ) • xB + θ • xSph - c a =
                ((1 - θ) + θ * (R / dist xB (c a))) • (xB - c a) := by
              simp only [xSph]; module
            have hw_dist : dist ((1 - θ) • xB + θ • xSph) (c a) =
                ((1 - θ) + θ * (R / dist xB (c a))) * dist xB (c a) := by
              rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
                abs_of_nonneg (by linarith)]
              simp [dist_eq_norm]
            refine ⟨hB_sub (Metric.mem_closedBall.mpr ?_), fun hmem ↦ ?_⟩
            · rw [hw_dist]
              calc ((1 - θ) + θ * (R / dist xB (c a))) * dist xB (c a)
                  ≤ (R / dist xB (c a)) * dist xB (c a) := mul_le_mul_of_nonneg_right hcoef_le hxB_pos.le
                _ = R := div_mul_cancel₀ _ hxB_pos.ne'
            · have := Metric.mem_closedBall.mp hmem
              rw [hw_dist] at this
              nlinarith
          have hseg_conn : IsConnected (segment ℝ xB xSph) :=
            (convex_segment xB xSph).isConnected ⟨xB, left_mem_segment ℝ xB xSph⟩
          obtain ⟨w, hw_seg, hwA, hwB⟩ := hseg_conn.2 A B hA hB (hseg_sub.trans hAB)
            ⟨xSph, right_mem_segment ℝ xB xSph, hSphA hxSph_mem⟩
            ⟨xB, left_mem_segment ℝ xB xSph, hxBB⟩
          exact ⟨w, hseg_sub hw_seg, hwA, hwB⟩
        · let WA : Set Plane := A ∪ Metric.ball (c a) R
          let WB : Set Plane := B \ Metric.closedBall (c a) R
          have hWA_open : IsOpen WA := hA.union Metric.isOpen_ball
          have hWB_open : IsOpen WB := hB.sdiff Metric.isClosed_closedBall
          have hU_cov : U_s ⊆ WA ∪ WB := fun z hz ↦ by
            by_cases hzc : z ∈ Metric.closedBall (c a) R
            · rcases (Metric.mem_closedBall.mp hzc).eq_or_lt with heq | hlt
              · exact Or.inl (Or.inl (hSphA (Metric.mem_sphere.mpr heq)))
              · exact Or.inl (Or.inr (Metric.mem_ball.mpr hlt))
            · have hzq : z ∉ Q := fun hmem ↦
                hzc (Metric.closedBall_subset_closedBall hR_gt.le hmem)
              rcases hAB ⟨hz, hzq⟩ with ha | hb
              · exact Or.inl (Or.inl ha)
              · exact Or.inr ⟨hb, hzc⟩
          obtain ⟨w, hwU, hwA, hwB⟩ := hconn_s.2 WA WB hWA_open hWB_open hU_cov
            ⟨xA, hxA.1, Or.inl hxAA⟩ ⟨xB, hxB.1, ⟨hxBB, hxB_in⟩⟩
          have hw_not_cl : w ∉ Metric.closedBall (c a) R := hwB.2
          have hw_not_Q : w ∉ Q := fun hmem ↦
            hw_not_cl (Metric.closedBall_subset_closedBall hR_gt.le hmem)
          have hwA' : w ∈ A := hwA.resolve_right fun hb ↦
            hw_not_cl (Metric.ball_subset_closedBall hb)
          exact ⟨w, ⟨hwU, hw_not_Q⟩, hwA', hwB.1⟩
      by_cases h1 : Metric.sphere (c a) R ⊆ V₁
      · exact hstep hV₁ hV₂ hcov h1 hne₁ hne₂
      · by_cases h2 : Metric.sphere (c a) R ⊆ V₂
        · obtain ⟨w, hw, hw2, hw1⟩ := hstep hV₂ hV₁ (by simpa [union_comm] using hcov) h2 hne₂ hne₁
          exact ⟨w, hw, hw1, hw2⟩
        · obtain ⟨z₁, hz₁, hz₁n⟩ := not_subset.mp h1
          obtain ⟨z₂, hz₂, hz₂n⟩ := not_subset.mp h2
          have hz₁₂ : z₁ ∈ V₂ := (hcov (hSph_sub hz₁)).resolve_left hz₁n
          have hz₂₁ : z₂ ∈ V₁ := (hcov (hSph_sub hz₂)).resolve_right hz₂n
          obtain ⟨w, hw, hw1, hw2⟩ := hSph_conn.2 V₁ V₂ hV₁ hV₂ (hSph_sub.trans hcov)
            ⟨z₂, hz₂, hz₂₁⟩ ⟨z₁, hz₁, hz₁₂⟩
          exact ⟨w, hSph_sub hw, hw1, hw2⟩

/-- Given a finite pairwise-disjoint family of closed balls in `Plane` with total
radius `< (b - a) / 2`, there exists `r₀ ∈ (a, b)` such that `Metric.ball y r₀`
minus the union of the balls is connected and every ball either stays strictly
inside `Metric.ball y r₀` or is completely disjoint from it. -/
public theorem exists_connected_ball_sdiff_closedBalls
    {ι : Type*} [DecidableEq ι] (t : Finset ι) (y : Plane) {a b : ℝ}
    (ha : 0 < a) (hab : a < b)
    (c : ι → Plane) (d : ι → ℝ)
    (hd : ∀ k ∈ t, 0 ≤ d k)
    (hDisj : ∀ k ∈ t, ∀ l ∈ t, k ≠ l →
      Disjoint (Metric.closedBall (c k) (d k)) (Metric.closedBall (c l) (d l)))
    (hSum : 2 * ∑ k ∈ t, d k < b - a) :
    ∃ r₀ ∈ Ioo a b,
      IsConnected (Metric.ball y r₀ \ ⋃ k ∈ t, Metric.closedBall (c k) (d k)) ∧
      (∀ k ∈ t, Disjoint (Metric.closedBall (c k) (d k)) (Metric.sphere y r₀)) := by
  let bad : Set ℝ := ⋃ k ∈ t, Icc (dist (c k) y - d k) (dist (c k) y + d k)
  have hbad_vol : (volume : Measure ℝ) bad < volume (Ioo a b) := by
    calc (volume : Measure ℝ) bad
        ≤ ∑ k ∈ t, volume (Icc (dist (c k) y - d k) (dist (c k) y + d k)) :=
          measure_biUnion_finset_le _ _
      _ = ∑ k ∈ t, ENNReal.ofReal (2 * d k) := Finset.sum_congr rfl fun k _ ↦ by
          rw [Real.volume_Icc]; congr 1; ring
      _ = ENNReal.ofReal (2 * ∑ k ∈ t, d k) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun k hk ↦ by linarith [hd k hk]),
            ← Finset.mul_sum]
      _ < ENNReal.ofReal (b - a) := ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr hab) |>.mpr hSum
      _ = volume (Ioo a b) := (Real.volume_Ioo).symm
  have hne : (Ioo a b \ bad).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp
    exact not_le_of_gt hbad_vol (measure_mono hemp)
  obtain ⟨r₀, hr₀, hr₀_not⟩ := hne
  have hr₀_pos : 0 < r₀ := ha.trans hr₀.1
  have hmiss : ∀ k ∈ t, Disjoint (Metric.closedBall (c k) (d k)) (Metric.sphere y r₀) := by
    intro k hk
    refine Set.disjoint_left.mpr fun z hz hzs ↦ hr₀_not ?_
    refine mem_iUnion₂.mpr ⟨k, hk, ?_, ?_⟩
    · have h1 := dist_triangle (c k) z y
      have h2 := Metric.mem_closedBall.mp hz
      have h3 := Metric.mem_sphere.mp hzs
      rw [dist_comm z (c k)] at h2
      linarith
    · have h1 := dist_triangle z (c k) y
      have h2 := Metric.mem_closedBall.mp hz
      have h3 := Metric.mem_sphere.mp hzs
      linarith
  let t_in : Finset ι := t.filter fun k ↦ dist (c k) y + d k < r₀
  have hSub_in : ∀ k ∈ t_in, Metric.closedBall (c k) (d k) ⊆ Metric.ball y r₀ := by
    intro k hk z hz
    have hlt := (Finset.mem_filter.mp hk).2
    rw [Metric.mem_ball]
    calc dist z y ≤ dist z (c k) + dist (c k) y := dist_triangle z (c k) y
      _ ≤ d k + dist (c k) y := by linarith [Metric.mem_closedBall.mp hz]
      _ < r₀ := by linarith
  have heq : Metric.ball y r₀ \ ⋃ k ∈ t, Metric.closedBall (c k) (d k) =
      Metric.ball y r₀ \ ⋃ k ∈ t_in, Metric.closedBall (c k) (d k) := by
    ext z; refine and_congr_right fun hz ↦ not_congr ⟨?_, ?_⟩
    · intro hmem
      obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.mp hmem
      refine mem_iUnion₂.mpr ⟨k, Finset.mem_filter.mpr ⟨hk, ?_⟩, hzk⟩
      by_contra hge; push Not at hge
      have hnot_bad : r₀ ∉ Icc (dist (c k) y - d k) (dist (c k) y + d k) :=
        fun h ↦ hr₀_not (mem_iUnion₂.mpr ⟨k, hk, h⟩)
      have hlo : r₀ < dist (c k) y - d k := by
        by_contra hle; push Not at hle
        exact hnot_bad ⟨hle, hge⟩
      have h1 := dist_triangle (c k) z y
      have h2 := Metric.mem_closedBall.mp hzk
      have h3 := Metric.mem_ball.mp hz
      rw [dist_comm z (c k)] at h2
      linarith
    · intro hmem
      obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.mp hmem
      exact mem_iUnion₂.mpr ⟨k, (Finset.mem_filter.mp hk).1, hzk⟩
  refine ⟨r₀, hr₀, ?_, hmiss⟩
  rw [heq]
  exact isConnected_ball_sdiff_disjoint_closedBalls t_in y r₀ c d
    (fun k hk ↦ hd k (Finset.mem_filter.mp hk).1)
    hSub_in
    (fun k hk l hl hkl ↦ hDisj k (Finset.mem_filter.mp hk).1 l (Finset.mem_filter.mp hl).1 hkl)
    hr₀_pos

end SingleTransverseSegment

end LeanGeometry.Ilmanen1995
