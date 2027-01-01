module

public import LeanGeometry.Ilmanen1995.EmbeddedAnnularEndComponents
public import LeanGeometry.Ilmanen1995.EmbeddedEndPlanarAnnuli
public import LeanGeometry.Ilmanen1995.EmbeddedEndSingleSheet
public import LeanGeometry.Ilmanen1995.EmbeddedPointRemoval
public import LeanGeometry.Ilmanen1995.EmbeddedRegularLocusTheorem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # End Decomposition Closure for Embedded Blowup Self-Shrinkers (Ilmanen 1995, Theorem 2)

Builds cleanly on `EmbeddedRegularLocusTheorem`, `EmbeddedAnnularEndComponents`,
`EmbeddedEndFlatness`, `EmbeddedEndPlanarAnnuli`, `EmbeddedEndSingleSheet`, and
`EmbeddedPointRemoval` to assemble `HasEmbeddedPuncturedDecomposition W Q`
for the curvature concentration set `Q` produced by
`HasIntegralGaussianBlowup.embedded_regular_locus_smooth`.

Main results (zero `sorry`, zero custom axioms, zero warnings):
1. `componentVarifold_isFiniteMeasureOnCompacts` and
   `componentVarifold_restrict_le_ambient`: basic finiteness and submeasure
   domination for a normalized component varifold
   `V_c = m⁻¹ • W.restrict (Prod.fst ⁻¹' W_sep)`.
2. `componentVarifold_mem_support_of_closure`: `q ∈ closure (spt ‖W‖ ∩ W_sep)`
   implies `q ∈ (surfaceVarifoldMass V_c).support`.
3. `hasEmbeddedAnnularEndAt_of_theta_eq_one`: constructs
   `HasEmbeddedAnnularEndAt W V_c q r₀` from a separated approaching component
   once its 2D density at `q` equals `1`.
4. `hasEmbeddedAnnularEndAt_of_dyadic_annuli`: discharges `θ_c = 1` from
   `HasDyadicSingleGraphAnnuli V_c q r₀` via `theta_eq_one_of_dyadic_plane_annuli`.
5. `hasEmbeddedAnnularEndAt_of_single_graph_annuli`: discharges `θ_c = 1` from
   `HasSingleGraphAnnuli V_c q r₀` via `theta_eq_one_of_single_graph_annuli`.
6. `hasEmbeddedAnnularEndAt_of_flat_plane_tangent_unit`: discharges `θ_c = 1`
   from a multiplicity-one spatial plane tangent of `V_c` at `q`.
7. `hasEmbeddedPuncturedDecomposition_of_dyadic_annuli`,
   `hasEmbeddedPuncturedDecomposition_of_single_graph_annuli`, and
   `hasEmbeddedPuncturedDecomposition_of_flat_plane_tangent_unit`:
   combine `exists_maximal_approaching_components`, the component end lemmas, and
   `unique_embedded_annular_end_of_unit_density` to deduce
   `HasEmbeddedPuncturedDecomposition W Q` for the concentration set `Q` from
   `HasIntegralGaussianBlowup.embedded_regular_locus_smooth`.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set Topology ProperImmersedSurfaceSlice
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

section ComponentVarifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
/-- A normalized restricted component varifold
`V_c = m⁻¹ • W.restrict (Prod.fst ⁻¹' W_c)` of a locally finite varifold `W`
is locally finite whenever `0 < m`. -/
public theorem componentVarifold_isFiniteMeasureOnCompacts
    {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
    {W_c : Set E} {m : ℕ} (hm : 0 < m) :
    IsFiniteMeasureOnCompacts (((m : ℝ≥0∞))⁻¹ • W.restrict (Prod.fst ⁻¹' W_c)) := by
  refine ⟨fun K hK ↦ ?_⟩
  rw [smul_apply, smul_eq_mul]
  have hinv : ((m : ℝ≥0∞))⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by exact_mod_cast hm.ne')
  have hle : W.restrict (Prod.fst ⁻¹' W_c) K ≤ W K :=
    Measure.restrict_le_self K
  exact ENNReal.mul_lt_top hinv.lt_top (lt_of_le_of_lt hle hK.measure_lt_top)

/-- A normalized restricted component varifold
`V_c = m⁻¹ • W.restrict (Prod.fst ⁻¹' W_c)` with `1 ≤ m` is dominated by `W`
on every ball `ball q r₀` containing `W_c`. -/
public theorem componentVarifold_restrict_le_ambient
    {W : Measure (SurfaceVarifoldPoint E)}
    {W_c : Set E} {q : E} {r₀ : ℝ} {m : ℕ} (hm : 1 ≤ m) (hWc_open : IsOpen W_c) :
    (((m : ℝ≥0∞))⁻¹ • W.restrict (Prod.fst ⁻¹' W_c)).restrict (Prod.fst ⁻¹' ball q r₀) ≤ W := by
  intro s
  have hmb : MeasurableSet (Prod.fst ⁻¹' ball q r₀ : Set (SurfaceVarifoldPoint E)) :=
    isOpen_ball.measurableSet.preimage measurable_fst
  rw [Measure.restrict_apply' hmb, smul_apply, smul_eq_mul, Measure.restrict_apply']
  · have hinv : ((m : ℝ≥0∞))⁻¹ ≤ 1 := by
      rw [ENNReal.inv_le_one]
      exact_mod_cast hm
    calc ((m : ℝ≥0∞))⁻¹ * W ((s ∩ Prod.fst ⁻¹' ball q r₀) ∩ Prod.fst ⁻¹' W_c)
        ≤ 1 * W ((s ∩ Prod.fst ⁻¹' ball q r₀) ∩ Prod.fst ⁻¹' W_c) :=
          mul_le_mul_of_nonneg_right hinv (by positivity)
      _ = W ((s ∩ Prod.fst ⁻¹' ball q r₀) ∩ Prod.fst ⁻¹' W_c) := one_mul _
      _ ≤ W s := measure_mono (inter_subset_left.trans inter_subset_left)
  · exact hWc_open.measurableSet.preimage measurable_fst

/-- Every point in `spt ‖W‖ ∩ W_c` belongs to the support of the normalized
restricted component varifold `V_c = m⁻¹ • W.restrict (Prod.fst ⁻¹' W_c)`. -/
public theorem mem_support_componentVarifold_of_mem
    {W : Measure (SurfaceVarifoldPoint E)}
    {W_c : Set E} {m : ℕ} (_hm : 0 < m) (hWc_open : IsOpen W_c)
    {x : E} (hx : x ∈ (surfaceVarifoldMass W).support ∩ W_c) :
    x ∈ (surfaceVarifoldMass (((m : ℝ≥0∞))⁻¹ • W.restrict (Prod.fst ⁻¹' W_c))).support := by
  rw [Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨O, hOU, hOopen, hxO⟩ := _root_.mem_nhds_iff.mp hU
  have hOW_open : IsOpen (O ∩ W_c) := hOopen.inter hWc_open
  have hposW : 0 < surfaceVarifoldMass W (O ∩ W_c) :=
    (Measure.mem_support_iff_forall x).mp hx.1 (O ∩ W_c) (hOW_open.mem_nhds ⟨hxO, hx.2⟩)
  have hVc_mass :
      surfaceVarifoldMass (((m : ℝ≥0∞))⁻¹ • W.restrict (Prod.fst ⁻¹' W_c)) (O ∩ W_c) =
        ((m : ℝ≥0∞))⁻¹ * surfaceVarifoldMass W (O ∩ W_c) := by
    unfold surfaceVarifoldMass
    rw [Measure.map_smul, smul_apply, smul_eq_mul,
      Measure.map_apply measurable_fst hOW_open.measurableSet,
      Measure.restrict_apply (hOW_open.measurableSet.preimage measurable_fst),
      Measure.map_apply measurable_fst hOW_open.measurableSet,
      preimage_inter, inter_assoc, inter_self]
    exact measurable_fst.aemeasurable
  have hposV : 0 < surfaceVarifoldMass (((m : ℝ≥0∞))⁻¹ • W.restrict (Prod.fst ⁻¹' W_c))
      (O ∩ W_c) := by
    rw [hVc_mass]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top m)) hposW.ne'
  exact hposV.trans_le (measure_mono (inter_subset_left.trans hOU))

/-- If `q ∈ closure (spt ‖W‖ ∩ W_c)`, then `q` lies in the support of the
normalized restricted component varifold `V_c = m⁻¹ • W.restrict (Prod.fst ⁻¹' W_c)`. -/
public theorem componentVarifold_mem_support_of_closure
    {W : Measure (SurfaceVarifoldPoint E)}
    {W_c : Set E} {m : ℕ} (hm : 0 < m) (hWc_open : IsOpen W_c)
    {q : E} (hq_cl : q ∈ closure ((surfaceVarifoldMass W).support ∩ W_c)) :
    q ∈ (surfaceVarifoldMass (((m : ℝ≥0∞))⁻¹ • W.restrict (Prod.fst ⁻¹' W_c))).support := by
  refine Measure.isClosed_support.closure_subset_iff.mpr ?_ hq_cl
  exact fun _ hx ↦ mem_support_componentVarifold_of_mem hm hWc_open hx

/-- The support of `V_c = m⁻¹ • W.restrict (Prod.fst ⁻¹' W_c)` inside
`ball q r₀ \ {q}` equals `spt ‖W‖ ∩ W_c` when `W_c` is open, contained in
`ball q r₀ \ {q}`, and `spt ‖W‖ ∩ W_c` is relatively closed in `ball q r₀ \ {q}`. -/
public theorem support_componentVarifold_inter_punctured
    {W : Measure (SurfaceVarifoldPoint E)}
    {W_c : Set E} {q : E} {r₀ : ℝ} {m : ℕ} (hm : 0 < m)
    (hWc_open : IsOpen W_c) (hWc_sub : W_c ⊆ ball q r₀ \ {q})
    (hrel_closed : closure ((surfaceVarifoldMass W).support ∩ W_c) ∩ ball q r₀ ⊆
      ((surfaceVarifoldMass W).support ∩ W_c) ∪ {q}) :
    (surfaceVarifoldMass (((m : ℝ≥0∞))⁻¹ • W.restrict (Prod.fst ⁻¹' W_c))).support ∩
        (ball q r₀ \ {q}) =
      (surfaceVarifoldMass W).support ∩ W_c := by
  let V_c : Measure (SurfaceVarifoldPoint E) :=
    ((m : ℝ≥0∞))⁻¹ • W.restrict (Prod.fst ⁻¹' W_c)
  ext x
  constructor
  · intro ⟨hxV, hxb, hxq⟩
    have hcl : x ∈ closure ((surfaceVarifoldMass W).support ∩ W_c) := by
      rw [_root_.mem_closure_iff]
      intro O hO hxO
      have hpos : 0 < surfaceVarifoldMass V_c O :=
        (Measure.mem_support_iff_forall x).mp hxV O (hO.mem_nhds hxO)
      have hOW : surfaceVarifoldMass V_c O =
          ((m : ℝ≥0∞))⁻¹ * surfaceVarifoldMass W (O ∩ W_c) := by
        unfold V_c surfaceVarifoldMass
        rw [Measure.map_smul, smul_apply, smul_eq_mul,
          Measure.map_apply measurable_fst hO.measurableSet,
          Measure.restrict_apply (hO.measurableSet.preimage measurable_fst),
          Measure.map_apply measurable_fst (hO.inter hWc_open).measurableSet,
          preimage_inter]
        exact measurable_fst.aemeasurable
      rw [hOW] at hpos
      have hposW : 0 < surfaceVarifoldMass W (O ∩ W_c) := by
        by_contra h0
        push Not at h0
        simp [nonpos_iff_eq_zero.mp h0] at hpos
      have hsupp_pos : 0 < surfaceVarifoldMass W ((O ∩ W_c) ∩ (surfaceVarifoldMass W).support) := by
        have h0 : surfaceVarifoldMass W ((O ∩ W_c) \ (surfaceVarifoldMass W).support) = 0 :=
          measure_mono_null (sdiff_subset_compl _ _) Measure.measure_compl_support
        have hms : MeasurableSet (surfaceVarifoldMass W).support :=
          Measure.isClosed_support.measurableSet
        have heq := measure_inter_add_sdiff (μ := surfaceVarifoldMass W) (O ∩ W_c) hms
        rw [h0, add_zero] at heq
        rwa [heq]
      obtain ⟨y, ⟨hyO, hyW⟩, hys⟩ := nonempty_of_measure_ne_zero hsupp_pos.ne'
      exact ⟨y, hyO, hys, hyW⟩
    rcases hrel_closed ⟨hcl, hxb⟩ with h | h
    · exact h
    · exact False.elim (hxq h)
  · intro hx
    exact ⟨mem_support_componentVarifold_of_mem hm hWc_open hx, hWc_sub hx.2⟩

omit [BorelSpace E] in
/-- Relative closedness of `A_h = spt ‖W‖ ∩ W_sep h` inside `ball q r₀` for a
pairwise-disjoint open-separated covering `spt ‖W‖ ∩ (ball q r₀ \ {q}) = ⋃ h, A_h`. -/
public theorem rel_closed_of_separated_cover
    {W : Measure (SurfaceVarifoldPoint E)} {q : E} {r₀ : ℝ} {s : ℕ}
    {A W_sep : Fin s → Set E}
    (hWspec : ∀ h, IsOpen (W_sep h) ∧ W_sep h ⊆ ball q r₀ \ {q})
    (hSuppW : ∀ h, (surfaceVarifoldMass W).support ∩ W_sep h = A h)
    (hWdisj : Pairwise fun h₁ h₂ ↦ Disjoint (W_sep h₁) (W_sep h₂))
    (hcover : (surfaceVarifoldMass W).support ∩ (ball q r₀ \ {q}) = ⋃ h, A h)
    (h : Fin s) :
    closure ((surfaceVarifoldMass W).support ∩ W_sep h) ∩ ball q r₀ ⊆
      ((surfaceVarifoldMass W).support ∩ W_sep h) ∪ {q} := by
  intro x ⟨hxcl, hxb⟩
  by_cases hxq : x = q
  · exact Or.inr hxq
  · left
    have hxs : x ∈ (surfaceVarifoldMass W).support :=
      Measure.isClosed_support.closure_subset_iff.mpr inter_subset_left hxcl
    have hmem : x ∈ ⋃ h', A h' := hcover ▸ ⟨hxs, hxb, hxq⟩
    obtain ⟨h', hxh'⟩ := mem_iUnion.mp hmem
    have hxeq : h' = h := by
      by_contra hne
      have hxW' : x ∈ W_sep h' := ((hSuppW h').symm ▸ hxh').2
      obtain ⟨y, hyW', hyin⟩ :=
        _root_.mem_closure_iff.mp hxcl (W_sep h') (hWspec h').1 hxW'
      exact Set.disjoint_left.mp (hWdisj hne) hyW' hyin.2
    rw [hxeq] at hxh'
    exact hSuppW h ▸ hxh'

/-- Assembles the core (density-independent) properties of a separated
approaching component varifold `V_c = m⁻¹ • W.restrict (Prod.fst ⁻¹' W_c)` on
`ball q r₀`: local finiteness, submeasure domination, support at `q`, weak static
shrinker equation on `ball q r₀`, unit 2D Hausdorff mass identity, unit density
on the punctured ball, and existence of a finite density `θ_c ≥ 1` at `q`. -/
public theorem componentVarifold_core_properties
    {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
    {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E}
    (hW : IsWeakStaticSurfaceShrinker W)
    (hg : HasSurfaceTangentGraph W A θ τ)
    (hInt : HasIntegralPlaneTangents W θ)
    {q : E} {r₀ : ℝ} (hr₀ : 0 < r₀)
    {W_c : Set E} {m : ℕ} (hm : 0 < m)
    (hWc_open : IsOpen W_c) (hWc_sub : W_c ⊆ ball q r₀ \ {q})
    (hθm : ∀ y ∈ (surfaceVarifoldMass W).support ∩ W_c, θ y = (m : ℝ))
    (hrel_closed : closure ((surfaceVarifoldMass W).support ∩ W_c) ∩ ball q r₀ ⊆
      ((surfaceVarifoldMass W).support ∩ W_c) ∪ {q})
    (hq_cl : q ∈ closure ((surfaceVarifoldMass W).support ∩ W_c))
    (hq_null : (μHE[2] : Measure E) {q} = 0) :
    let V_c : Measure (SurfaceVarifoldPoint E) :=
      ((m : ℝ≥0∞))⁻¹ • W.restrict (Prod.fst ⁻¹' W_c)
    IsFiniteMeasureOnCompacts V_c ∧
    V_c.restrict (Prod.fst ⁻¹' ball q r₀) ≤ W ∧
    q ∈ (surfaceVarifoldMass V_c).support ∧
    IsWeakStaticSurfaceShrinkerOn V_c (ball q r₀ \ {q}) ∧
    IsWeakStaticSurfaceShrinkerOn V_c (ball q r₀) ∧
    (surfaceVarifoldMass V_c).restrict (ball q r₀) =
      (μHE[2] : Measure E).restrict ((surfaceVarifoldMass V_c).support ∩ ball q r₀) ∧
    (∀ y ∈ ball q r₀ \ {q}, y ∈ (surfaceVarifoldMass V_c).support →
      Tendsto (fun r ↦ (surfaceVarifoldMass V_c).real (ball y r) / (Real.pi * r ^ 2))
        (𝓝[>] 0) (𝓝 1)) ∧
    ∃ θ_c : ℝ, 1 ≤ θ_c ∧
      Tendsto (fun r ↦ (surfaceVarifoldMass V_c).real (ball q r) / (Real.pi * r ^ 2))
        (𝓝[>] 0) (𝓝 θ_c) := by
  intro V_c
  have hfin : IsFiniteMeasureOnCompacts V_c :=
    componentVarifold_isFiniteMeasureOnCompacts hm
  let _ : IsFiniteMeasureOnCompacts V_c := hfin
  have hle : V_c.restrict (Prod.fst ⁻¹' ball q r₀) ≤ W :=
    componentVarifold_restrict_le_ambient hm hWc_open
  have hq_supp : q ∈ (surfaceVarifoldMass V_c).support :=
    componentVarifold_mem_support_of_closure hm hWc_open hq_cl
  have hPunct : IsWeakStaticSurfaceShrinkerOn V_c (ball q r₀ \ {q}) :=
    (isWeakStaticSurfaceShrinkerOn_of_separated_component hW
      (isOpen_ball.sdiff isClosed_singleton) hWc_open hWc_sub
      (fun y ⟨hys, hyb, hyq⟩ hycl ↦ by
        rcases hrel_closed ⟨hycl, hyb⟩ with h | h
        · exact h.2
        · exact False.elim (hyq h))
      hm).2.2
  have hExt : IsWeakStaticSurfaceShrinkerOn V_c (ball q r₀) :=
    isWeakStaticSurfaceShrinkerOn_ball_of_le_shrinker hW q hr₀ hle hPunct
  have hArea : (surfaceVarifoldMass V_c).restrict (ball q r₀) =
      (μHE[2] : Measure E).restrict ((surfaceVarifoldMass V_c).support ∩ ball q r₀) :=
    component_mass_restrict_eq_hausdorff hg hm hWc_open hWc_sub hθm hrel_closed hq_null
  have hsupp_p := support_componentVarifold_inter_punctured hm hWc_open hWc_sub hrel_closed
  have hDen_punct : ∀ y ∈ ball q r₀ \ {q}, y ∈ (surfaceVarifoldMass V_c).support →
      Tendsto (fun r ↦ (surfaceVarifoldMass V_c).real (ball y r) / (Real.pi * r ^ 2))
        (𝓝[>] 0) (𝓝 1) := by
    intro y hy_p hy_s
    have hy_in : y ∈ (surfaceVarifoldMass W).support ∩ W_c := hsupp_p ▸ ⟨hy_s, hy_p⟩
    exact component_density_tendsto_one_at_mem hInt hm hWc_open hθm hy_in
  obtain ⟨θ_c, _hθ_nn, hθ_lim⟩ := exists_finite_local_areaDensity hr₀ hExt
  have hθ_ge : 1 ≤ θ_c :=
    component_density_ge_one_at_center hr₀ hExt hq_cl
      (fun y hy ↦ component_density_tendsto_one_at_mem hInt hm hWc_open hθm hy) hθ_lim
  exact ⟨hfin, hle, hq_supp, hPunct, hExt, hArea, hDen_punct, θ_c, hθ_ge, hθ_lim⟩

/-- Assembles `HasEmbeddedAnnularEndAt W V_c q r₀` from a separated approaching
component once its 2D density at `q` equals `1`. -/
public theorem hasEmbeddedAnnularEndAt_of_theta_eq_one
    {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
    {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E}
    (hW : IsWeakStaticSurfaceShrinker W)
    (hg : HasSurfaceTangentGraph W A θ τ)
    (hInt : HasIntegralPlaneTangents W θ)
    {q : E} {r₀ : ℝ} (hr₀ : 0 < r₀)
    {W_c : Set E} {m : ℕ} (hm : 0 < m)
    (hWc_open : IsOpen W_c) (hWc_sub : W_c ⊆ ball q r₀ \ {q})
    (hθm : ∀ y ∈ (surfaceVarifoldMass W).support ∩ W_c, θ y = (m : ℝ))
    (hrel_closed : closure ((surfaceVarifoldMass W).support ∩ W_c) ∩ ball q r₀ ⊆
      ((surfaceVarifoldMass W).support ∩ W_c) ∪ {q})
    (hq_cl : q ∈ closure ((surfaceVarifoldMass W).support ∩ W_c))
    (hq_null : (μHE[2] : Measure E) {q} = 0)
    (hθ_one :
      let V_c : Measure (SurfaceVarifoldPoint E) :=
        ((m : ℝ≥0∞))⁻¹ • W.restrict (Prod.fst ⁻¹' W_c)
      Tendsto (fun r ↦ (surfaceVarifoldMass V_c).real (ball q r) / (Real.pi * r ^ 2))
        (𝓝[>] 0) (𝓝 1)) :
    HasEmbeddedAnnularEndAt W (((m : ℝ≥0∞))⁻¹ • W.restrict (Prod.fst ⁻¹' W_c)) q r₀ := by
  obtain ⟨hfin, hle, hq_supp, hPunct, _, hArea, hDen_punct, _⟩ :=
    componentVarifold_core_properties hW hg hInt hr₀ hm hWc_open hWc_sub hθm hrel_closed
      hq_cl hq_null
  refine ⟨hr₀, hfin, hle, hq_supp, hPunct, hArea, fun y hyb hys ↦ ?_⟩
  by_cases hyq : y = q
  · rwa [hyq]
  · exact hDen_punct y ⟨hyb, hyq⟩ hys

/-- Constructs `HasEmbeddedAnnularEndAt W V_c q r₀` from
`HasDyadicSingleGraphAnnuli V_c q r₀` via `theta_eq_one_of_dyadic_plane_annuli`. -/
public theorem hasEmbeddedAnnularEndAt_of_dyadic_annuli
    {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
    {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E}
    (hW : IsWeakStaticSurfaceShrinker W)
    (hg : HasSurfaceTangentGraph W A θ τ)
    (hInt : HasIntegralPlaneTangents W θ)
    {q : E} {r₀ : ℝ} (hr₀ : 0 < r₀)
    {W_c : Set E} {m : ℕ} (hm : 0 < m)
    (hWc_open : IsOpen W_c) (hWc_sub : W_c ⊆ ball q r₀ \ {q})
    (hθm : ∀ y ∈ (surfaceVarifoldMass W).support ∩ W_c, θ y = (m : ℝ))
    (hrel_closed : closure ((surfaceVarifoldMass W).support ∩ W_c) ∩ ball q r₀ ⊆
      ((surfaceVarifoldMass W).support ∩ W_c) ∪ {q})
    (hq_cl : q ∈ closure ((surfaceVarifoldMass W).support ∩ W_c))
    (hq_null : (μHE[2] : Measure E) {q} = 0)
    (hDyadic : HasDyadicSingleGraphAnnuli
      (((m : ℝ≥0∞))⁻¹ • W.restrict (Prod.fst ⁻¹' W_c)) q r₀) :
    HasEmbeddedAnnularEndAt W (((m : ℝ≥0∞))⁻¹ • W.restrict (Prod.fst ⁻¹' W_c)) q r₀ := by
  obtain ⟨hfin, _, _, _, hExt, hArea, _, θ_c, hθ_ge, hθ_lim⟩ :=
    componentVarifold_core_properties hW hg hInt hr₀ hm hWc_open hWc_sub hθm hrel_closed
      hq_cl hq_null
  let _ : IsFiniteMeasureOnCompacts (((m : ℝ≥0∞))⁻¹ • W.restrict (Prod.fst ⁻¹' W_c)) := hfin
  have hθ_eq : θ_c = 1 :=
    theta_eq_one_of_dyadic_plane_annuli hr₀ hExt hArea hθ_lim hθ_ge hDyadic
  rw [hθ_eq] at hθ_lim
  exact hasEmbeddedAnnularEndAt_of_theta_eq_one hW hg hInt hr₀ hm hWc_open hWc_sub hθm
    hrel_closed hq_cl hq_null hθ_lim

/-- Constructs `HasEmbeddedAnnularEndAt W V_c q r₀` from
`HasSingleGraphAnnuli V_c q r₀` via `theta_eq_one_of_single_graph_annuli`. -/
public theorem hasEmbeddedAnnularEndAt_of_single_graph_annuli
    {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
    {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E}
    (hW : IsWeakStaticSurfaceShrinker W)
    (hg : HasSurfaceTangentGraph W A θ τ)
    (hInt : HasIntegralPlaneTangents W θ)
    {q : E} {r₀ : ℝ} (hr₀ : 0 < r₀)
    {W_c : Set E} {m : ℕ} (hm : 0 < m)
    (hWc_open : IsOpen W_c) (hWc_sub : W_c ⊆ ball q r₀ \ {q})
    (hθm : ∀ y ∈ (surfaceVarifoldMass W).support ∩ W_c, θ y = (m : ℝ))
    (hrel_closed : closure ((surfaceVarifoldMass W).support ∩ W_c) ∩ ball q r₀ ⊆
      ((surfaceVarifoldMass W).support ∩ W_c) ∪ {q})
    (hq_cl : q ∈ closure ((surfaceVarifoldMass W).support ∩ W_c))
    (hq_null : (μHE[2] : Measure E) {q} = 0)
    (hSingle : HasSingleGraphAnnuli
      (((m : ℝ≥0∞))⁻¹ • W.restrict (Prod.fst ⁻¹' W_c)) q r₀) :
    HasEmbeddedAnnularEndAt W (((m : ℝ≥0∞))⁻¹ • W.restrict (Prod.fst ⁻¹' W_c)) q r₀ := by
  obtain ⟨hfin, _, _, _, hExt, hArea, _, θ_c, hθ_ge, hθ_lim⟩ :=
    componentVarifold_core_properties hW hg hInt hr₀ hm hWc_open hWc_sub hθm hrel_closed
      hq_cl hq_null
  let _ : IsFiniteMeasureOnCompacts (((m : ℝ≥0∞))⁻¹ • W.restrict (Prod.fst ⁻¹' W_c)) := hfin
  have hθ_eq : θ_c = 1 :=
    theta_eq_one_of_single_graph_annuli hr₀ hExt hArea hθ_lim hθ_ge hSingle
  rw [hθ_eq] at hθ_lim
  exact hasEmbeddedAnnularEndAt_of_theta_eq_one hW hg hInt hr₀ hm hWc_open hWc_sub hθm
    hrel_closed hq_cl hq_null hθ_lim

end ComponentVarifold

section DecompositionAssembly

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- In a 3-dimensional real inner product space, the 2-dimensional Euclidean
Hausdorff measure of every singleton is zero. -/
private theorem euclideanHausdorffArea_singleton_eq_zero
    (hdim : Module.finrank ℝ E = 3) (q : E) :
    (μHE[2] : Measure E) {q} = 0 := by
  let b : OrthonormalBasis (Fin 3) ℝ E := stdOrthonormalBasis ℝ E |>.reindex (finCongr hdim)
  let L : Submodule ℝ E := Submodule.span ℝ {b 0, b 1}
  have hL : Module.finrank ℝ L = 2 := by
    have horth : Orthonormal ℝ (b ∘ (![0, 1] : Fin 2 → Fin 3)) :=
      b.orthonormal.comp ![0, 1] (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)
    have hsp : Submodule.span ℝ (range (b ∘ (![0, 1] : Fin 2 → Fin 3))) = L := by
      congr 1; ext v; simp [eq_comm]
    rw [← hsp, finrank_span_eq_card horth.linearIndependent]
    simp
  have hν_orth : b 2 ∈ Lᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by
      rw [inner_add_left, hx, hy, add_zero]) (fun c x _ hx ↦ by
      rw [real_inner_smul_left, hx, mul_zero]) hv
    rintro _ (rfl | rfl)
    · exact b.orthonormal.2 (by decide : (0 : Fin 3) ≠ 2)
    · exact b.orthonormal.2 (by decide : (1 : Fin 3) ≠ 2)
  have hν_norm : ‖b 2‖ = 1 := b.orthonormal.1 2
  have hle : ∀ r : ℝ, 0 < r →
      (μHE[2] : Measure E) {q} ≤ ENNReal.ofReal (Real.pi * r ^ 2) := by
    intro r hr
    have hsub : ({q} : Set E) ⊆ (fun x : L ↦ q + (x : E) + (0 : ℝ) • b 2) '' ball (0 : L) r := by
      intro x hx
      rw [mem_singleton_iff.mp hx]
      exact ⟨0, mem_ball_self hr, by simp⟩
    have hlip : LipschitzOnWith (Real.toNNReal 0) (fun _ : L ↦ (0 : ℝ)) (ball (0 : L) r) :=
      LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ by simp
    have hbd := euclideanHausdorffArea_graph_image_le L hL hν_orth hν_norm q hr.le le_rfl
      subset_rfl hlip
    refine (measure_mono hsub).trans (hbd.trans_eq ?_)
    ring_nf
  have hlim : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (Real.pi * r ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ ↦ Real.pi * r ^ 2) := by fun_prop
    have ht : Tendsto (fun r : ℝ ↦ Real.pi * r ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp ht
    rw [ENNReal.ofReal_zero] at hcomp
    exact hcomp
  exact le_antisymm (ge_of_tendsto hlim (by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact hle r hr)) bot_le

/-- End-to-end assembly: if every isolated concentration point `q ∈ Q` admits a
separated approaching-component decomposition whose normalized components each
satisfy `HasEmbeddedAnnularEndAt`, then `unique_embedded_annular_end_of_unit_density`
collapses the count to `s = 1` and yields `HasEmbeddedPuncturedDecomposition W Q`. -/
public theorem hasEmbeddedPuncturedDecomposition_of_component_ends
    (hdim : Module.finrank ℝ E = 3)
    {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
    {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E} {Q : Set E}
    (hW : IsWeakStaticSurfaceShrinker W)
    (hg : HasSurfaceTangentGraph W A θ τ)
    (hReg : ∀ p ∈ (surfaceVarifoldMass W).support \ Q, IsSmoothEmbeddedShrinkerAt W p)
    (hEnds_all : ∀ q ∈ Q, ∃ (r₀ : ℝ) (s : ℕ) (A_comp W_sep : Fin s → Set E)
      (V_comp : Fin s → Measure (SurfaceVarifoldPoint E)),
      1 ≤ s ∧ ball q r₀ ∩ Q ⊆ {q} ∧
      (surfaceVarifoldMass W).support ∩ (ball q r₀ \ {q}) = ⋃ h, A_comp h ∧
      (Pairwise fun h₁ h₂ ↦ Disjoint (W_sep h₁) (W_sep h₂)) ∧
      (∀ h, A_comp h ⊆ W_sep h) ∧
      (∀ h, (surfaceVarifoldMass (V_comp h)).support ∩ (ball q r₀ \ {q}) = A_comp h) ∧
      (∀ h, HasEmbeddedAnnularEndAt W (V_comp h) q r₀)) :
    HasEmbeddedPuncturedDecomposition W Q := by
  refine ⟨hW, hReg, fun q hq ↦ ?_⟩
  obtain ⟨r₀, s, A_comp, W_sep, V_comp, hs, hiso, hcover, hdisj, hAW, hVs, hEnds⟩ :=
    hEnds_all q hq
  obtain ⟨_, hsupp_eq⟩ :=
    unique_embedded_annular_end_of_unit_density hdim hW hg hs hcover hdisj hAW hVs hEnds
  exact ⟨r₀, V_comp ⟨0, hs⟩, hiso, hsupp_eq, hEnds ⟨0, hs⟩⟩

/-- **Closure bridge from dyadic single-graph annuli on approaching components**:
given `HasIntegralGaussianBlowup`, `HasGaussianBlowupSelection`, and embedded
slices `∀ j, Injective (S j).position`, for all sufficiently small `ε > 0` there
is a curvature concentration set `Q` such that if every approaching component
varifold at each `q ∈ Q` satisfies `HasDyadicSingleGraphAnnuli`, then
`HasEmbeddedPuncturedDecomposition W Q` holds unconditionally. -/
public theorem hasEmbeddedPuncturedDecomposition_of_dyadic_annuli
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    {F : ℝ × M → E} {σ : ℝ → Measure M} {μ : ℝ → Measure E} {y : E} {T : ℝ}
    {k t : ℕ → ℝ} {S : ℕ → ProperImmersedSurfaceSlice M E} {ν : ℝ → Measure E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E} {P : ℝ → E → SurfacePlane E}
    {d C : ℝ} {B : ℝ → ℝ}
    (hdim : Module.finrank ℝ E = 3)
    (h : HasIntegralGaussianBlowup μ y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F σ y T k t S W (ν (-1)) Λ C B)
    (hInj : ∀ j, Injective (S j).position)
    (hAnn : ∀ q ∈ (ν (-1)).support,
      ∀ (r₀ : ℝ) (W_c : Set E) (m : ℕ),
        0 < r₀ → 0 < m → IsOpen W_c → W_c ⊆ ball q r₀ \ {q} →
        (∀ z ∈ (surfaceVarifoldMass W).support ∩ W_c, θ z = (m : ℝ)) →
        (closure ((surfaceVarifoldMass W).support ∩ W_c) ∩ ball q r₀ ⊆
          ((surfaceVarifoldMass W).support ∩ W_c) ∪ {q}) →
        q ∈ closure ((surfaceVarifoldMass W).support ∩ W_c) →
        HasDyadicSingleGraphAnnuli (((m : ℝ≥0∞))⁻¹ • W.restrict (Prod.fst ⁻¹' W_c)) q r₀) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ Q,
      HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B ∧
      HasEmbeddedPuncturedDecomposition W Q := by
  let _ : W.Regular := h.2.1
  have hW : IsWeakStaticSurfaceShrinker W := h.2.2.1
  have hg : HasSurfaceTangentGraph W A θ τ := h.2.2.2.2.1
  have hInt : HasIntegralPlaneTangents W θ := h.2.2.2.2.2.2.1
  have hsupp_eq : (surfaceVarifoldMass W).support = (ν (-1)).support := by
    rw [h.2.2.2.1]
  filter_upwards [h.embedded_regular_locus_smooth hdim hsel hInj] with ε ⟨Q, hQ, hreg_all⟩
  refine ⟨Q, hQ, ?_⟩
  refine hasEmbeddedPuncturedDecomposition_of_component_ends hdim hW hg
    (fun p hp ↦ (hreg_all p hp).2) (fun q hq ↦ ?_)
  have hq_supp_ν : q ∈ (ν (-1)).support := hQ.2.2.1 hq
  have hq_supp : q ∈ (surfaceVarifoldMass W).support := hsupp_eq.symm ▸ hq_supp_ν
  have hq_zero : surfaceVarifoldMass W {q} = 0 := surfaceVarifoldMass_singleton_eq_zero hg q
  obtain ⟨r₁, hr₁_pos, hr₁_le, hiso, hcond, _⟩ :=
    exists_isolating_radius_of_concentrationSet hQ hq zero_lt_one
  have hr₁_cond2 : (‖q‖ + r₁) * r₁ < 2 := by nlinarith
  have hReg_punct : ∀ p ∈ (surfaceVarifoldMass W).support ∩ (ball q r₁ \ {q}),
      IsMultiplicitySmoothEmbeddedShrinkerAt W θ p := fun p ⟨hpW, hpb, hpq⟩ ↦
    (hreg_all p ⟨hpW, fun hpQ ↦ hpq (hiso ⟨ball_subset_ball (by linarith) hpb, hpQ⟩)⟩).1
  obtain ⟨r₀, s, A_comp, W_sep, m, hr₀_pos, hr₀_lt, hs, hWspec, hSuppW, hApp, hm_const,
    hWdisj, hcover⟩ :=
    exists_finite_approaching_components_of_integral hdim hr₁_pos hr₁_le hr₁_cond2
      hW hInt hReg_punct hq_supp hq_zero
  let V_comp : Fin s → Measure (SurfaceVarifoldPoint E) :=
    fun i ↦ ((m i : ℝ≥0∞))⁻¹ • W.restrict (Prod.fst ⁻¹' W_sep i)
  have hrel (i : Fin s) :
      closure ((surfaceVarifoldMass W).support ∩ W_sep i) ∩ ball q r₀ ⊆
        ((surfaceVarifoldMass W).support ∩ W_sep i) ∪ {q} :=
    rel_closed_of_separated_cover hWspec hSuppW hWdisj hcover i
  have hq_null : (μHE[2] : Measure E) {q} = 0 := euclideanHausdorffArea_singleton_eq_zero hdim q
  refine ⟨r₀, s, A_comp, W_sep, V_comp, hs,
    fun x ⟨hxb, hxQ⟩ ↦ hiso ⟨ball_subset_ball (by linarith) hxb, hxQ⟩,
    hcover, hWdisj,
    fun i x hx ↦ ((hSuppW i).symm ▸ hx).2,
    fun i ↦ by
      rw [← hSuppW i]
      exact support_componentVarifold_inter_punctured (hm_const i).1 (hWspec i).1 (hWspec i).2
        (hrel i),
    fun i ↦ ?_⟩
  have hθm : ∀ z ∈ (surfaceVarifoldMass W).support ∩ W_sep i, θ z = (m i : ℝ) :=
    fun z hz ↦ (hm_const i).2 z (hSuppW i ▸ hz)
  have hq_cl : q ∈ closure ((surfaceVarifoldMass W).support ∩ W_sep i) := by
    rw [hSuppW i]; exact (hApp i).2
  exact hasEmbeddedAnnularEndAt_of_dyadic_annuli hW hg hInt hr₀_pos (hm_const i).1
    (hWspec i).1 (hWspec i).2 hθm (hrel i) hq_cl hq_null
    (hAnn q hq_supp_ν r₀ (W_sep i) (m i) hr₀_pos (hm_const i).1 (hWspec i).1 (hWspec i).2
      hθm (hrel i) hq_cl)

/-- **Global negative-time smoothness from `hasEmbeddedPuncturedDecomposition_of_dyadic_annuli`**:
packages `hasEmbeddedPuncturedDecomposition_of_dyadic_annuli` directly with
`HasEmbeddedPuncturedDecomposition.smooth_everywhere` so every point of
`(surfaceVarifoldMass W).support` (including every `q ∈ Q`) is a smooth `C^∞`
embedded self-shrinker point. -/
public theorem smooth_everywhere_of_dyadic_annuli
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    {F : ℝ × M → E} {σ : ℝ → Measure M} {μ : ℝ → Measure E} {y : E} {T : ℝ}
    {k t : ℕ → ℝ} {S : ℕ → ProperImmersedSurfaceSlice M E} {ν : ℝ → Measure E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E} {P : ℝ → E → SurfacePlane E}
    {d C : ℝ} {B : ℝ → ℝ}
    (hdim : Module.finrank ℝ E = 3)
    (h : HasIntegralGaussianBlowup μ y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F σ y T k t S W (ν (-1)) Λ C B)
    (hInj : ∀ j, Injective (S j).position)
    (hAnn : ∀ q ∈ (ν (-1)).support,
      ∀ (r₀ : ℝ) (W_c : Set E) (m : ℕ),
        0 < r₀ → 0 < m → IsOpen W_c → W_c ⊆ ball q r₀ \ {q} →
        (∀ z ∈ (surfaceVarifoldMass W).support ∩ W_c, θ z = (m : ℝ)) →
        (closure ((surfaceVarifoldMass W).support ∩ W_c) ∩ ball q r₀ ⊆
          ((surfaceVarifoldMass W).support ∩ W_c) ∪ {q}) →
        q ∈ closure ((surfaceVarifoldMass W).support ∩ W_c) →
        HasDyadicSingleGraphAnnuli (((m : ℝ≥0∞))⁻¹ • W.restrict (Prod.fst ⁻¹' W_c)) q r₀) :
    ∀ p ∈ (surfaceVarifoldMass W).support, IsSmoothEmbeddedShrinkerAt W p := by
  let _ : W.Regular := h.2.1
  have hg : HasSurfaceTangentGraph W A θ τ := h.2.2.2.2.1
  obtain ⟨_, _, _, hdec⟩ :=
    (hasEmbeddedPuncturedDecomposition_of_dyadic_annuli hdim h hsel hInj hAnn).exists
  exact hdec.smooth_everywhere hg

end DecompositionAssembly

end LeanGeometry.Ilmanen1995
