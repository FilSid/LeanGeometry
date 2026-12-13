module

public import LeanGeometry.Ilmanen1995.SpacetimeProperness
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Separation.Regular

/-! # Compactly supported weights in material charts

A material weight with compact support inside a chart source extends smoothly
by zero in planar coordinates. Properness over a compact time interval
provides a finite collection of chart sources on the full material tube.
-/

open Filter Function Set
open scoped BigOperators ContDiff Manifold Topology

namespace LeanGeometry.Ilmanen1995

variable {M : Type*} [TopologicalSpace M]

/-- A material weight, transported to a planar chart and extended by zero. -/
@[expose] public noncomputable def materialChartCutoff
    (e : OpenPartialHomeomorph M (ℝ × ℝ)) (θ : M → ℝ) : ℝ × ℝ → ℝ :=
  e.target.indicator (θ ∘ e.symm)

/-- In the chart target, the extended weight is the pullback by the inverse chart. -/
public theorem materialChartCutoff_apply_of_mem_target
    (e : OpenPartialHomeomorph M (ℝ × ℝ)) (θ : M → ℝ) {z : ℝ × ℝ}
    (hz : z ∈ e.target) : materialChartCutoff e θ z = θ (e.symm z) :=
  indicator_of_mem hz (θ ∘ e.symm)

/-- The chart expression recovers the original weight on the chart source. -/
public theorem materialChartCutoff_apply_chart
    (e : OpenPartialHomeomorph M (ℝ × ℝ)) (θ : M → ℝ) {x : M}
    (hx : x ∈ e.source) : materialChartCutoff e θ (e x) = θ x := by
  rw [materialChartCutoff_apply_of_mem_target e θ (e.map_source hx), e.left_inv hx]

/-- The extension is zero off the chart target. -/
public theorem materialChartCutoff_apply_of_notMem_target
    (e : OpenPartialHomeomorph M (ℝ × ℝ)) (θ : M → ℝ) {z : ℝ × ℝ}
    (hz : z ∉ e.target) : materialChartCutoff e θ z = 0 :=
  indicator_of_notMem hz (θ ∘ e.symm)

/-- Extension by zero preserves nonnegativity. -/
public theorem materialChartCutoff_nonneg
    (e : OpenPartialHomeomorph M (ℝ × ℝ)) (θ : M → ℝ) (hθ : ∀ x, 0 ≤ θ x)
    (z : ℝ × ℝ) : 0 ≤ materialChartCutoff e θ z := by
  by_cases hz : z ∈ e.target
  · rw [materialChartCutoff_apply_of_mem_target e θ hz]
    exact hθ _
  · rw [materialChartCutoff_apply_of_notMem_target e θ hz]

/-- The compact material support transports to a compact set inside the target
and contains the support of the zero extension. -/
public theorem materialChartCutoff_support
    (e : OpenPartialHomeomorph M (ℝ × ℝ)) (θ : M → ℝ)
    (hθ : HasCompactSupport θ) (hsub : tsupport θ ⊆ e.source) :
    IsCompact (e '' tsupport θ) ∧
      tsupport (materialChartCutoff e θ) ⊆ e '' tsupport θ ∧
      e '' tsupport θ ⊆ e.target := by
  have hc : IsCompact (e '' tsupport θ) :=
    hθ.image_of_continuousOn (e.continuousOn.mono hsub)
  refine ⟨hc, closure_minimal ?_ hc.isClosed, ?_⟩
  · intro z hz
    change materialChartCutoff e θ z ≠ 0 at hz
    have hzt : z ∈ e.target := by
      by_contra h
      exact hz (materialChartCutoff_apply_of_notMem_target e θ h)
    refine ⟨e.symm z, subset_tsupport θ ?_, e.right_inv hzt⟩
    change θ (e.symm z) ≠ 0
    rwa [materialChartCutoff_apply_of_mem_target e θ hzt] at hz
  · rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (hsub hx)

/-- Extending a compactly supported material weight by zero yields a compactly
supported weight on the whole plane. -/
public theorem hasCompactSupport_materialChartCutoff
    (e : OpenPartialHomeomorph M (ℝ × ℝ)) (θ : M → ℝ)
    (hθ : HasCompactSupport θ) (hsub : tsupport θ ⊆ e.source) :
    HasCompactSupport (materialChartCutoff e θ) := by
  obtain ⟨hc, hs, _⟩ := materialChartCutoff_support e θ hθ hsub
  exact hc.of_isClosed_subset (isClosed_tsupport _) hs

private theorem eventuallyEq_materialChartCutoff_of_mem_target
    (e : OpenPartialHomeomorph M (ℝ × ℝ)) (θ : M → ℝ) {z : ℝ × ℝ}
    (hz : z ∈ e.target) : materialChartCutoff e θ =ᶠ[𝓝 z] θ ∘ e.symm :=
  (e.open_target.eventually_mem hz).mono fun _ hx ↦
    materialChartCutoff_apply_of_mem_target e θ hx

/-- Local smoothness on the chart target extends to the whole plane when the
material support is compact and inside the chart source. -/
public theorem contDiff_materialChartCutoff
    (e : OpenPartialHomeomorph M (ℝ × ℝ)) (θ : M → ℝ)
    (hθ : HasCompactSupport θ) (hsub : tsupport θ ⊆ e.source)
    {k : WithTop ℕ∞} (hsmooth : ContDiffOn ℝ k (θ ∘ e.symm) e.target) :
    ContDiff ℝ k (materialChartCutoff e θ) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ e.target
  · exact ((hsmooth z hz).contDiffAt (e.open_target.mem_nhds hz)).congr_of_eventuallyEq
      (eventuallyEq_materialChartCutoff_of_mem_target e θ hz)
  · have hs : z ∉ tsupport (materialChartCutoff e θ) := by
      obtain ⟨_, h₁, h₂⟩ := materialChartCutoff_support e θ hθ hsub
      exact fun h ↦ hz (h₂ (h₁ h))
    exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hs)

/-- The Fréchet derivative in the chart target is the derivative of the
unextended coordinate weight. -/
public theorem fderiv_materialChartCutoff_of_mem_target
    (e : OpenPartialHomeomorph M (ℝ × ℝ)) (θ : M → ℝ) {z : ℝ × ℝ}
    (hz : z ∈ e.target) :
    fderiv ℝ (materialChartCutoff e θ) z = fderiv ℝ (θ ∘ e.symm) z :=
  (eventuallyEq_materialChartCutoff_of_mem_target e θ hz).fderiv_eq

/-- The derivative vanishes off the chart target. -/
public theorem fderiv_materialChartCutoff_of_notMem_target
    (e : OpenPartialHomeomorph M (ℝ × ℝ)) (θ : M → ℝ)
    (hθ : HasCompactSupport θ) (hsub : tsupport θ ⊆ e.source) {z : ℝ × ℝ}
    (hz : z ∉ e.target) : fderiv ℝ (materialChartCutoff e θ) z = 0 := by
  obtain ⟨_, h₁, h₂⟩ := materialChartCutoff_support e θ hθ hsub
  exact fderiv_of_notMem_tsupport ℝ (fun h ↦ hz (h₂ (h₁ h)))

/-- A compact ambient cylinder in a spacetime-proper family is covered by
finitely many charts, with the same finite collection for all its times. -/
public theorem exists_finite_material_chart_cover_of_spacetime_proper
    {T E ι : Type*} [TopologicalSpace T] [TopologicalSpace E]
    {F : T → M → E} (hF : IsProperMap (fun p : T × M ↦ (p.1, F p.1 p.2)))
    {I : Set T} {K : Set E} (hI : IsCompact I) (hK : IsCompact K)
    (e : ι → OpenPartialHomeomorph M (ℝ × ℝ))
    (hcover : (⋃ i, (e i).source) = univ) :
    ∃ s : Finset ι, ∀ t ∈ I, ∀ x, F t x ∈ K → ∃ i ∈ s, x ∈ (e i).source := by
  obtain ⟨L, hL, htube⟩ := exists_compact_material_set_of_spacetime_proper hF hI hK
  obtain ⟨s, hs⟩ := hL.elim_finite_subcover (fun i ↦ (e i).source)
    (fun i ↦ (e i).open_source) (hcover ▸ subset_univ L)
  refine ⟨s, fun t ht x hx ↦ ?_⟩
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hs (htube t ht x hx))
  exact ⟨i, hi, hxi⟩

section Smooth

local notation "Plane" => ℝ × ℝ
local notation "planeModel" => 𝓘(ℝ, Plane)

variable [T2Space M] [SecondCountableTopology M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]

/-- On a neighborhood of a compact material set, finitely many smooth,
nonnegative weights with compact supports inside selected chart sources sum
to one. Their coordinate zero extensions are globally smooth. -/
public theorem exists_material_cutoff_partition_of_isCompact
    {ι : Type*} (e : ι → OpenPartialHomeomorph M Plane)
    (hcover : (⋃ i, (e i).source) = univ)
    (hchart : ∀ i, ContMDiffOn planeModel planeModel ∞ (e i).symm (e i).target)
    {L : Set M} (hL : IsCompact L) :
    ∃ (n : ℕ) (k : Fin n → ι) (θ : Fin n → M → ℝ) (U : Set M),
      IsOpen U ∧ L ⊆ U ∧ (∀ x ∈ U, ∑ j, θ j x = 1) ∧
      ∀ j, (∀ x, 0 ≤ θ j x) ∧ HasCompactSupport (θ j) ∧
        tsupport (θ j) ⊆ (e (k j)).source ∧
        ContMDiff planeModel 𝓘(ℝ) ∞ (θ j) ∧
        ContDiff ℝ ∞ (materialChartCutoff (e (k j)) (θ j)) := by
  classical
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Plane M
  have hsmall (x : L) : ∃ i : ι, ∃ V : Set M, IsOpen V ∧ (x : M) ∈ V ∧
      closure V ⊆ (e i).source ∧ IsCompact (closure V) := by
    have hx : (x : M) ∈ ⋃ i, (e i).source := by rw [hcover]; exact mem_univ _
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨V, ho, hxV, hVe, hc⟩ := exists_open_between_and_isCompact_closure
      (K := {(x : M)}) isCompact_singleton (e i).open_source (singleton_subset_iff.mpr hi)
    exact ⟨i, V, ho, hxV (mem_singleton _), hVe, hc⟩
  choose index V hV hxV hVe hVc using hsmall
  obtain ⟨s, hs⟩ := hL.elim_finite_subcover V hV
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩)
  let n := Fintype.card s
  let q : Fin n ≃ s := (Fintype.equivFin s).symm
  let W (j : Fin n) := V (q j).val
  have hLcover : L ⊆ ⋃ j, W j := by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_iUnion.mpr ⟨q.symm ⟨p, hp⟩, by simpa only [W, q.apply_symm_apply] using hxp⟩
  obtain ⟨L', _, hL'closed, hLinterior, hL'cover⟩ := exists_compact_closed_between
    hL (isOpen_iUnion fun j ↦ hV (q j).val) hLcover
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate planeModel
    hL'closed W (fun j ↦ hV (q j).val) hL'cover
  refine ⟨n, fun j ↦ index (q j).val, fun j ↦ f j, interior L', isOpen_interior,
    hLinterior, ?_, ?_⟩
  · intro x hx
    simpa only [finsum_eq_sum_of_fintype] using f.sum_eq_one (interior_subset hx)
  · intro j
    have hsW : tsupport (f j) ⊆ W j := hf j
    have hc : HasCompactSupport (f j) :=
      (hVc (q j).val).of_isClosed_subset (isClosed_tsupport _) (hsW.trans subset_closure)
    have he : tsupport (f j) ⊆ (e (index (q j).val)).source :=
      hsW.trans (subset_closure.trans (hVe (q j).val))
    refine ⟨f.nonneg j, hc, he, (f j).contMDiff, ?_⟩
    have hp := (f j).contMDiff.comp_contMDiffOn (hchart (index (q j).val))
    exact contDiff_materialChartCutoff _ _ hc he hp.contDiffOn

/-- Compact ambient cylinders in spacetime-proper smooth material families
admit a single finite chart partition, valid on a neighborhood of their
material trace for the whole time interval. -/
public theorem exists_material_cutoff_partition_of_spacetime_proper
    {T E ι : Type*} [TopologicalSpace T] [TopologicalSpace E]
    {F : T → M → E} (hF : IsProperMap (fun p : T × M ↦ (p.1, F p.1 p.2)))
    {I : Set T} {K : Set E} (hI : IsCompact I) (hK : IsCompact K)
    (e : ι → OpenPartialHomeomorph M Plane) (hcover : (⋃ i, (e i).source) = univ)
    (hchart : ∀ i, ContMDiffOn planeModel planeModel ∞ (e i).symm (e i).target) :
    ∃ (n : ℕ) (k : Fin n → ι) (θ : Fin n → M → ℝ) (U : Set M),
      IsOpen U ∧ (∀ t ∈ I, ∀ x, F t x ∈ K → x ∈ U) ∧ (∀ x ∈ U, ∑ j, θ j x = 1) ∧
      ∀ j, (∀ x, 0 ≤ θ j x) ∧ HasCompactSupport (θ j) ∧
        tsupport (θ j) ⊆ (e (k j)).source ∧
        ContMDiff planeModel 𝓘(ℝ) ∞ (θ j) ∧
        ContDiff ℝ ∞ (materialChartCutoff (e (k j)) (θ j)) := by
  obtain ⟨L, hL, hTube⟩ := exists_compact_material_set_of_spacetime_proper hF hI hK
  obtain ⟨n, k, θ, U, hU, hLU, hsum, hθ⟩ := exists_material_cutoff_partition_of_isCompact
    e hcover hchart hL
  exact ⟨n, k, θ, U, hU, fun t ht x hx ↦ hLU (hTube t ht x hx), hsum, hθ⟩

end Smooth

end LeanGeometry.Ilmanen1995
