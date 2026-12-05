module

public import LeanGeometry.Ilmanen1995.MaterialMeasureKernel
public import Mathlib.Topology.Compactness.LocallyCompact

/-! # Compact mass bounds for the material area kernel

The joint spatial Gram density is bounded on the product of a compact time
window with a compact coordinate set. A finite cover transfers these bounds
to compact sets in the material manifold.
-/

namespace LeanGeometry.Ilmanen1995

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace Matrix
open LeanGeometry.Huisken1990 (surfaceDensity)

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)
local notation "spaceFrame" => (fun i : Fin 2 ↦ ((0 : ℝ), frame i))

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem continuousOn_spacetime_gram_density {U : Set (ℝ × Plane)} (hU : IsOpen U)
    {F : ℝ × Plane → E} (hF : ContDiffOn ℝ 1 F U) :
    ContinuousOn (surfaceDensity F spaceFrame) U := by
  unfold surfaceDensity
  apply Real.continuous_sqrt.comp_continuousOn
  apply continuous_id.matrix_det.comp_continuousOn
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_matrix
  intro i j
  have hD (v : ℝ × Plane) : ContinuousOn (fun z ↦ fderiv ℝ F z v) U :=
    (hF.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  exact continuousOn_iff_continuous_domRestrict.mp ((hD (spaceFrame i)).inner (hD (spaceFrame j)))

/-- A compact material set contained in one chart has chart area uniformly
bounded over a compact time window. -/
public theorem exists_uniform_chart_mass_le_of_isCompact
    {I J : Set ℝ} (hI : IsOpen I) (hJ : IsCompact J) (hJI : J ⊆ I)
    (a : OpenPartialHomeomorph M Plane) {p : Plane → M} (hp : Measurable p)
    (hInv : EqOn p a.symm a.target) (F : ℝ × M → E)
    (hF : ContDiffOn ℝ 1 (fun z : ℝ × Plane ↦ F (z.1, p z.2)) (I ×ˢ a.target))
    {K : Set M} (hK : IsCompact K) (hKa : K ⊆ a.source) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ s ∈ J,
      ((volume.withDensity (coareaAreaDensity (fun z ↦ F (s, p z)) a.target)).map p) K ≤ C := by
  let Y : ℝ × Plane → E := fun z ↦ F (z.1, p z.2)
  let L : Set Plane := a '' K
  have hL : IsCompact L := hK.image_of_continuousOn (a.continuousOn.mono hKa)
  have hLa : L ⊆ a.target := by
    rintro z ⟨x, hx, rfl⟩
    exact a.map_source (hKa hx)
  have hJL : J ×ˢ L ⊆ I ×ˢ a.target := fun _ hz ↦ ⟨hJI hz.1, hLa hz.2⟩
  have hU : IsOpen (I ×ˢ a.target) := hI.prod a.open_target
  obtain ⟨B, hB⟩ := (hJ.prod hL).bddAbove_image
    ((continuousOn_spacetime_gram_density hU hF).mono hJL)
  refine ⟨ENNReal.ofReal B * volume L,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hL.measure_lt_top, ?_⟩
  intro s hs
  have hEq : p ⁻¹' K ∩ a.target = L := by
    ext z
    constructor
    · intro hz
      have hsz : a.symm z ∈ K := hInv hz.2 ▸ hz.1
      exact ⟨a.symm z, hsz, a.right_inv hz.2⟩
    · rintro ⟨x, hx, rfl⟩
      have htx := a.map_source (hKa hx)
      refine ⟨?_, htx⟩
      change p (a x) ∈ K
      rw [hInv htx, a.left_inv (hKa hx)]
      exact hx
  rw [Measure.map_apply hp hK.measurableSet, coareaAreaDensity,
    withDensity_indicator a.open_target.measurableSet, withDensity_apply _ (hp hK.measurableSet),
    Measure.restrict_restrict (hp hK.measurableSet), hEq, ← setLIntegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hL.measurableSet] with z hz
  have hdiff : DifferentiableAt ℝ Y (s, z) :=
    (hF.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds ⟨hJI hs, hLa hz⟩)
  rw [surfaceDensity_spatial_slice hdiff]
  exact ENNReal.ofReal_le_ofReal (hB ⟨(s, z), ⟨hs, hz⟩, rfl⟩)

/-- A time-dependent material measure whose restriction to each chart is the
chart Gram measure has compact mass uniformly bounded on compact time windows. -/
public theorem exists_uniform_material_mass_le_of_chart_restrict [LocallyCompactSpace M]
    {I J : Set ℝ} (hI : IsOpen I) (hJ : IsCompact J) (hJI : J ⊆ I)
    (a : ℕ → OpenPartialHomeomorph M Plane) (hcover : ⋃ i, (a i).source = univ)
    (p : ℕ → Plane → M) (hp : ∀ i, Measurable (p i))
    (hInv : ∀ i, EqOn (p i) (a i).symm (a i).target) (F : ℝ × M → E)
    (hF : ∀ i, ContDiffOn ℝ 1 (fun z : ℝ × Plane ↦ F (z.1, p i z.2)) (I ×ˢ (a i).target))
    {μ : ℝ → Measure M}
    (hμ : ∀ s ∈ I, ∀ i, (μ s).restrict (a i).source =
      (volume.withDensity (coareaAreaDensity (fun z ↦ F (s, p i z)) (a i).target)).map (p i))
    {K : Set M} (hK : IsCompact K) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ s ∈ J, μ s K ≤ C := by
  classical
  have hex (x : K) : ∃ (i : ℕ) (L : Set M), IsCompact L ∧
      (x : M) ∈ interior L ∧ L ⊆ (a i).source := by
    have hm : (x : M) ∈ ⋃ i, (a i).source := hcover.symm ▸ mem_univ _
    obtain ⟨i, hi⟩ := mem_iUnion.mp hm
    obtain ⟨L, hL, hx, hLa⟩ := exists_compact_subset (a i).open_source hi
    exact ⟨i, L, hL, hx, hLa⟩
  choose j L hL hx hLa using hex
  have hcov : K ⊆ ⋃ x : K, interior (L x) :=
    fun x hxK ↦ mem_iUnion_of_mem ⟨x, hxK⟩ (hx ⟨x, hxK⟩)
  obtain ⟨d, hd⟩ := hK.elim_finite_subcover (fun x ↦ interior (L x))
    (fun _ ↦ isOpen_interior) hcov
  have hBound (x : K) : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ s ∈ J, μ s (L x) ≤ C := by
    obtain ⟨C, hC, hle⟩ := exists_uniform_chart_mass_le_of_isCompact hI hJ hJI
      (a (j x)) (hp (j x)) (hInv (j x)) F (hF (j x)) (hL x) (hLa x)
    refine ⟨C, hC, fun s hs ↦ ?_⟩
    have ha := congrArg (fun ν : Measure M ↦ ν (L x)) (hμ s (hJI hs) (j x))
    rw [Measure.restrict_apply (hL x).measurableSet, inter_eq_left.mpr (hLa x)] at ha
    exact ha.trans_le (hle s hs)
  choose C hC hle using hBound
  refine ⟨∑ x ∈ d, C x, ENNReal.sum_lt_top.mpr (fun x _ ↦ hC x), ?_⟩
  intro s hs
  have hsubset : K ⊆ ⋃ x ∈ d, L x := by
    intro x hxK
    obtain ⟨i, hi, hix⟩ := mem_iUnion₂.mp (hd hxK)
    exact mem_iUnion₂.mpr ⟨i, hi, interior_subset hix⟩
  calc
    μ s K ≤ μ s (⋃ x ∈ d, L x) := measure_mono hsubset
    _ ≤ ∑ x ∈ d, μ s (L x) := measure_biUnion_finset_le d L
    _ ≤ ∑ x ∈ d, C x := Finset.sum_le_sum fun x _ ↦ hle x s hs

/-- The compatible countable material Gram kernel is finite on compact sets,
uniformly over each compact subset of its open time interval. -/
public theorem exists_material_gramArea_kernel_restrict_compactMass [LocallyCompactSpace M]
    {I : Set ℝ} (hI : IsOpen I) (a : ℕ → OpenPartialHomeomorph M Plane)
    (hcover : ⋃ i, (a i).source = univ)
    (ha : ∀ i j, ContDiffOn ℝ 1 ((a i).symm.trans (a j)) ((a i).symm.trans (a j)).source)
    (p : ℕ → Plane → M) (hp : ∀ i, Measurable (p i))
    (hInv : ∀ i, EqOn (p i) (a i).symm (a i).target) (F : ℝ × M → E)
    (hF : ∀ i, ContDiffOn ℝ 1 (fun z : ℝ × Plane ↦ F (z.1, p i z.2)) (I ×ˢ (a i).target)) :
    ∃ μ : Kernel ℝ M, IsSFiniteKernel μ ∧
      (∀ s ∈ I, ∀ i, (μ s).restrict (a i).source =
        (volume.withDensity (coareaAreaDensity (fun z ↦ F (s, p i z)) (a i).target)).map (p i)) ∧
      ∀ (J : Set ℝ) (K : Set M), IsCompact J → J ⊆ I → IsCompact K →
        ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ s ∈ J, μ s K ≤ C := by
  obtain ⟨μ, hμFin, hμ⟩ := exists_material_gramArea_kernel_restrict hI a ha p hp hInv F hF
  exact ⟨μ, hμFin, hμ, fun _ _ hJ hJI hK ↦
    exists_uniform_material_mass_le_of_chart_restrict hI hJ hJI a hcover p hp hInv F hF hμ hK⟩

omit [T2Space M] [BorelSpace M] in
/-- The slice measure is finite on compact sets by taking a singleton time window. -/
public theorem isFiniteMeasureOnCompacts_of_uniform_material_mass {I : Set ℝ}
    {μ : ℝ → Measure M}
    (hμ : ∀ (J : Set ℝ) (K : Set M), IsCompact J → J ⊆ I → IsCompact K →
      ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ s ∈ J, μ s K ≤ C)
    {s : ℝ} (hs : s ∈ I) : IsFiniteMeasureOnCompacts (μ s) where
  lt_top_of_isCompact := by
    intro K hK
    obtain ⟨C, hC, hle⟩ := hμ {s} K isCompact_singleton (singleton_subset_iff.mpr hs) hK
    exact (hle s (mem_singleton s)).trans_lt hC

end LeanGeometry.Ilmanen1995
