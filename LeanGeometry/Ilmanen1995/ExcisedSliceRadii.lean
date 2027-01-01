module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.InnerProductSpace.Calculus
import LeanGeometry.Ilmanen1995.ScalarSard

/-! # Simultaneous regular radii away from seam balls

For the cuts on p. 24 of Ilmanen (1995), remove the radial projections of
the closed balls covering seams and the critical radii of both surfaces.
Only the projected intervals cost length in the prescribed range.
-/

namespace LeanGeometry.Ilmanen1995

open Set MeasureTheory
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M : Type*} [TopologicalSpace M] [LindelofSpace M]
    [ChartedSpace Plane M] [IsManifold IP 2 M]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem volume_critical_sq_levels {f : M → ℝ} (hf : ContMDiff IP 𝓘(ℝ, ℝ) 2 f) :
    volume {r : ℝ | 0 < r ∧ ∃ x, f x = r ^ 2 ∧ mvfderiv IP f x = 0} = 0 := by
  let e := fun x : M ↦ chartAt Plane x
  obtain ⟨C, hC, hCover⟩ := isLindelof_univ.elim_countable_subcover
    (fun x ↦ (e x).source) (fun x ↦ (e x).open_source)
    (fun x _ ↦ mem_iUnion.mpr ⟨x, mem_chart_source Plane x⟩)
  let g (x : M) := f ∘ (e x).symm
  let B (x : M) := g x '' {z ∈ (e x).target | fderiv ℝ (g x) z = 0}
  have hi (x : M) : ContMDiffOn IP IP 2 (e x).symm (e x).target :=
    contMDiffOn_chart_symm
  have hNull : volume (⋃ x ∈ C, B x) = 0 :=
    (measure_biUnion_null_iff hC).mpr fun x _ ↦
      volume_image_critical_points_eq_zero_of_contDiffOn (e x).open_target
        (hf.comp_contMDiffOn (hi x)).contDiffOn
  apply measure_mono_null _ (volume_positive_sq_preimage_eq_zero hNull)
  rintro r ⟨hr, p, hp, hzero⟩
  obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.mp (hCover (mem_univ p))
  let z := e x p
  have hz : z ∈ (e x).target := (e x).map_source hpx
  have he : (e x).symm z = p := (e x).left_inv hpx
  refine ⟨hr, mem_iUnion₂.mpr ⟨x, hx, z, ⟨hz, ?_⟩, (congrArg f he).trans hp⟩⟩
  have hD : mvfderiv IP (f ∘ (e x).symm) z = 0 := by
    have hInv := ((hi x).contMDiffAt ((e x).open_target.mem_nhds hz)).mdifferentiableAt
      (by norm_num)
    have hz0 : mvfderiv IP f ((e x).symm z) = 0 := he.symm ▸ hzero
    rw [mvfderiv_comp z ((hf _).mdifferentiableAt (by norm_num)) hInv, hz0,
      ContinuousLinearMap.zero_comp]
  rw [mvfderiv_eq_fderiv] at hD
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨u, rfl⟩ := (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).surjective v
  exact DFunLike.congr_fun hD u

private theorem volume_critical_radii {F : M → E} (hF : ContMDiff IP 𝓘(ℝ, E) 2 F) (y : E) :
    volume {r : ℝ | 0 < r ∧ ∃ x, dist (F x) y ^ 2 = r ^ 2 ∧
      mvfderiv IP (fun z ↦ dist (F z) y ^ 2) x = 0} = 0 := by
  apply volume_critical_sq_levels (f := fun z ↦ dist (F z) y ^ 2)
  simp only [dist_eq_norm]
  have h : ContDiff ℝ 2 (fun u : E ↦ ‖u - y‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  exact h.contMDiff.comp hF

/-- One radius in the prescribed range cuts both surfaces regularly and
misses each closed seam ball. The budget is on diameters in radius space,
so the same result applies to outer spheres and puncture spheres. -/
public theorem exists_regular_radius_avoiding_closedBalls
    {N : Type*} [TopologicalSpace N] [LindelofSpace N]
    [ChartedSpace Plane N] [IsManifold IP 2 N]
    {F : M → E} {G : N → E} (hF : ContMDiff IP 𝓘(ℝ, E) 2 F) (hG : ContMDiff IP 𝓘(ℝ, E) 2 G)
    (y : E) {ι : Type*} (t : Finset ι) (c : ι → E) (s : ι → ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hs : ∀ j ∈ t, 0 ≤ s j)
    (hsum : ∑ j ∈ t, 2 * s j < b - a) :
    ∃ r ∈ Ioo a b,
      (∀ j ∈ t, Disjoint (Metric.sphere y r) (Metric.closedBall (c j) (s j))) ∧
      (∀ x, dist (F x) y ^ 2 = r ^ 2 → mvfderiv IP (fun z ↦ dist (F z) y ^ 2) x ≠ 0) ∧
      (∀ x, dist (G x) y ^ 2 = r ^ 2 → mvfderiv IP (fun z ↦ dist (G z) y ^ 2) x ≠ 0) := by
  let U := ⋃ j ∈ t, Icc (dist (c j) y - s j) (dist (c j) y + s j)
  have hnn : ∀ j ∈ t, 0 ≤ 2 * s j := fun j hj ↦ mul_nonneg (by norm_num) (hs j hj)
  have hU : volume U < volume (Ioo a b) := by
    rw [Real.volume_Ioo]
    calc
      volume U ≤ ∑ j ∈ t, volume (Icc (dist (c j) y - s j) (dist (c j) y + s j)) :=
        measure_biUnion_finset_le t _
      _ = ENNReal.ofReal (∑ j ∈ t, 2 * s j) := by
        rw [ENNReal.ofReal_sum_of_nonneg hnn]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Real.volume_Icc, show dist (c j) y + s j - (dist (c j) y - s j) = 2 * s j by ring]
      _ < _ := (ENNReal.ofReal_lt_ofReal_iff ((Finset.sum_nonneg hnn).trans_lt hsum)).mpr hsum
  have hNull := measure_union_null (volume_critical_radii hF y) (volume_critical_radii hG y)
  have hPick {B : Set ℝ} (hB : volume B = 0) : ∃ r ∈ Ioo a b, r ∉ U ∪ B := by
    by_contra! h
    apply hU.not_ge
    exact (measure_mono (show Ioo a b ⊆ U ∪ B from fun _ hr ↦ h _ hr)).trans
      ((measure_union_le U B).trans (by rw [hB, add_zero]))
  obtain ⟨r, hr, hAvoid⟩ := hPick hNull
  have hpos := ha.trans_lt hr.1
  refine ⟨r, hr, ?_, fun x hx hz ↦ hAvoid (.inr (.inl ⟨hpos, x, hx, hz⟩)),
    fun x hx hz ↦ hAvoid (.inr (.inr ⟨hpos, x, hx, hz⟩))⟩
  intro j hj
  refine Set.disjoint_left.mpr fun p hp hball ↦ hAvoid (.inl (mem_biUnion hj ?_))
  rw [← Metric.mem_sphere.mp hp]
  have hdist := Metric.mem_closedBall.mp hball
  constructor
  · linarith [dist_triangle (c j) p y, dist_comm p (c j)]
  · linarith [dist_triangle p (c j) y]

end LeanGeometry.Ilmanen1995
