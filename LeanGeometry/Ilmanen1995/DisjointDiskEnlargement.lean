module

public import LeanGeometry.Ilmanen1995.ThinDiskCollar
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Order.Filter.Bases.Finite
import Mathlib.Tactic.Linarith

/-! # Disjoint enlargements of the merged seam disks

Ilmanen (1995), §4, pp. 24–25. Separate the compact disk images before
enlarging their radii in their own charts. The resulting thin annuli are
disjoint in the original surface, and the sum of the new radii is at most
twice the original budget.
-/

namespace LeanGeometry.Ilmanen1995

open Function Metric Set TopologicalSpace Topology
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓘(ℝ, E2)

variable {ι N : Type*} [TopologicalSpace N] [T2Space N] {P : Set N} {R : ℝ}

section Enlargement

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [T2Space N] in
private theorem enlarge_disk_in_open (O : OpenPartialHomeomorph N F)
    {c : F} {r : ℝ} (hr : 0 < r) (hR : r < R) (ht : closedBall c r ⊆ O.target)
    (hP : IsOpen P) (hs : O.symm '' closedBall c r ⊆ P) :
    ∃ b ∈ Ioo r (min R (2 * r)), closedBall c b ⊆ O.target ∧ O.symm '' closedBall c b ⊆ P := by
  have hsub : closedBall c r ⊆ O.symm.source ∩ O.symm ⁻¹' P :=
    fun _ hx ↦ ⟨ht hx, hs (mem_image_of_mem _ hx)⟩
  obtain ⟨ε, hε, hεsub⟩ := (isCompact_closedBall c r).exists_thickening_subset_open
    (O.symm.isOpen_inter_preimage hP) hsub
  rw [thickening_closedBall hε hr.le] at hεsub
  obtain ⟨b, hb, hb'⟩ := exists_between (lt_min (lt_min hR (by linarith : r < 2 * r))
    (lt_add_of_pos_left r hε))
  have h := (closedBall_subset_ball (hb'.trans_le (min_le_right _ _))).trans hεsub
  exact ⟨b, ⟨hb, hb'.trans_le (min_le_left _ _)⟩, h.trans inter_subset_left,
    image_subset_iff.mpr (h.trans inter_subset_right)⟩

/-- Enlarge pairwise disjoint closed chart disks inside a prescribed open
region. Even the enlarged closed disks remain pairwise disjoint. -/
public theorem exists_disjoint_disk_enlargement [Finite ι]
    (O : ι → OpenPartialHomeomorph N F) (c : ι → F) (r : ι → ℝ)
    (hr : ∀ i, 0 < r i) (hR : ∀ i, r i < R)
    (ht : ∀ i, closedBall (c i) (r i) ⊆ (O i).target) (hP : IsOpen P)
    (hs : ∀ i, (O i).symm '' closedBall (c i) (r i) ⊆ P)
    (hd : Pairwise (Disjoint on fun i ↦ (O i).symm '' closedBall (c i) (r i))) :
    ∃ b : ι → ℝ, (∀ i, b i ∈ Ioo (r i) (min R (2 * r i)) ∧
      closedBall (c i) (b i) ⊆ (O i).target ∧ (O i).symm '' closedBall (c i) (b i) ⊆ P) ∧
      Pairwise (Disjoint on fun i ↦ (O i).symm '' closedBall (c i) (b i)) := by
  let D (i : ι) := (O i).symm '' closedBall (c i) (r i)
  have hc (i : ι) : IsCompact (D i) :=
    (isCompact_closedBall _ _).image_of_continuousOn ((O i).continuousOn_symm.mono (ht i))
  have hpair : Pairwise (Disjoint on fun i ↦ 𝓝ˢ (D i)) :=
    fun i j hij ↦ (SeparatedNhds.of_isCompact_isCompact (hc i) (hc j) (hd hij)).disjoint_nhdsSet
  obtain ⟨U, hu, hU⟩ := hpair.exists_mem_filter_basis_of_disjoint fun i ↦ hasBasis_nhdsSet (D i)
  choose b hb ht' hs' using fun i ↦ enlarge_disk_in_open (O i) (hr i) (hR i) (ht i)
    (hP.inter (hu i).1) (subset_inter (hs i) (hu i).2)
  exact ⟨b, fun i ↦ ⟨hb i, ht' i, (hs' i).trans inter_subset_left⟩, fun i j hij ↦
    (hU hij).mono ((hs' i).trans inter_subset_right) ((hs' j).trans inter_subset_right)⟩

end Enlargement

namespace CollaredRegion

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} [ChartedSpace H N]

/-- Give the enlarged disks simultaneous model coordinates. Each annulus
avoids its original core, and the full family is disjoint. -/
public theorem exists_disjoint_thinDiskCollars [Fintype ι]
    (O : ι → OpenPartialHomeomorph N E2)
    (hO : ∀ i, ContMDiffOn J I2 ∞ (O i) (O i).source)
    (hO' : ∀ i, ContMDiffOn I2 J ∞ (O i).symm (O i).target)
    (c : ι → E2) (r : ι → ℝ) (hr : ∀ i, 0 < r i) (hR : ∀ i, r i < R)
    (ht : ∀ i, closedBall (c i) (r i) ⊆ (O i).target) (hP : IsOpen P)
    (hs : ∀ i, (O i).symm '' closedBall (c i) (r i) ⊆ P)
    (hd : Pairwise (Disjoint on fun i ↦ (O i).symm '' closedBall (c i) (r i))) :
    ∃ (b : ι → ℝ) (T : ι → Opens N) (k : ∀ i, Diffeomorph J IP (T i) modelDisk ∞)
        (e : ι → OpenPartialHomeomorph N ℂ),
      (∀ i, b i ∈ Ioo (r i) (min R (2 * r i))) ∧ (∑ i, b i) ≤ 2 * ∑ i, r i ∧
      Pairwise (Disjoint on fun i ↦ (T i : Set N)) ∧
      (∀ i, (O i).symm '' closedBall (c i) (r i) ⊆ T i) ∧
      (∀ i, (T i : Set N) ⊆ P) ∧
      (∀ i, closedBall (c i) (b i) ⊆ (O i).target) ∧
      (∀ i, (T i : Set N) = (O i).symm '' ball (c i) (b i)) ∧
      (∀ i, (e i).source = T i) ∧ (∀ i, (e i).target = ball 0 (9 / 4)) ∧
      (∀ i (x : T i), e i x.val = Complex.equivRealProdCLM.symm (k i x).val) ∧
      (∀ i (w : modelDisk),
        (e i).symm (Complex.equivRealProdCLM.symm w.val) = ((k i).symm w).val) ∧
      (∀ i, MapsTo (e i) ((O i).symm '' closedBall (c i) (r i)) (closedBall 0 1)) ∧
      (∀ i, IsLocalDiffeomorphOn IC J ∞ (e i).symm collarAnnulus) ∧
      (∀ i, InjOn (e i).symm collarAnnulus) ∧
      ∀ i, MapsTo (e i).symm collarAnnulus
        ((T i : Set N) \ (O i).symm '' closedBall (c i) (r i)) := by
  obtain ⟨b, hb, hpair⟩ := exists_disjoint_disk_enlargement O c r hr hR ht hP hs hd
  choose T k e hT he htgt hx hw hm hl hi ha using fun i ↦
    exists_thinDiskCollar_of_chart (O i) (hO i) (hO' i) (c i) (hr i) (hb i).1.1 (hb i).2.1
  have hclosed (i : ι) : (T i : Set N) ⊆ (O i).symm '' closedBall (c i) (b i) :=
    (hT i).subset.trans (image_mono ball_subset_closedBall)
  refine ⟨b, T, k, e, fun i ↦ (hb i).1, ?_,
    fun i j hij ↦ (hpair hij).mono (hclosed i) (hclosed j), ?_,
    fun i ↦ (hclosed i).trans (hb i).2.2, fun i ↦ (hb i).2.1, hT, he, htgt, hx, hw,
    hm, hl, hi, ha⟩
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ (hb i).1.2.le.trans (min_le_right _ _)
  exact fun i ↦ (image_mono (closedBall_subset_ball (hb i).1.1)).trans (hT i).symm.subset

end CollaredRegion

end LeanGeometry.Ilmanen1995
