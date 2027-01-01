module

public import LeanGeometry.Ilmanen1995.DisjointDiskEnlargement
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Enlarging just the chart disks that meet the chosen region

Ilmanen (1995), §4, pp. 24–25. A small radius budget puts each disk
meeting the region inside the controlled ambient window. Remove all
inactive closed disks before choosing the simultaneous enlargements.
This keeps the entire annulus, including the part added outside the
region, in the domain of the normal lift.
-/

namespace LeanGeometry.Ilmanen1995.CollaredRegion

open Function Metric Set TopologicalSpace
open scoped Classical ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓘(ℝ, E2)

variable {Y E : Type*} [TopologicalSpace Y] [PseudoMetricSpace E]
    {G : Y → E} {R H η μ : ℝ} {K K₀ : Set E} {V W : Set Y}

private theorem chart_disk_diameter (O : OpenPartialHomeomorph Y E2)
    {c : E2} {r b : ℝ} (hH : 0 ≤ H) (hb : b ≤ 2 * r) (hR : b ≤ R)
    (hl : ∀ z ∈ closedBall c R, ∀ w ∈ closedBall c R,
      dist (G (O.symm z)) (G (O.symm w)) ≤ H * dist z w) :
    ∀ y ∈ O.symm '' closedBall c b, ∀ z ∈ O.symm '' closedBall c b,
      dist (G y) (G z) ≤ 4 * H * r := by
  rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
  apply (hl y (closedBall_subset_closedBall hR hy) z (closedBall_subset_closedBall hR hz)).trans
  have hdist : dist y z ≤ 4 * r := by
    linarith [dist_triangle y c z, mem_closedBall.mp hy, mem_closedBall.mp hz, dist_comm z c]
  linarith [mul_le_mul_of_nonneg_left hdist hH]

variable [T2Space Y] [ChartedSpace Plane Y]

/-- Retain exactly the disks meeting `V`. On their enlargements the lift
is available off the original closed disks. On the enlarged region
`V ∪ ⋃ i, T i` it is available off the model cores of radius two, and
on every full prescribed collar. The label subtype can be empty. -/
public theorem exists_active_chart_disks {m : ℕ} (hG : Continuous G)
    (e : Fin m → OpenPartialHomeomorph Y E2) (c : Fin m → E2) (r : Fin m → ℝ)
    (he : ∀ i, ContMDiffOn IP I2 ∞ (e i) (e i).source)
    (he' : ∀ i, ContMDiffOn I2 IP ∞ (e i).symm (e i).target)
    (hr : ∀ i, 0 < r i ∧ r i < R) (hsum : (∑ i, r i) < η)
    (hpair : Pairwise (Disjoint on fun i ↦ (e i).symm '' closedBall (c i) (r i)))
    (hmiss : G ⁻¹' K \ (⋃ i, (e i).symm '' closedBall (c i) (r i)) ⊆ W)
    (ht : ∀ i, closedBall (c i) R ⊆ (e i).target)
    (hl : ∀ i, ∀ z ∈ closedBall (c i) R, ∀ w ∈ closedBall (c i) R,
      dist (G ((e i).symm z)) (G ((e i).symm w)) ≤ H * dist z w)
    (hH : 1 ≤ H) (hV : V ⊆ G ⁻¹' K₀) (hpad : thickening μ K₀ ⊆ interior K)
    (hμη : 4 * H * η < μ) :
    let D := fun i ↦ (e i).symm '' closedBall (c i) (r i)
    let I := {i : Fin m // (D i ∩ V).Nonempty}
    ∃ (b : I → ℝ) (T : I → Opens Y) (k : ∀ i, Diffeomorph IP IP (T i) modelDisk ∞)
        (a : I → OpenPartialHomeomorph Y ℂ),
      (∀ i, b i ∈ Ioo (r i.val) (min R (2 * r i.val))) ∧
      (∑ i : I, r i.val) < η ∧ (∑ i, b i) < 2 * η ∧
      Pairwise (Disjoint on fun i ↦ (T i : Set Y)) ∧
      (∀ i, D i.val ⊆ T i) ∧ (∀ i, ((T i : Set Y) ∩ V).Nonempty) ∧
      (∀ i, (T i : Set Y) ⊆ G ⁻¹' interior K) ∧
      (∀ i, (T i : Set Y) = (e i.val).symm '' ball (c i.val) (b i)) ∧
      (∀ i, (a i).source = T i) ∧ (∀ i, (a i).target = ball 0 (9 / 4)) ∧
      (∀ i (x : T i), a i x.val = Complex.equivRealProdCLM.symm (k i x).val) ∧
      (∀ i (w : modelDisk),
        (a i).symm (Complex.equivRealProdCLM.symm w.val) = ((k i).symm w).val) ∧
      (∀ i, MapsTo (a i) (D i.val) (closedBall 0 1)) ∧
      (∀ i, IsLocalDiffeomorphOn IC IP ∞ (a i).symm collarAnnulus) ∧
      (∀ i, InjOn (a i).symm collarAnnulus) ∧
      (∀ i, MapsTo (a i).symm collarAnnulus ((T i : Set Y) \ D i.val)) ∧
      (∀ i, ∀ y ∈ T i, ∀ z ∈ T i, dist (G y) (G z) ≤ 4 * H * r i.val) ∧
      (∀ i, (T i : Set Y) \ D i.val ⊆ W) ∧
      (∀ i, MapsTo (e i.val).symm (ball (c i.val) (b i) \ closedBall (c i.val) (r i.val)) W) ∧
      (∀ i, (a i).symm '' collarAnnulus ⊆ W) ∧
      (V ∪ ⋃ i, (T i : Set Y)) ⊆ G ⁻¹' interior K ∧
      (V ∪ ⋃ i, (T i : Set Y)) \ (⋃ i, (a i).symm '' closedBall 0 2) ⊆ W := by
  intro D I
  have hH0 : 0 ≤ H := zero_le_one.trans hH
  have hη : 0 < η := (Finset.sum_nonneg (fun i _ ↦ (hr i).1.le)).trans_lt hsum
  have hμ : 0 < μ := (by positivity : 0 ≤ 4 * H * η).trans_lt hμη
  have hVK : V ⊆ G ⁻¹' interior K := fun y hy ↦
    hpad (mem_thickening_iff.mpr ⟨G y, hV hy, by rwa [dist_self]⟩)
  have hd (i : Fin m) : closedBall (c i) (r i) ⊆ (e i).target :=
    (closedBall_subset_closedBall (hr i).2.le).trans (ht i)
  have hD (i : Fin m) : IsClosed (D i) :=
    ((isCompact_closedBall _ _).image_of_continuousOn
      ((e i).continuousOn_symm.mono (hd i))).isClosed
  let inactive := {j : Fin m | ¬ (D j ∩ V).Nonempty}
  let O := G ⁻¹' interior K \ ⋃ j ∈ inactive, D j
  have hO : IsOpen O := (isOpen_interior.preimage hG).sdiff
    ((toFinite inactive).isClosed_biUnion fun i _ ↦ hD i)
  have hDO (i : I) : D i.val ⊆ O := by
    intro y hy
    obtain ⟨z, hz, hzV⟩ := i.property
    refine ⟨hpad (mem_thickening_iff.mpr ⟨G z, hV hzV, ?_⟩), ?_⟩
    · have hri : r i.val ≤ η :=
        (Finset.single_le_sum (fun j _ ↦ (hr j).1.le) (Finset.mem_univ i.val)).trans hsum.le
      have hdiam := chart_disk_diameter (e i.val) (r := r i.val) hH0
        (by linarith [(hr i.val).1]) (hr i.val).2.le (hl i.val) y hy z hz
      exact hdiam.trans_lt
        ((mul_le_mul_of_nonneg_left hri (by positivity : 0 ≤ 4 * H)).trans_lt hμη)
    · intro h
      obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.mp h
      have hne : i.val ≠ j := fun heq ↦ hj (heq ▸ i.property)
      exact disjoint_left.mp (hpair hne) hy hyj
  obtain ⟨b, T, k, a, hb, hbs, hT, hDT, hTO, ht', hTe, has, hat, ha, hk, hm, hloc, hi, hann⟩ :=
    exists_disjoint_thinDiskCollars (fun i : I ↦ e i.val) (fun i ↦ he i.val)
      (fun i ↦ he' i.val) (fun i ↦ c i.val) (fun i ↦ r i.val) (fun i ↦ (hr i.val).1)
      (fun i ↦ (hr i.val).2) (fun i ↦ hd i.val) hO hDO
      (fun _ _ hij ↦ hpair (fun heq ↦ hij (Subtype.ext heq)))
  have hrI : (∑ i : I, r i.val) < η := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i ↦ (D i ∩ V).Nonempty) r] at hsum
    exact (le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ ↦ (hr i.val).1.le))).trans_lt hsum
  have hTK (i : I) : (T i : Set Y) ⊆ G ⁻¹' interior K := (hTO i).trans sdiff_subset
  have hTW (i : I) : (T i : Set Y) \ D i.val ⊆ W := by
    rintro y ⟨hy, hn⟩
    apply hmiss
    refine ⟨preimage_mono interior_subset (hTK i hy), fun h ↦ ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    by_cases hjv : (D j ∩ V).Nonempty
    · let u : I := ⟨j, hjv⟩
      have hiu : i ≠ u := fun heq ↦ hn (heq.symm ▸ (show y ∈ D u.val from hj))
      exact disjoint_left.mp (hT hiu) hy (hDT u hj)
    exact (hTO i hy).2 (mem_iUnion₂.mpr ⟨j, hjv, hj⟩)
  have hPK := union_subset hVK (iUnion_subset hTK)
  refine ⟨b, T, k, a, hb, hrI, hbs.trans_lt (mul_lt_mul_of_pos_left hrI (by norm_num)),
    hT, hDT, fun i ↦ i.property.mono (inter_subset_inter_left V (hDT i)), hTK, hTe,
    has, hat, ha, hk, hm, hloc, hi, hann, ?_, hTW, ?_,
    fun i ↦ (hann i).image_subset.trans (hTW i), hPK, ?_⟩
  · intro i y hy z hz
    have hclosed := (hTe i).subset.trans (image_mono ball_subset_closedBall)
    exact chart_disk_diameter (e i.val) hH0 ((hb i).2.le.trans (min_le_right _ _))
      ((hb i).2.le.trans (min_le_left _ _)) (hl i.val) y (hclosed hy) z (hclosed hz)
  · intro i
    rw [mapsTo_iff_image_subset, ((e i.val).symm.injOn.mono
      (ball_subset_closedBall.trans (ht' i))).image_sdiff_subset (closedBall_subset_ball (hb i).1),
      ← hTe i]
    exact hTW i
  · rintro y ⟨hy, hn⟩
    have havoid (i : I) (h : y ∈ D i.val) : False := by
      have hy' : y ∈ (a i).source := (has i).symm.subset (hDT i h)
      exact hn (mem_iUnion.mpr ⟨i, _, closedBall_subset_closedBall one_le_two (hm i h),
        (a i).left_inv hy'⟩)
    rcases hy with hy | hy
    · apply hmiss
      refine ⟨preimage_mono interior_subset (hVK hy), fun h ↦ ?_⟩
      obtain ⟨j, hj⟩ := mem_iUnion.mp h
      exact havoid ⟨j, y, hj, hy⟩ hj
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    exact hTW i ⟨hi, havoid i⟩

end LeanGeometry.Ilmanen1995.CollaredRegion
