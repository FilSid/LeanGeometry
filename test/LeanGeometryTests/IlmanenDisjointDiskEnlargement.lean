module

import LeanGeometry.Ilmanen1995.DisjointDiskEnlargement
import LeanGeometry.Ilmanen1995.DiskExteriorEscape
import LeanGeometry.Ilmanen1995.GlobalChartSeamBudget
import Mathlib.Tactic.Linarith
import Mathlib.Util.AssertNoSorry

/-! # Enlarge the indexed output of the global radius budget -/

namespace LeanGeometryTests.IlmanenDisjointDiskEnlargement

open LeanGeometry.Ilmanen1995 LeanGeometry.Ilmanen1995.CollaredRegion
open Set Metric TopologicalSpace Function
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓘(ℝ, E2)

example {Y ι : Type*} [TopologicalSpace Y] [T2Space Y] [Finite ι] {P : Set Y}
    (O : ι → OpenPartialHomeomorph Y E2) (c : ι → E2) (r : ι → ℝ)
    {R : ℝ} (hr : ∀ i, 0 < r i) (hR : ∀ i, r i < R)
    (ht : ∀ i, closedBall (c i) R ⊆ (O i).target) (hP : IsOpen P)
    (hs : ∀ i, (O i).symm '' closedBall (c i) (r i) ⊆ P)
    (hd : Pairwise (Disjoint on fun i ↦ (O i).symm '' closedBall (c i) (r i))) :
    ∃ b : ι → ℝ, (∀ i, b i ∈ Ioo (r i) (min R (2 * r i)) ∧
      closedBall (c i) (b i) ⊆ (O i).target ∧ (O i).symm '' closedBall (c i) (b i) ⊆ P) ∧
      Pairwise (Disjoint on fun i ↦ (O i).symm '' closedBall (c i) (b i)) :=
  exists_disjoint_disk_enlargement O c r hr hR
    (fun i ↦ (closedBall_subset_closedBall (hR i).le).trans (ht i)) hP hs hd

-- Ask for half the final radius budget before merging. The open region
-- can be chosen after seeing the merged disks. Model cores retain the
-- original cover and support the exterior overlap and escape arguments.
example {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace Plane Y] [IsManifold IP ∞ Y]
    {m : ℕ} (O : Fin m → OpenPartialHomeomorph Y E2)
    (hO : ∀ j, ContMDiffOn IP I2 ∞ (O j) (O j).source)
    (hO' : ∀ j, ContMDiffOn I2 IP ∞ (O j).symm (O j).target)
    (K : Fin m → Set E2) (hc : ∀ j, IsCompact (K j)) (hs : ∀ j, K j ⊆ (O j).target) :
    ∃ R : ℝ, 0 < R ∧ ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ balls : List (Fin m × E2 × ℝ),
        (∀ a ∈ balls, 0 ≤ a.2.2 ∧ closedBall a.2.1 a.2.2 ⊆ K a.1) →
        (balls.map (fun a ↦ a.2.2)).sum < η →
        ∃ l : List (Fin m × E2 × ℝ),
          let D := fun i : Fin l.length ↦ (O l[i].1).symm '' closedBall l[i].2.1 l[i].2.2
          let S := ⋃ a ∈ balls, (O a.1).symm '' closedBall a.2.1 a.2.2
          S ⊆ ⋃ i, D i ∧ (∑ i : Fin l.length, l[i].2.2) < ε / 2 ∧
          ∀ P : Set Y, IsOpen P → (∀ i, D i ⊆ P) →
            ∃ (b : Fin l.length → ℝ) (T : Fin l.length → Opens Y)
              (k : ∀ i, Diffeomorph IP IP (T i) modelDisk ∞)
              (e : Fin l.length → OpenPartialHomeomorph Y ℂ),
              let F := fun i ↦ (e i).symm '' closedBall 0 2
              (∀ i, b i ∈ Ioo l[i].2.2 (min R (2 * l[i].2.2))) ∧ (∑ i, b i) < ε ∧
              Pairwise (Disjoint on fun i ↦ (T i : Set Y)) ∧
              (∀ i, (T i : Set Y) ⊆ P) ∧ (∀ i, D i ⊆ F i ∧ F i ⊆ T i) ∧
              S ⊆ ⋃ i, F i ∧
              (∀ i (y : T i), y.val ∈ P \ ⋃ j, F j →
                2 < ‖Complex.equivRealProdCLM.symm (k i y).val‖) ∧
              ∀ C : Set Y, IsPreconnected C → C ⊆ P → ∀ L L' : Set Y, L ⊆ L' → ¬ C ⊆ L' →
                (∀ i, (C ∩ F i).Nonempty → (closure L ∩ F i).Nonempty → F i ⊆ L') →
                ∀ x ∈ C \ ⋃ i, F i, ∃ Z : Set Y, IsPreconnected Z ∧ x ∈ Z ∧
                  Z ⊆ P \ ⋃ i, F i ∧ ¬ Z ⊆ L := by
  obtain ⟨R, hR, _, hmerge⟩ :=
    exists_pairwise_disjoint_globally_tiny_multiChart_closedBalls_cover O hO hO' K hc hs
  refine ⟨R, hR, fun ε hε ↦ ?_⟩
  obtain ⟨η, hη, hcut⟩ := hmerge (ε / 2) (half_pos hε)
  refine ⟨η, hη, fun balls hballs hsum ↦ ?_⟩
  obtain ⟨l, hm, hp, hu, ht⟩ := hcut balls hballs hsum
  obtain ⟨hmem, hpw, hcover, htotal⟩ := indexed_multiChart_closedBalls_cover balls l hm hp hu ht
  refine ⟨l, ?_⟩
  intro D S
  refine ⟨hcover, htotal, fun P hP hDP ↦ ?_⟩
  obtain ⟨b, T, k, e, hb, hsum', hpair, hDT, hTP, _, _, hes, het, he, _, hsmall, _⟩ :=
    exists_disjoint_thinDiskCollars (fun i : Fin l.length ↦ O l[i].1)
      (fun i ↦ hO l[i].1) (fun i ↦ hO' l[i].1) (fun i ↦ l[i].2.1) (fun i ↦ l[i].2.2)
      (fun i ↦ (hmem i).1) (fun i ↦ (hmem i).2.1) (fun i ↦ (hmem i).2.2.2)
      hP hDP hpw
  obtain ⟨_, _, hFT, _, _, hB, _⟩ := thinDiskCollar_overlap T k e hes het he hpair
  refine ⟨b, T, k, e, ?_⟩
  intro F
  have hDF (i) : D i ⊆ F i := by
    intro x hx
    have ht : x ∈ (e i).source := (hes i).symm.subset (hDT i hx)
    exact ⟨_, closedBall_subset_closedBall one_le_two (hsmall i hx), (e i).left_inv ht⟩
  refine ⟨hb, by linarith, hpair, hTP, fun i ↦ ⟨hDF i, (hFT i).2⟩,
    hcover.trans (iUnion_mono hDF), fun i y hy ↦ (hB i y hy.2).1, ?_⟩
  intro C hC hCP L L' hLL' hesc hsmall' x hx
  exact exists_preconnected_disk_exterior_escape e het hP hC hCP hLL' hesc
    (fun i j hij ↦ (hpair hij).mono (hFT i).2 (hFT j).2)
    (fun i _ ↦ (hFT i).2.trans (hTP i)) hsmall' hx

assert_no_sorry exists_disjoint_disk_enlargement
assert_no_sorry exists_disjoint_thinDiskCollars

end LeanGeometryTests.IlmanenDisjointDiskEnlargement
