module

import LeanGeometry.Ilmanen1995.ThinDiskCollar
import LeanGeometry.Ilmanen1995.PrescribedDiskSeparation
import Mathlib.Util.AssertNoSorry

/-! # Glue on the actual complement of the closed model cores -/

namespace LeanGeometryTests.IlmanenThinDiskCollar

open LeanGeometry.Ilmanen1995 LeanGeometry.Ilmanen1995.CollaredRegion
open Function Metric Set TopologicalSpace TauCeti
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓘(ℝ, E2)

example (c : E2) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    let T : Opens E2 := ⟨ball c (r + ε), isOpen_ball⟩
    ∃ k : Diffeomorph I2 IP T modelDisk ∞,
      (∀ x : T, ‖x.val - c‖ ≤ r → ‖Complex.equivRealProdCLM.symm (k x).val‖ ≤ 1) ∧
      ∀ w : modelDisk, 1 < ‖Complex.equivRealProdCLM.symm w.val‖ →
        ‖(k.symm w).val - c‖ ∈ Ioo r (r + ε) :=
  exists_thinDiskCollar c hr (lt_add_of_pos_right _ hε)

variable {ι M : Type*} [Finite ι] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M]
    {N E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} [TopologicalSpace N] [T2Space N] [ChartedSpace H N]

-- The lift need only be injective on the exterior and the open collars.
-- Its values at model radius at most one are never used.
example (U : Opens N) (O : ι → OpenPartialHomeomorph N E2)
    (hO : ∀ i, ContMDiffOn J I2 ∞ (O i) (O i).source)
    (hO' : ∀ i, ContMDiffOn I2 J ∞ (O i).symm (O i).target)
    (c : ι → E2) (r R : ι → ℝ) (hr : ∀ i, 0 < r i) (hrR : ∀ i, r i < R i)
    (hR : ∀ i, closedBall (c i) (R i) ⊆ (O i).target)
    (hsub : ∀ i, (O i).symm '' ball (c i) (R i) ⊆ U)
    (hdis : Pairwise (Disjoint on fun i ↦ (O i).symm '' ball (c i) (R i))) :
    ∃ (e : ι → OpenPartialHomeomorph N ℂ) (B : Opens N),
      (∀ i, (e i).source = (O i).symm '' ball (c i) (R i) ∧ (e i).target = ball 0 (9 / 4) ∧
        MapsTo (e i) ((O i).symm '' closedBall (c i) (r i)) (closedBall 0 1) ∧
        IsLocalDiffeomorphOn IC J ∞ (e i).symm collarAnnulus ∧ InjOn (e i).symm collarAnnulus ∧
        MapsTo (e i).symm collarAnnulus ((e i).source \ (O i).symm '' closedBall (c i) (r i))) ∧
      (B : Set N) = (U : Set N) \ ⋃ i, (e i).symm '' closedBall 0 2 ∧
      ∀ (C : ι → CollaredRegion M) (_hcw : ∀ i, FiniteCWType ↥(C i).SigmaBar),
        (∀ i, eulerChar ↥(C i).SigmaBar = 1) →
        ∀ (A : Opens M) (g : Diffeomorph IP J A B ∞) (L : N → M),
        InjOn L ((B : Set N) ∪ ⋃ i, (e i).symm '' collarAnnulus) →
        (∀ y : B, (g.symm y).val = L y.val) →
        (∀ i w, w ∈ collarAnnulus → (C i).ψ w = L ((e i).symm w)) →
        ∀ K : ι → Set M, (∀ i, (C i).U ⊆ K i) →
        (∀ i x, x ∈ A → x ∈ (C i).U →
          ∃ P : Set M, IsPreconnected P ∧ x ∈ P ∧ P ⊆ A ∧ ¬ P ⊆ K i) →
        Pairwise (Disjoint on fun i ↦ (C i).U) ∧
          Nonempty (Diffeomorph IP J (A ⊔ ⨆ i, (C i).uOpen : Opens M) U ∞) := by
  choose T k e hT hs ht he _ hin hloc hi hm using fun i ↦
    exists_thinDiskCollar_of_chart (O i) (hO i) (hO' i) (c i) (hr i) (hrR i) (hR i)
  have hpair : Pairwise (Disjoint on fun i ↦ (T i : Set N)) := by
    simpa only [hT] using hdis
  let D := fun i ↦ (e i).symm '' closedBall 0 2
  let W := {w : ℂ | 2 < ‖w‖ ∧ ‖w‖ < 9 / 4}
  obtain ⟨hne, hw, hD, _, hmem, hB, hcoord⟩ := thinDiskCollar_overlap T k e hs ht he hpair
  have hclosed : IsClosed (⋃ i, D i) := isClosed_iUnion_of_finite fun i ↦ (hD i).1.isClosed
  let B : Opens N := ⟨(U : Set N) \ ⋃ i, D i, U.isOpen.sdiff hclosed⟩
  have hTU (i : ι) : (T i : Set N) ⊆ U := (hT i).subset.trans (hsub i)
  have hcover : B ⊔ ⨆ i, T i = U := by
    apply SetLike.coe_injective
    rw [Opens.coe_sup, Opens.coe_iSup]
    refine subset_antisymm (union_subset sdiff_subset (iUnion_subset hTU)) fun x hx ↦ ?_
    by_cases h : x ∈ ⋃ i, D i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact Or.inr (mem_iUnion.mpr ⟨i, (hD i).2 hi⟩)
    exact Or.inl ⟨hx, h⟩
  refine ⟨e, B, fun i ↦ ⟨(hs i).trans (hT i), ht i, hin i, hloc i, hi i, ?_⟩, rfl, ?_⟩
  · rw [hs]
    exact hm i
  intro C hcw hχ A g L hL hg hψ K hK hesc
  have hdisj : Pairwise (Disjoint on fun i ↦ (C i).ψ '' collarAnnulus) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, heq⟩
    rw [hψ j w hw, hψ i v hv] at heq
    have h := hL (Or.inr (mem_iUnion.mpr ⟨j, w, hw, rfl⟩))
      (Or.inr (mem_iUnion.mpr ⟨i, v, hv, rfl⟩)) heq
    exact disjoint_left.mp (hpair hij) (hm i hv).1 (h ▸ (hm j hw).1)
  have hmap (i : ι) (w : ℂ) (hw : w ∈ collarAnnulus) (ha : (C i).ψ w ∈ A) :
      (g ⟨(C i).ψ w, ha⟩).val = (e i).symm w := by
    apply hL (Or.inl (g ⟨_, ha⟩).property) (Or.inr (mem_iUnion.mpr ⟨i, w, hw, rfl⟩))
    rw [← hg, g.symm_apply_apply]
    exact hψ i w hw
  have hA (i : ι) (w : ℂ) (hz : w ∈ collarAnnulus) : (C i).ψ w ∈ A ↔ w ∈ W := by
    rw [← hmem i w hz]
    constructor
    · intro ha
      rw [← hmap i w hz ha]
      exact (g ⟨_, ha⟩).property.2
    intro hn
    let y : B := ⟨(e i).symm w, hTU i (hm i hz).1, hn⟩
    rw [hψ i w hz, ← hg y]
    exact (g.symm y).property
  obtain ⟨hp, F, _⟩ := exists_diffeomorph_of_prescribed_annuli C hχ T g k hpair hK hdisj
    hesc (fun _ ↦ W) (fun _ ↦ hne) (fun _ ↦ hw) hA
    (fun i y hy ↦ hB i y hy.2) (fun i w hz ha ↦ by
      have hc : w ∈ collarAnnulus := ⟨one_lt_two.trans hz.1, hz.2⟩
      rw [hmap i w hc ha]
      exact hcoord i w hc)
  refine ⟨hp, ?_⟩
  rw [← hcover]
  exact ⟨F⟩

assert_no_sorry exists_thinDiskCollar
assert_no_sorry exists_thinDiskCollar_of_chart
assert_no_sorry thinDiskCollar_overlap

end LeanGeometryTests.IlmanenThinDiskCollar
