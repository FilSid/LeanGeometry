module

import LeanGeometry.Ilmanen1995.DiskExteriorEscape
import LeanGeometry.Ilmanen1995.PrescribedDiskSeparation
import LeanGeometry.Ilmanen1995.ThinDiskCollar
import Mathlib.Util.AssertNoSorry

/-! # Retain exterior connections and pull an escape back before gluing -/

namespace LeanGeometryTests.IlmanenDiskExteriorEscape

open LeanGeometry.Ilmanen1995 LeanGeometry.Ilmanen1995.CollaredRegion
open Function Metric Set TopologicalSpace TauCeti
open scoped ContDiff Manifold

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {ι X : Type*} [Finite ι] [TopologicalSpace X] {C P : Set X}

-- The original set need not be open. The collars of untouched disks can leave P.
example (D T : ι → Set X) (hD : ∀ i, IsClosed (D i))
    (hT : ∀ i, IsOpen (T i)) (hsub : ∀ i, D i ⊆ T i)
    (hdis : Pairwise (Disjoint on T)) (hann : ∀ i, IsConnected (T i \ D i))
    (hC : IsPreconnected C) (hCP : C ⊆ P)
    (hstay : ∀ i, (C ∩ T i).Nonempty → T i ⊆ P)
    {x y : X} (hx : x ∈ C \ ⋃ i, D i) (hy : y ∈ C \ ⋃ i, D i) :
    ∃ Z : Set X, IsConnected Z ∧ x ∈ Z ∧ y ∈ Z ∧ Z ⊆ P \ ⋃ i, D i := by
  obtain ⟨Z, hZ, hCZ, hZP⟩ := exists_preconnected_exterior_of_collars D hD hC hCP
    (fun i hi ↦ ⟨T i, hT i, hsub i, hstay i (hi.mono (inter_subset_inter_right _ (hsub i))),
      fun j hj ↦ (hdis hj.symm).mono_right (hsub j), (hann i).isPreconnected⟩)
  exact ⟨Z, ⟨⟨x, hCZ hx⟩, hZ⟩, hCZ hx, hCZ hy, hZP⟩

-- No two points of a component are separated by removing the coordinate disks.
example [T2Space X] (e : ι → OpenPartialHomeomorph X E2)
    (c : ι → E2) (r R : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (hrR : ∀ i, r i < R i)
    (ht : ∀ i, closedBall (c i) (R i) ⊆ (e i).target) (hP : IsOpen P) {x : X} :
    let D := fun i ↦ (e i).symm '' closedBall (c i) (r i)
    Pairwise (Disjoint on D) →
    (∀ i, (connectedComponentIn P x ∩ D i).Nonempty → D i ⊆ P) →
    x ∈ P \ ⋃ i, D i →
    connectedComponentIn (P \ ⋃ i, D i) x = connectedComponentIn P x \ ⋃ i, D i := by
  intro D hdis hstay hx
  obtain ⟨Z, hZ, hCZ, hZP⟩ := exists_preconnected_exterior_of_chart_disks (by simp) e c r hr
    (fun i ↦ (closedBall_subset_closedBall (hrR i).le).trans (ht i)) hP
    isPreconnected_connectedComponentIn (connectedComponentIn_subset _ x) hdis hstay
  refine Subset.antisymm (fun y hy ↦ ⟨connectedComponentIn_mono x sdiff_subset hy,
    (connectedComponentIn_subset _ x hy).2⟩) ?_
  exact hCZ.trans (hZ.subset_connectedComponentIn (hCZ ⟨mem_connectedComponentIn hx.1, hx.2⟩) hZP)

variable {M N E H : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} [TopologicalSpace N] [T2Space N] [ChartedSpace H N]

-- Use the thin collar coordinates and apply prescribed disk gluing. The input escape
-- is on the uncut target. Its endpoint is allowed to lie in another removed disk.
example {A : Opens M} {B V : Opens N}
    (F : ι → CollaredRegion M) [∀ i, FiniteCWType ↥(F i).SigmaBar]
    (hχ : ∀ i, eulerChar ↥(F i).SigmaBar = 1)
    (T : ι → Opens N) (g : Diffeomorph IP J A B ∞)
    (k : ∀ i, Diffeomorph J IP (T i) modelDisk ∞)
    (e : ι → OpenPartialHomeomorph N ℂ)
    (hs : ∀ i, (e i).source = T i) (ht : ∀ i, (e i).target = ball 0 (9 / 4))
    (he : ∀ i (x : T i), e i x.val = Complex.equivRealProdCLM.symm (k i x).val)
    (hT : Pairwise (Disjoint on fun i ↦ (T i : Set N))) (hTV : ∀ i, T i ≤ V)
    {L : ι → Set M} (hsub : ∀ i, (F i).U ⊆ L i)
    (hdis : Pairwise (Disjoint on fun i ↦ (F i).ψ '' collarAnnulus))
    {K K' : ι → Set N} (hKK' : ∀ i, K i ⊆ K' i)
    (hmap : ∀ i (x : A), x.val ∈ L i → (g x).val ∈ K i)
    (hsmall : ∀ i j, (closure (K i) ∩ T j).Nonempty → (T j : Set N) ⊆ K' i)
    (hlarge : ∀ i (x : A), x.val ∈ (F i).U →
      ¬ connectedComponentIn (V : Set N) (g x).val ⊆ K' i)
    (hB : (B : Set N) = (V : Set N) \ ⋃ i, (e i).symm '' closedBall 0 2)
    (hA : ∀ i w, w ∈ collarAnnulus → ((F i).ψ w ∈ A ↔ (e i).symm w ∈ B))
    (hmatch : ∀ i w, w ∈ collarAnnulus → ∀ ha : (F i).ψ w ∈ A,
      (g ⟨(F i).ψ w, ha⟩).val = (e i).symm w) :
    Pairwise (Disjoint on fun i ↦ (F i).U) ∧
    let U := A ⊔ ⨆ i, (F i).uOpen
    let V' := B ⊔ ⨆ i, T i
    ∃ G : Diffeomorph IP J U V' ∞,
      (∀ (x : U) (hx : x.val ∈ A), (G x).val = (g ⟨x.val, hx⟩).val) ∧
      (∀ (y : V') (hy : y.val ∈ B), (G.symm y).val = (g.symm ⟨y.val, hy⟩).val) ∧
      ∀ i (x : U), x.val ∈ (F i).U ↔ (G x).val ∈ T i := by
  let D := fun i ↦ (e i).symm '' closedBall 0 2
  obtain ⟨hne, hw, hDT, _, hW, hBcoord, hcoord⟩ := thinDiskCollar_overlap T k e hs ht he hT
  have hpair : Pairwise (Disjoint on D) := fun i j hij ↦
    (hT hij).mono (hDT i).2 (hDT j).2
  have hesc : ∀ i x, x ∈ A → x ∈ (F i).U →
      ∃ Z : Set M, IsPreconnected Z ∧ x ∈ Z ∧ Z ⊆ A ∧ ¬ Z ⊆ L i := by
    intro i x hx hxF
    let a : A := ⟨x, hx⟩
    have hy : (g a).val ∈ (V : Set N) \ ⋃ j, D j := hB.subset (g a).property
    obtain ⟨Z, hZ, hz, hZB, hne'⟩ := exists_preconnected_disk_exterior_escape e ht
      V.isOpen isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
      (hKK' i) (hlarge i a hxF) hpair (fun j _ ↦ (hDT j).2.trans (hTV j))
      (fun j _ hhit ↦ (hDT j).2.trans (hsmall i j
        (hhit.mono (inter_subset_inter_right _ (hDT j).2))))
      (x := (g a).val) ⟨mem_connectedComponentIn hy.1, hy.2⟩
    exact exists_preconnected_escape_of_exterior_homeomorph g.toHomeomorph (hmap i)
      (x := a) hZ hz (hZB.trans hB.ge) hne'
  refine exists_diffeomorph_of_prescribed_annuli F hχ T g k hT hsub hdis hesc
    (fun _ ↦ {w : ℂ | 2 < ‖w‖ ∧ ‖w‖ < 9 / 4}) (fun _ ↦ hne) (fun _ ↦ hw) ?_ ?_ ?_
  · intro i w h
    refine (hA i w h).trans (Iff.trans ?_ (hW i w h))
    exact ⟨fun hmem ↦ (hB.subset hmem).2, fun hmiss ↦
      hB.ge ⟨hTV i (hcoord i w h).choose, hmiss⟩⟩
  · exact fun i y hy ↦ hBcoord i y (hB.subset hy).2
  · intro i w h ha
    have hw' : w ∈ collarAnnulus := ⟨one_lt_two.trans h.1, h.2⟩
    rw [hmatch i w hw' ha]
    exact hcoord i w hw'

assert_no_sorry exists_preconnected_exterior_of_collars
assert_no_sorry exists_preconnected_exterior_of_chart_disks
assert_no_sorry exists_preconnected_disk_exterior_escape
assert_no_sorry exists_preconnected_escape_of_exterior_homeomorph

end LeanGeometryTests.IlmanenDiskExteriorEscape
