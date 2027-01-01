module

import LeanGeometry.Ilmanen1995.PrescribedDiskSeparation
import LeanGeometry.Ilmanen1995.PrescribedSubdisk
import Mathlib.Tactic.Linarith
import Mathlib.Util.AssertNoSorry

/-! # Separating prescribed disks and gluing a family of old material cuts -/

namespace LeanGeometryTests.IlmanenPrescribedDiskSeparation

open LeanGeometry.Ilmanen1995 LeanGeometry.Ilmanen1995.CollaredRegion
open Function Metric Set TopologicalSpace TauCeti
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {ι M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M]

example (C : CollaredRegion M) :
    IsOpen (C.SigmaBar \ C.ψ '' sphere 0 (3 / 2)) :=
  C.isOpen_sigmaBar_sdiff_middle

example (C : ι → CollaredRegion M) {A : Set M} (hc : IsPreconnected A)
    (hne : ∀ i, ¬ A ⊆ (C i).U)
    (hdis : Pairwise (Disjoint on fun i ↦ (C i).ψ '' collarAnnulus))
    (hjoin : ∀ i, (A ∩ (C i).ψ '' collarAnnulus).Nonempty)
    (hmiss : ∀ i, Disjoint A ((C i).ψ '' sphere 0 (3 / 2))) :
    (∀ i, Disjoint A (C i).SigmaBar) ∧ Pairwise (Disjoint on fun i ↦ (C i).U) := by
  obtain ⟨hA, _, hp⟩ := prescribed_disk_separation C (K := fun i ↦ (C i).U)
    (fun _ ↦ Subset.rfl) hdis hjoin hmiss (fun i _ hx _ ↦ ⟨A, hc, hx, Subset.rfl, hne i⟩)
  exact ⟨hA, hp⟩

variable {N E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]

-- Check the inverse overlap for every point of the target exterior.
example {A : Opens M} {B : Opens N}
    (C : ι → CollaredRegion M) (T : ι → Opens N)
    (g : Diffeomorph IP J A B ∞) (k : ∀ i, Diffeomorph J IP (T i) modelDisk ∞)
    {K : ι → Set M} (hsub : ∀ i, (C i).U ⊆ K i)
    (hdis : Pairwise (Disjoint on fun i ↦ (C i).ψ '' collarAnnulus))
    (hesc : ∀ i x, x ∈ A → x ∈ (C i).U →
      ∃ P : Set M, IsPreconnected P ∧ x ∈ P ∧ P ⊆ A ∧ ¬ P ⊆ K i)
    (W : ι → Set ℂ) (hne : ∀ i, (W i).Nonempty)
    (hw : ∀ i, W i ⊆ {w : ℂ | 2 ≤ ‖w‖ ∧ ‖w‖ < 9 / 4})
    (hA : ∀ i w, w ∈ collarAnnulus → ((C i).ψ w ∈ A ↔ w ∈ W i))
    (hB : ∀ i (y : T i), y.val ∈ B → Complex.equivRealProdCLM.symm (k i y).val ∈ W i)
    (hcoord : ∀ i w, w ∈ W i → ∀ ha : (C i).ψ w ∈ A,
      ∃ ht : (g ⟨(C i).ψ w, ha⟩).val ∈ T i,
        (k i ⟨(g ⟨(C i).ψ w, ha⟩).val, ht⟩).val = Complex.equivRealProdCLM w) :
    ∀ i (y : B), y.val ∈ T i → (g.symm y).val ∈ (C i).U := by
  obtain ⟨_, ho, _⟩ := prescribed_disk_overlap C T g k hsub hdis hesc W hne hw hA hB hcoord
  intro i y hy
  apply (ho i (g.symm y)).mpr
  rwa [g.apply_symm_apply]

-- Start with old material disks which may overlap. Choose and orient
-- the new cores using exterior escapes and glue the actual open unions.
example {A : Opens M} {B : Opens N}
    (R : ι → CollaredRegion M) (e : ∀ i, Diffeomorph IP IP (R i).uOpen modelDisk ∞)
    (T : ι → Opens N) (g : Diffeomorph IP J A B ∞)
    (k : ∀ i, Diffeomorph J IP (T i) modelDisk ∞)
    (hT : Pairwise (Disjoint on fun i ↦ (T i : Set N)))
    (ψ : ι → ℂ → M) (hψ : ∀ i, IsLocalDiffeomorphOn 𝓘(ℝ, ℂ) IP ∞ (ψ i) collarAnnulus)
    (hi : ∀ i, InjOn (ψ i) collarAnnulus)
    (hs : ∀ i, MapsTo (ψ i) collarAnnulus (R i).SigmaBar)
    (hdis : Pairwise (Disjoint on fun i ↦ ψ i '' collarAnnulus))
    (hesc : ∀ i x, x ∈ A → x ∈ (R i).SigmaBar →
      ∃ P : Set M, IsPreconnected P ∧ x ∈ P ∧ P ⊆ A ∧ ¬ P ⊆ (R i).SigmaBar)
    (W : ι → Set ℂ) (hne : ∀ i, (W i).Nonempty)
    (hw : ∀ i, W i ⊆ {w : ℂ | 2 ≤ ‖w‖ ∧ ‖w‖ < 9 / 4})
    (hA : ∀ i w, w ∈ collarAnnulus → (ψ i w ∈ A ↔ w ∈ W i))
    (hB : ∀ i (y : T i), y.val ∈ B → Complex.equivRealProdCLM.symm (k i y).val ∈ W i)
    (hcoord : ∀ i w, w ∈ W i → ∀ ha : ψ i w ∈ A,
      ∃ ht : (g ⟨ψ i w, ha⟩).val ∈ T i,
        (k i ⟨(g ⟨ψ i w, ha⟩).val, ht⟩).val = Complex.equivRealProdCLM w) :
    ∃ C : ι → CollaredRegion M,
      (∀ i, (C i).ψ = ψ i ∧ (C i).U ⊆ (R i).SigmaBar ∧ ContractibleSpace ↥(C i).SigmaBar) ∧
      Pairwise (Disjoint on fun i ↦ (C i).U) ∧
      let V := A ⊔ ⨆ i, (C i).uOpen
      let U := B ⊔ ⨆ i, T i
      ∃ F : Diffeomorph IP J V U ∞,
        (∀ (x : V) (hx : x.val ∈ A), (F x).val = (g ⟨x.val, hx⟩).val) ∧
        (∀ (y : U) (hy : y.val ∈ B), (F.symm y).val = (g.symm ⟨y.val, hy⟩).val) ∧
        ∀ i (x : V), x.val ∈ (C i).U ↔ (F x).val ∈ T i := by
  have hnew (i : ι) : ∃ C : CollaredRegion M, C.ψ = ψ i ∧ C.U ⊆ (R i).SigmaBar ∧
      ContractibleSpace ↥C.SigmaBar := by
    obtain ⟨w, hz⟩ := hne i
    have hzw := hw i hz
    have hzc : w ∈ collarAnnulus := ⟨one_lt_two.trans_le hzw.1, hzw.2⟩
    obtain ⟨P, hp, hP, hPA, hn⟩ := hesc i _ ((hA i w hzc).mpr hz) (hs i hzc)
    have hd : Disjoint P (ψ i '' sphere (0 : ℂ) (3 / 2)) := by
      rw [disjoint_left]
      rintro _ hx ⟨v, hv, rfl⟩
      have hn := mem_sphere_zero_iff_norm.mp hv
      have h := hw i ((hA i v ⟨by linarith, by linarith⟩).mp (hPA hx))
      linarith [h.1]
    obtain ⟨C, he, hu, _, hc, _⟩ := (R i).exists_prescribed_subdisk (e i) (hψ i) (hi i) (hs i)
      ⟨w, ⟨by linarith [hzw.1], hzw.2⟩, P, hp, hP, hd, hn⟩
    exact ⟨C, he, hu, hc⟩
  choose C hC using hnew
  have he (i : ι) := (hC i).1
  have hsub (i : ι) := (hC i).2.1
  have hc (i : ι) : ContractibleSpace ↥(C i).SigmaBar := (hC i).2.2
  have hχ (i : ι) : eulerChar ↥(C i).SigmaBar = 1 := eulerChar_of_contractibleSpace
  refine ⟨C, hC, ?_⟩
  exact exists_diffeomorph_of_prescribed_annuli C hχ T g k hT hsub
    (by simpa only [he] using hdis) (fun i x hx hy ↦ hesc i x hx (hsub i hy)) W hne hw
    (by simpa only [he] using hA) hB (by simpa only [he] using hcoord)

assert_no_sorry isOpen_sigmaBar_sdiff_middle
assert_no_sorry prescribed_disk_separation
assert_no_sorry prescribed_disk_overlap
assert_no_sorry exists_diffeomorph_of_prescribed_annuli

end LeanGeometryTests.IlmanenPrescribedDiskSeparation
