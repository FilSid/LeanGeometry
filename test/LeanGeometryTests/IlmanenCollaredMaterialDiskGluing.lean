module

import LeanGeometry.Ilmanen1995.CollaredMaterialDiskGluing
import Mathlib.Util.AssertNoSorry

/-! # Extending a material comparison from prescribed outer collar coordinates -/

namespace LeanGeometryTests.IlmanenCollaredMaterialDiskGluing

open Function Set TopologicalSpace TauCeti LeanGeometry.Ilmanen1995
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

example (p : Plane) (hp : ‖Complex.equivRealProdCLM.symm p‖ < 9 / 4) :
    p ∈ CollaredRegion.modelDisk :=
  CollaredRegion.mem_modelDisk_iff.mpr hp

-- Use the outer collar parametrizations and check that the final map sends
-- every source disk onto precisely the indicated target disk.
example {ι M N : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [TopologicalSpace N] [ChartedSpace Plane N]
    (V : Opens M) (U : Opens N) (A : Opens M) (B : Opens N)
    (C : ι → CollaredRegion M) [∀ i, FiniteCWType ↥(C i).SigmaBar]
    (hχ : ∀ i, eulerChar ↥(C i).SigmaBar = 1)
    (T : ι → Opens N) (g : Diffeomorph IP IP A B ∞)
    (k : ∀ i, Diffeomorph IP IP (T i) CollaredRegion.modelDisk ∞)
    (hV : (V : Set M) = (A : Set M) ∪ ⋃ i, (C i).U)
    (hU : (U : Set N) = (B : Set N) ∪ ⋃ i, (T i : Set N))
    (hC : Pairwise (Disjoint on fun i ↦ (C i).U))
    (hT : Pairwise (Disjoint on fun i ↦ (T i : Set N)))
    (hoverlap : ∀ i (x : A), x.val ∈ (C i).U ↔ (g x).val ∈ T i)
    (hcover : ∀ i, (A : Set M) ∩ (C i).U ⊆ (C i).ψ '' {w : ℂ | 2 ≤ ‖w‖ ∧ ‖w‖ < 9 / 4})
    (hcoord : ∀ i (w : ℂ), 2 ≤ ‖w‖ ∧ ‖w‖ < 9 / 4 →
      ∀ (ha : (C i).ψ w ∈ A) (ht : (g ⟨(C i).ψ w, ha⟩).val ∈ T i),
        (k i ⟨(g ⟨(C i).ψ w, ha⟩).val, ht⟩).val = Complex.equivRealProdCLM w) :
    ∃ F : Diffeomorph IP IP V U ∞,
      (∀ (x : V) (hx : x.val ∈ A), (F x).val = (g ⟨x.val, hx⟩).val) ∧
      ∀ i (x : V), x.val ∈ (C i).U ↔ (F x).val ∈ T i := by
  have hcollar (i : ι) (x : A) (hx : x.val ∈ (C i).U) :
      ∃ w : ℂ, (2 ≤ ‖w‖ ∧ ‖w‖ < 9 / 4) ∧ (C i).ψ w = x.val ∧
        (k i ⟨(g x).val, (hoverlap i x).mp hx⟩).val = Complex.equivRealProdCLM w := by
    rcases x with ⟨x, ha⟩
    obtain ⟨w, hw, heq⟩ := hcover i ⟨ha, hx⟩
    change (C i).ψ w = x at heq
    subst x
    exact ⟨w, hw, rfl, hcoord i w hw ha _⟩
  obtain ⟨F, hF, _, hdisks⟩ := CollaredRegion.exists_diffeomorph_of_exterior
    V U A B C hχ T g k hV hU hC hT hoverlap hcollar
  refine ⟨F, hF, ?_⟩
  intro i x
  obtain ⟨f, hf, hg, _⟩ := hdisks i
  constructor
  · intro hx
    rw [hf x hx]
    exact (f ⟨x.val, hx⟩).property
  · intro hx
    have h := hg (F x) hx
    rw [F.symm_apply_apply] at h
    rw [h]
    exact (f.symm ⟨(F x).val, hx⟩).property

assert_no_sorry CollaredRegion.modelDisk
assert_no_sorry CollaredRegion.mem_modelDisk_iff
assert_no_sorry CollaredRegion.exists_diffeomorph_of_exterior

end LeanGeometryTests.IlmanenCollaredMaterialDiskGluing
