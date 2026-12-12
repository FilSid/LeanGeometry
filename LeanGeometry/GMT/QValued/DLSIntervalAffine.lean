module

public import LeanGeometry.GMT.QValued.DLSIntervalMinimizer
public import Mathlib.Analysis.Normed.Affine.AddTorsor
import LeanGeometry.GMT.QValued.PathSelection
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Affine sheets of interval minimizers

De Lellis–Spadaro, *Q-valued functions revisited*, arXiv:0803.0060v4,
p. 51, proof of Proposition 3.22. This is the one-dimensional affine
representation used in the planar argument. The lifted curve saturates
the endpoint distance bound in the Euclidean product. Strict convexity
there forces the same affine interpolation at every parameter.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Q : ℕ} {a b : ℝ} {f : ℝ → Sym E Q}

/-- One optimal pairing of the endpoint values realizes the entire minimizer
on the closed interval, with all multiplicities retained. -/
theorem dls_interval_affine_sheets (hab : a < b) (hf : IsIntervalDirMinimizing a b f) :
    ∃ A B : Fin Q → E,
      (∀ t ∈ Icc a b,
        (List.ofFn (fun i => AffineMap.lineMap (A i) (B i) ((t-a)/(b-a))) : Multiset E) =
          (f t).val) ∧
      pairingCost A B = matchingDist (f a) (f b) := by
  let K := matchingDist (f a) (f b) / (b-a)
  have hs := (dls_interval_minimizing_iff hab f).mp hf
  have hdist (x y : Icc a b) (hxy : x ≤ y) :
      matchingDist (f x) (f y) = K * ((y : ℝ) - x) := by
    rw [hs x x.2 y y.2, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (show (x : ℝ) ≤ y from hxy))]
  obtain ⟨g,hg,hcost⟩ := exists_controlled_path_selection (fun x : Icc a b => f x)
    (fun x => K * x.val) (fun x y hxy => (hdist x y hxy).trans_le (mul_sub _ _ _).le)
  let G (x : Icc a b) : PiLp 2 (fun _ : Fin Q => E) := WithLp.toLp 2 (g x)
  have hlift (x y : Icc a b) (hxy : x ≤ y) :
      dist (G x) (G y) = K * ((y : ℝ) - x) := by
    apply le_antisymm
    · rw [mul_sub]
      exact hcost x y hxy
    · rw [← hdist x y hxy]
      exact matchingDist_le_pairingCost _ _ (hg x) (hg y)
  let l : Icc a b := ⟨a,left_mem_Icc.mpr hab.le⟩
  let u : Icc a b := ⟨b,right_mem_Icc.mpr hab.le⟩
  have hend : dist (G l) (G u) = matchingDist (f a) (f b) := by
    rw [hlift l u hab.le]
    exact div_mul_cancel₀ _ (sub_pos.mpr hab).ne'
  refine ⟨g l,g u,?_,hend⟩
  intro t ht
  let x : Icc a b := ⟨t,ht⟩
  have hleft : dist (G l) (G x) = ((t-a)/(b-a)) * dist (G l) (G u) := by
    rw [hlift l x ht.1, hend]
    dsimp only [K, l, x]
    ring
  have hright : dist (G x) (G u) = (1 - (t-a)/(b-a)) * dist (G l) (G u) := by
    rw [hlift x u ht.2, hend]
    dsimp only [K, u, x]
    have hba := (sub_pos.mpr hab).ne'
    field_simp
    ring
  have hline := eq_lineMap_of_dist_eq_mul_of_dist_eq_mul hleft hright
  have hsheet : g x = fun i => AffineMap.lineMap (g l i) (g u i) ((t-a)/(b-a)) := by
    funext i
    exact congrArg (fun v : PiLp 2 (fun _ : Fin Q => E) => v i) hline
  rw [← hsheet]
  exact hg x

/-- Conversely, every affine interpolation of optimally paired sheets
minimizes the Dirichlet energy for its two endpoint values. -/
theorem dls_interval_minimizing_iff_affine_sheets (hab : a < b) (f : ℝ → Sym E Q) :
    IsIntervalDirMinimizing a b f ↔
      ∃ A B : Fin Q → E,
        (∀ t ∈ Icc a b,
          (List.ofFn (fun i => AffineMap.lineMap (A i) (B i) ((t-a)/(b-a))) : Multiset E) =
            (f t).val) ∧
        pairingCost A B = matchingDist (f a) (f b) := by
  refine ⟨dls_interval_affine_sheets hab, ?_⟩
  rintro ⟨A,B,hval,hcost⟩
  apply (dls_interval_minimizing_iff hab f).mpr
  apply dls_interval_distance_eq hab
  intro x hx y hy
  apply (matchingDist_le_pairingCost _ _ (hval x hx) (hval y hy)).trans
  let u : PiLp 2 (fun _ : Fin Q => E) := WithLp.toLp 2 A
  let v : PiLp 2 (fun _ : Fin Q => E) := WithLp.toLp 2 B
  change dist (AffineMap.lineMap u v ((x-a)/(b-a))) (AffineMap.lineMap u v ((y-a)/(b-a))) ≤ _
  have huv : dist u v = matchingDist (f a) (f b) := hcost
  rw [dist_lineMap_lineMap, huv, Real.dist_eq, ← sub_div, sub_sub_sub_cancel_right,
    abs_div, abs_of_pos (sub_pos.mpr hab)]
  exact le_of_eq (by ring)

end LeanGeometry.QValued
