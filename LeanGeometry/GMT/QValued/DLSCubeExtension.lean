module

public import LeanGeometry.GMT.QValued.DLSCubeBlend
import LeanGeometry.GMT.QValued.DLSBoundedExtension

/-!
# DLS Lemma 1.8 on Euclidean cubes

The same constant works in all source and target dimensions. Retraction
onto the simultaneous centered bounds of the boundary data is short and
gives factor one in the radius estimate (1.9).
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open Set Metric
open scoped NNReal
attribute [local instance] matchingMetric

theorem dls_lemma_1_8 (Q : ℕ) [NeZero Q] :
    ∃ c : ℝ≥0, 1 ≤ c ∧ ∀ {m n : ℕ} [NeZero m] (a : Source m) {R : ℝ} (_ : 0 < R)
      (f : Source m → Sym (Source n) Q) {K : ℝ≥0},
      LipschitzOnWith K f (frontier (dlsClosedCube a R)) →
      ∃ g : Source m → Sym (Source n) Q,
        LipschitzOnWith (c * K) g (dlsClosedCube a R) ∧
        EqOn f g (frontier (dlsClosedCube a R)) ∧
        ∀ (P : Source n) (r : ℝ),
          (∀ x ∈ frontier (dlsClosedCube a R), matchingDist (f x) (Sym.replicate Q P) ≤ r) →
          ∀ x, matchingDist (g x) (Sym.replicate Q P) ≤ r := by
  classical
  obtain ⟨c,hc,H⟩ := dls_cube_blend Q
  let k : ℝ≥0 := ⟨c,zero_le_one.trans hc⟩
  refine ⟨k,hc,?_⟩
  intro m n _ a R hR f K hf
  let C := dlsClosedCube a R
  let B := frontier C
  let z := dlsCubeFace a R (0,true) a
  have hz : z ∈ B := dlsCubeFace_mem hR (fun _ => by simpa using hR.le) _
  rcases eq_or_lt_of_le (show 0 ≤ K from zero_le) with hk | hk
  · subst K
    refine ⟨fun _ => f z,?_,?_,fun P r h _ => h z hz⟩
    · apply LipschitzOnWith.of_dist_le_mul
      intro x _ y _
      simp
    · intro x hx
      apply dist_eq_zero.mp
      exact le_antisymm (by simpa using hf.dist_le_mul x hx z hz) dist_nonneg
  obtain ⟨g,hb,hi⟩ := H a hR f K hk hf
  obtain ⟨r,hr,he,hb'⟩ := matching_retraction_preserving_bounds (f '' B) ⟨f z,z,hz,rfl⟩
  let G := B.piecewise f g
  have hl : LipschitzOnWith (k * K) G C := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hd (u : Source m) (hu : u ∉ B) : 0 < dlsCubeDepth a R u :=
      lt_of_le_of_ne (dlsCubeDepth_nonneg _ _ _) fun h =>
        hu ((dlsCubeDepth_eq_zero_iff hR).mp h.symm)
    rw [NNReal.coe_mul]
    change dist (B.piecewise f g x) (B.piecewise f g y) ≤ c * K * dist x y
    by_cases hx' : x ∈ B
    · rw [piecewise_eq_of_mem _ _ _ hx']
      by_cases hy' : y ∈ B
      · rw [piecewise_eq_of_mem _ _ _ hy']
        exact (hf.dist_le_mul _ hx' _ hy').trans
          (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left K.coe_nonneg hc) dist_nonneg)
      rw [piecewise_eq_of_notMem _ _ _ hy',dist_comm,dist_comm x y]
      exact hb y hy (hd _ hy') x hx'
    rw [piecewise_eq_of_notMem _ _ _ hx']
    by_cases hy' : y ∈ B
    · rw [piecewise_eq_of_mem _ _ _ hy']
      exact hb x hx (hd _ hx') y hy'
    rw [piecewise_eq_of_notMem _ _ _ hy']
    exact hi x hx (hd _ hx') y hy (hd _ hy')
  refine ⟨r ∘ G,?_,?_,?_⟩
  · simpa only [one_mul] using hr.comp_lipschitzOnWith hl
  · intro x hx
    change f x = r (B.piecewise f g x)
    rw [piecewise_eq_of_mem _ _ _ hx,he (f x) ⟨x,hx,rfl⟩]
  · intro P s h x
    apply hb' P s _ (G x)
    rintro _ ⟨y,hy,rfl⟩
    exact h y hy

end LeanGeometry.QValued
