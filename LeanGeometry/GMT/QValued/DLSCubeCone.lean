module

public import LeanGeometry.GMT.QValued.DLSBoundedExtension
import LeanGeometry.GMT.QValued.DLSLipschitz
import LeanGeometry.GMT.QValued.HirschRetraction
import Mathlib.Tactic.Linarith

/-! # Quantitative homotopies of Q-valued maps

DLS, arXiv:0803.0060v4, Lemma 1.8, pp. 12–13. The base of the cone can be
any bounded pseudometric space. This separates the target argument (splitting
and contracting the sheets) from the parametrization of a ball or a cube.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open Set Metric
open scoped NNReal
attribute [local instance] matchingMetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Q : ℕ}

/-- The sheetwise contraction in DLS (1.10). -/
@[expose] def radialSheets (P : E) (s : ℝ) (T : Sym E Q) : Sym E Q :=
  T.map fun z => s • (z - P) + P

@[simp] theorem radialSheets_one (P : E) (T : Sym E Q) : radialSheets P 1 T = T := by
  simp only [radialSheets, one_smul, sub_add_cancel]
  exact Sym.map_id T

private theorem radialSheets_labels (P : E) (s : ℝ) (a : PiLp 2 (fun _ : Fin Q => E)) :
    radialSheets P s (forgetLabels a) = forgetLabels
      (s • (a - WithLp.toLp 2 (fun _ => P)) + WithLp.toLp 2 (fun _ => P)) := by
  apply Sym.ext
  rw [radialSheets,Sym.coe_map]
  change Multiset.map _ (List.ofFn a.ofLp : Multiset E) =
    (List.ofFn (fun i => s • (a i - P) + P) : Multiset E)
  symm
  rw [List.ofFn_comp' a.ofLp (fun z => s • (z - P) + P), ← Multiset.map_coe]

theorem radialSheets_dist (P : E) (s t : ℝ) (S T : Sym E Q) :
    dist (radialSheets P s S) (radialSheets P t T) ≤
      |s| * dist S T + |s-t| * dist T (Sym.replicate Q P) := by
  obtain ⟨x,y,rfl,rfl,hxy⟩ := exists_optimal_labels S T
  let c : PiLp 2 (fun _ : Fin Q => E) := WithLp.toLp 2 (fun _ => P)
  rw [radialSheets_labels, radialSheets_labels]
  refine (forgetLabels_lipschitz.dist_le_mul _ _).trans ?_
  rw [NNReal.coe_one, one_mul, dist_add_right]
  refine (dist_triangle _ (s • (y-c)) _).trans ?_
  rw [dist_smul₀,dist_sub_right,dist_eq_norm (s • _) (t • _),← sub_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,← dist_eq_norm,hxy,
    ← matchingDist_forgetLabels_replicate]
  exact le_rfl

omit [InnerProductSpace ℝ E] in
private theorem cone_center_bound (hQ : 0 < Q) (T : Sym E Q) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ i j, dist (sheets T i) (sheets T j) ≤ 3 * ((Q : ℝ)-1) * R) :
    ∃ P, dist T (Sym.replicate Q P) ≤ 3 * (Q : ℝ)^2 * R := by
  let P := sheets T ⟨0,hQ⟩
  let a : PiLp 2 (fun _ : Fin Q => E) := WithLp.toLp 2 (sheets T)
  have ha : forgetLabels a = T := Sym.ext (ofFn_sheets T)
  refine ⟨P, ?_⟩
  change matchingDist T _ ≤ _
  rw [← ha, matchingDist_forgetLabels_replicate, PiLp.dist_eq_of_L2,Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ ∑ _ : Fin Q, (3 * (Q:ℝ) * R)^2 := by
      apply Finset.sum_le_sum
      intro i _
      apply pow_le_pow_left₀ dist_nonneg
      exact (h i ⟨0,hQ⟩).trans (by linarith)
    _ = Q * (3 * (Q:ℝ) * R)^2 := by simp
    _ ≤ (3 * (Q:ℝ)^2 * R)^2 := by
      have h1 : (1:ℝ) ≤ Q := by exact_mod_cast hQ
      nlinarith only [mul_nonneg (sub_nonneg.mpr h1)
        (show 0 ≤ (Q:ℝ)*(3*Q*R)^2 by positivity)]


variable {X : Type*} [PseudoMetricSpace X] {D K : ℝ}

omit [InnerProductSpace ℝ E] in
private theorem cone_sum_dist {k l : ℕ} {A B : Sym E Q} {g g' : Sym E k} {h h' : Sym E l}
    (ha : g.val + h.val = A.val) (hb : g'.val + h'.val = B.val) :
    dist A B ≤ dist g g' + dist h h' := by
  have hs : dist A B ^ 2 ≤ dist g g' ^ 2 + dist h h' ^ 2 :=
    matchingDist_sq_le_add ha hb
  nlinarith [dist_nonneg (x := g) (y := g'), dist_nonneg (x := h) (y := h')]

/-- The conical homotopy has a constant endpoint at time zero and agrees
with the data at time one. The constant is independent of both dimensions.
The construction also works for times larger than one. -/
theorem matching_cone_homotopy (hQ : 0 < Q) (x₀ : X) (hD : ∀ x y : X, dist x y ≤ D)
    (hK : 0 ≤ K) (f : X → Sym E Q)
    (hf : ∀ x y, dist (f x) (f y) ≤ K * dist x y) :
    ∃ F : X → ℝ → Sym E Q, (∀ x, F x 1 = f x) ∧
      ∀ x y (s t : ℝ), 0 ≤ s → dist (F x s) (F y t) ≤
        4 * (Q:ℝ)^2 * K * (s * dist x y + D * |s-t|) := by
  have hd : 0 ≤ D := dist_nonneg.trans (hD x₀ x₀)
  induction Q using Nat.strong_induction_on with
  | ind Q ih =>
    have hosc (x y : X) : matchingDist (f x) (f y) ≤ K * D :=
      (hf x y).trans (mul_le_mul_of_nonneg_left (hD x y) hK)
    by_cases hsmall : ∀ i j, dist (sheets (f x₀) i) (sheets (f x₀) j) ≤ 3 * ((Q:ℝ)-1) * (K*D)
    · obtain ⟨P,hP⟩ := cone_center_bound hQ (f x₀) (by positivity) hsmall
      have h1 : (1:ℝ) ≤ Q := by exact_mod_cast hQ
      have h2 : (1:ℝ) ≤ (Q:ℝ)^2 := by nlinarith
      have hb (y : X) : dist (f y) (Sym.replicate Q P) ≤ 4 * (Q:ℝ)^2 * (K*D) := by
        apply (dist_triangle _ (f x₀) _).trans
        have h₀ : dist (f y) (f x₀) ≤ K*D := hosc y x₀
        nlinarith only [hP, h₀, mul_le_mul_of_nonneg_right h2 (mul_nonneg hK hd)]
      refine ⟨fun x s => radialSheets P s (f x),fun x => radialSheets_one _ _,?_⟩
      intro x y s t hs
      refine (radialSheets_dist _ _ _ _ _).trans ?_
      rw [abs_of_nonneg hs]
      calc
        _ ≤ s * (K * dist x y) + |s-t| * (4 * (Q:ℝ)^2 * (K*D)) :=
          add_le_add (mul_le_mul_of_nonneg_left (hf x y) hs)
            (mul_le_mul_of_nonneg_left (hb y) (abs_nonneg _))
        _ ≤ _ := by
          have h4 : (1:ℝ) ≤ 4 * (Q:ℝ)^2 := by linarith
          linarith only [mul_le_mul_of_nonneg_right h4
            (show 0 ≤ s * (K * dist x y) by positivity)]
    · push Not at hsmall
      obtain ⟨i,j,hij⟩ := hsmall
      obtain ⟨k,l,hk,hl,hkl,g,h,he,_,hle⟩ :=
        lipschitz_decomposition_of_oscillation f x₀ (by positivity) hosc hij
      obtain ⟨G,hG,hGl⟩ := ih k (by omega) hk g fun x y => (hle x y).1.trans (hf x y)
      obtain ⟨H,hH,hHl⟩ := ih l (by omega) hl h fun x y => (hle x y).2.trans (hf x y)
      let F (x : X) (s : ℝ) : Sym E Q :=
        ⟨(G x s).val + (H x s).val, by rw [Multiset.card_add,(G x s).property,
          (H x s).property,hkl]⟩
      have hF (x : X) (s : ℝ) : (G x s).val + (H x s).val = (F x s).val := rfl
      refine ⟨F,fun x => Sym.ext ((hF x 1).symm.trans ?_),?_⟩
      · rw [hG,hH]
        exact he x
      intro x y s t hs
      refine (cone_sum_dist (hF x s) (hF y t)).trans
        ((add_le_add (hGl x y s t hs) (hHl x y s t hs)).trans ?_)
      rw [← add_mul, ← add_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ hK
      rw [← hkl,Nat.cast_add]
      nlinarith [show (0:ℝ) ≤ k*l by positivity]

end LeanGeometry.QValued
