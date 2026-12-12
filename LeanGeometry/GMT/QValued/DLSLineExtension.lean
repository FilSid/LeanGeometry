module

public import LeanGeometry.GMT.QValued.MatchingTopology
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic.Linarith

/-! # Sharp Lipschitz extension from a subset of the real line

De Lellis–Spadaro, arXiv:0803.0060v4, Theorem 1.7, p. 12, source dimension one.
On closed subsets of the line, optimal matching across each gap gives a
Lipschitz extension with constant one for any real normed space target.
The Euclidean version for arbitrary subsets with (1.8) is in
`DLSBoundedExtension` as `matching_line_lipschitz_extension`.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open Set Metric
open scoped NNReal
attribute [local instance] matchingMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : ℕ}

/-- Match two configurations optimally, then interpolate the ordered pair
affinely. This produces a path on the whole line with the prescribed bound. -/
theorem matching_interpolate_pair {a b : ℝ} {s t : Sym E Q} {K : ℝ≥0}
    (hd : dist s t ≤ K * dist a b) :
    ∃ γ : ℝ → Sym E Q, LipschitzWith K γ ∧ γ a = s ∧ γ b = t := by
  by_cases hab : a = b
  · rw [hab,dist_self,mul_zero] at hd
    exact ⟨fun _ => s,LipschitzWith.const' s,rfl,dist_le_zero.mp hd⟩
  obtain ⟨p,hp⟩ := matchingDist_attained s t
  let A : PiLp 2 (fun _ : Fin Q => E) := WithLp.toLp 2 (sheets s)
  let B : PiLp 2 (fun _ : Fin Q => E) := WithLp.toLp 2 (sheets t ∘ p)
  have hA : forgetLabels A = s := Subtype.ext (ofFn_sheets s)
  have hB : forgetLabels B = t :=
    Subtype.ext ((Multiset.coe_eq_coe.mpr (p.ofFn_comp_perm _)).trans (ofFn_sheets t))
  have hAB : dist A B ≤ K * dist a b := by
    have he : dist s t = dist A B := hp.trans (pairingCost_eq _ _).symm
    exact he ▸ hd
  let l := fun x : ℝ => AffineMap.lineMap A B ((x-a)/(b-a))
  have hl : LipschitzWith K l := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hscale : dist ((x-a)/(b-a)) ((y-a)/(b-a)) = dist x y / dist a b := by
      rw [Real.dist_eq,← sub_div,sub_sub_sub_cancel_right,abs_div,abs_sub_comm b a,
        Real.dist_eq,Real.dist_eq]
    dsimp only [l]
    rw [dist_lineMap_lineMap,hscale]
    calc
      _ ≤ (dist x y / dist a b) * (K * dist a b) :=
        mul_le_mul_of_nonneg_left hAB (div_nonneg dist_nonneg dist_nonneg)
      _ = K * dist x y := by
        rw [mul_comm (K : ℝ),← mul_assoc,div_mul_cancel₀ _ (dist_ne_zero.mpr hab),mul_comm]
  refine ⟨forgetLabels ∘ l,by simpa only [one_mul] using forgetLabels_lipschitz.comp hl,?_,?_⟩
  · simpa [l] using hA
  · dsimp only [Function.comp_apply,l]
    rw [div_self (sub_ne_zero.mpr (Ne.symm hab)),AffineMap.lineMap_apply_one,hB]

private theorem interval_triangle {Y : Type*} [PseudoMetricSpace Y] {a b c : ℝ}
    {u v w : Y} {K : ℝ≥0} (hab : a ≤ b) (hbc : b ≤ c)
    (h₁ : dist u v ≤ K * dist a b) (h₂ : dist v w ≤ K * dist b c) :
    dist u w ≤ K * dist a c := by
  have he : dist a b + dist b c = dist a c := by
    rw [Real.dist_eq,Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hab),
      abs_of_nonpos (sub_nonpos.mpr hbc),abs_of_nonpos (sub_nonpos.mpr (hab.trans hbc))]
    linarith
  rw [← he,mul_add]
  exact (dist_triangle u v w).trans (add_le_add h₁ h₂)

/-- On a closed subset of the line each complementary gap has at most two
finite endpoints. Choose the same interpolant for all points in a gap. -/
theorem matching_extend_closed_line {B : Set ℝ} (hB : IsClosed B)
    {f : ℝ → Sym E Q} {K : ℝ≥0} (hf : LipschitzOnWith K f B) :
    ∃ g : ℝ → Sym E Q, LipschitzWith K g ∧ EqOn f g B := by
  classical
  have paths (L U : Set ℝ) : ∃ γ : ℝ → Sym E Q, LipschitzWith K γ ∧
      (∀ a ∈ B, IsGreatest L a → γ a = f a) ∧ (∀ b ∈ B, IsLeast U b → γ b = f b) := by
    by_cases hL : ∃ a ∈ B, IsGreatest L a
    · obtain ⟨a,ha,hmax⟩ := hL
      by_cases hU : ∃ b ∈ B, IsLeast U b
      · obtain ⟨b,hb,hmin⟩ := hU
        obtain ⟨γ,hγ,h₁,h₂⟩ := matching_interpolate_pair (hf.dist_le_mul a ha b hb)
        exact ⟨γ,hγ,fun x _ hx => hx.unique hmax ▸ h₁,fun y _ hy => hy.unique hmin ▸ h₂⟩
      · exact ⟨fun _ => f a,LipschitzWith.const' _,fun x _ hx => congrArg f (hmax.unique hx),
          fun y hy h => (hU ⟨y,hy,h⟩).elim⟩
    · by_cases hU : ∃ b ∈ B, IsLeast U b
      · obtain ⟨b,_,hmin⟩ := hU
        exact ⟨fun _ => f b,LipschitzWith.const' _,fun x hx h => (hL ⟨x,hx,h⟩).elim,
          fun y _ hy => congrArg f (hmin.unique hy)⟩
      · exact ⟨fun _ => f 0,LipschitzWith.const' _,fun x hx h => (hL ⟨x,hx,h⟩).elim,
          fun y hy h => (hU ⟨y,hy,h⟩).elim⟩
  choose γ hγ hleft hright using paths
  let L (x : ℝ) := B ∩ Iic x
  let U (x : ℝ) := B ∩ Ici x
  let g (x : ℝ) := γ (L x) (U x) x
  have hdata (x z : ℝ) (hz : z ∈ B) : dist (g x) (f z) ≤ K * dist x z := by
    rcases le_total x z with hxz | hzx
    · have hu : IsLeast (U x) (sInf (U x)) :=
        (hB.inter isClosed_Ici).isLeast_csInf ⟨z,hz,hxz⟩ ⟨x,fun _ h => h.2⟩
      have hl := (hγ (L x) (U x)).dist_le_mul x (sInf (U x))
      rw [hright _ _ _ hu.1.1 hu] at hl
      exact interval_triangle hu.1.2 (hu.2 ⟨hz,hxz⟩) hl (hf.dist_le_mul _ hu.1.1 _ hz)
    · have hl : IsGreatest (L x) (sSup (L x)) :=
        (hB.inter isClosed_Iic).isGreatest_csSup ⟨z,hz,hzx⟩ ⟨x,fun _ h => h.2⟩
      have hr := (hγ (L x) (U x)).dist_le_mul (sSup (L x)) x
      rw [hleft _ _ _ hl.1.1 hl] at hr
      rw [dist_comm,dist_comm x z]
      exact interval_triangle (hl.2 ⟨hz,hzx⟩) hl.1.2 (hf.dist_le_mul _ hz _ hl.1.1) hr
  refine ⟨g,?_,fun x hx => ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    wlog hxy : x ≤ y generalizing x y
    · rw [dist_comm,dist_comm x y]
      exact this y x (le_of_not_ge hxy)
    by_cases h : ∃ z ∈ B, x ≤ z ∧ z ≤ y
    · obtain ⟨z,hz,hxz,hzy⟩ := h
      have hy := hdata y z hz
      rw [dist_comm,dist_comm y z] at hy
      exact interval_triangle hxz hzy (hdata x z hz) hy
    · have heL : L x = L y := by
        ext z
        exact ⟨fun hz => ⟨hz.1,le_trans hz.2 hxy⟩,
          fun hz => ⟨hz.1,le_of_not_ge fun hzx => h ⟨z,hz.1,hzx,hz.2⟩⟩⟩
      have heU : U x = U y := by
        ext z
        exact ⟨fun hz => ⟨hz.1,le_of_not_ge fun hzy => h ⟨z,hz.1,hz.2,hzy⟩⟩,
          fun hz => ⟨hz.1,le_trans hxy hz.2⟩⟩
      dsimp only [g]
      rw [heL,heU]
      exact (hγ _ _).dist_le_mul x y
  · have h := hdata x x hx
    rw [dist_self,mul_zero] at h
    exact (dist_le_zero.mp h).symm

end LeanGeometry.QValued
