module

public import LeanGeometry.GMT.QValued.DLSDecompositionRadius
public import LeanGeometry.GMT.QValued.DLSLipschitz
public import LeanGeometry.GMT.QValued.HirschRetraction
import Mathlib.Tactic.Linarith

/-! # Orthogonal splitting in a separated matching ball

De Lellis–Spadaro, *Q-valued functions revisited*, arXiv:0803.0060v4,
§3.2.2, p. 37, geometric step of the proof of Proposition 3.6.
We isolate one entire multiplicity cluster of the center. All optimal matchings
respect this partition, including matchings of two different points of the ball.
Composing with the corrected retraction makes the two factors globally defined.

The results are metric. Passage from a trace bound to an interior bound and
Dirichlet minimality of each component are separate analytic steps.
-/

public section
noncomputable section
namespace LeanGeometry.QValued

variable {E X : Type*} {Q : ℕ} [NormedAddCommGroup E]

/-- Any family in the closed ball of radius r around a center with at least two
support points and separation greater than 4r splits isometrically. The two
families stay more than 2r apart even at different arguments. -/
theorem dls_small_ball_splitting (S : Sym E Q) {r : ℝ} (hr : 0 ≤ r)
    (hgap : 4*r < hirschSeparation S) (f : X → Sym E Q)
    (hf : ∀ x, matchingDist (f x) S ≤ r) :
    ∃ K L : ℕ, 0 < K ∧ 0 < L ∧ K + L = Q ∧
      ∃ g : X → Sym E K, ∃ h : X → Sym E L,
        (∀ x, (g x).val + (h x).val = (f x).val) ∧
        (∀ x y, ∀ v ∈ g x, ∀ w ∈ h y, 2*r < dist v w) ∧
        ∀ x y, matchingDist (f x) (f y) ^ 2 =
          matchingDist (g x) (g y) ^ 2 + matchingDist (h x) (h y) ^ 2 := by
  classical
  obtain ⟨a,ha,b,hb,hab⟩ := (hirschSeparation_pos_iff S).mp (by linarith)
  obtain ⟨i,hi⟩ := (sheets_range S a).mp ha
  obtain ⟨j,hj⟩ := (sheets_range S b).mp hb
  let s := Finset.univ.filter (fun k => sheets S k = a)
  have hs : s.Nonempty := ⟨i, by simp [s,hi]⟩
  have hcs : sᶜ.Nonempty := ⟨j, by simp [s,hj,hab.symm]⟩
  have href (x) : matchingDist S (f x) ≤ r := (matchingDist_comm _ _).trans_le (hf x)
  have hdiam (x y) : matchingDist (f x) (f y) ≤ 2*r := by
    apply (matchingDist_triangle _ S _).trans
    linarith [hf x, href y]
  apply matching_split_of_partition f S href hdiam s hs hcs
  intro k hk l hl
  rw [(Finset.mem_filter.mp hk).2]
  have hne : a ≠ sheets S l := fun he =>
    hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.symm⟩)
  have hlS := (sheets_range S _).mpr ⟨l,rfl⟩
  linarith [hirschSeparation_le_dist ha hlS hne]

/-- Geometric part of DLS Proposition 3.6 for a noncollapsed center. The component
maps are defined on all configurations, are jointly nonexpanding in the product
metric, and reconstruct the input on the ball of radius α(Q) d(T). -/
theorem dls_decomposition_maps [InnerProductSpace ℝ E] (T : Sym E Q)
    (hfinite : dlsSeparation T < ⊤) :
    ∃ K L : ℕ, 0 < K ∧ 0 < L ∧ K + L = Q ∧
      ∃ (g : Sym E Q → Sym E K) (h : Sym E Q → Sym E L) (δ : ℝ), 0 < δ ∧
        (∀ A B, ∀ v ∈ g A, ∀ w ∈ h B, δ < dist v w) ∧
        (∀ A, matchingDist A T ≤ dlsDecompositionConstant Q * Metric.diam {x | x ∈ T} →
          (g A).val + (h A).val = A.val) ∧
        ∀ A B, matchingDist (g A) (g B) ^ 2 + matchingDist (h A) (h B) ^ 2 ≤
          matchingDist A B ^ 2 := by
  obtain ⟨S,r,hr,hgap,hball⟩ := dls_decomposition_radius T hfinite
  obtain ⟨θ,hbound,hfix,hshort,_⟩ := dls_lemma_3_7_corrected hr.le S
    (fun _ ha _ hb hne => hgap.trans_le (hirschSeparation_le_dist ha hb hne))
  obtain ⟨K,L,hK,hL,hcard,g,h,hval,hsep,hsq⟩ :=
    dls_small_ball_splitting S hr.le hgap θ hbound
  refine ⟨K,L,hK,hL,hcard,g,h,2*r,by linarith,hsep,?_,?_⟩
  · intro A hA
    rw [hval, hfix A (hball A hA)]
  intro A B
  rw [← hsq]
  let := matchingMetric Q E
  exact pow_le_pow_left₀ (show 0 ≤ dist (θ A) (θ B) from dist_nonneg) (hshort A B) 2

end LeanGeometry.QValued
