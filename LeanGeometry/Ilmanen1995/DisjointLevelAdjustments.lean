module

public import LeanGeometry.Ilmanen1995.ExcisedSliceBuffers
public import LeanGeometry.Ilmanen1995.SupportedHomotopy
public import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Tactic.Linarith

/-! # Simultaneous adjustments at disjoint levels

Each change of level acts in its own band. On the other bands the original
membership test is constant, so the maps can be composed without changing
the comparisons already made. The buffered outer and inner radial cuts give
such a family, even for an infinite concentration set.

The composition is chosen independently of the membership tests. Thus one
map compares both the open and closed excised slices. When the individual
adjustments admit homotopies supported in their bands, the composition
admits a homotopy supported in the common region.
-/

namespace LeanGeometry.Ilmanen1995

open Function Metric Set
open scoped ContDiff Manifold

variable {P H N : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {J : ModelWithCorners ℝ P H} {V : Set N}

/-- Compose the adjustments before choosing the membership tests. The
result agrees with each adjustment on its own support and transfers any
test which is constant on each of the other supports. The homotopy
conclusion is conditional so that the same construction also applies to
adjustments for which only the fixed-point property is known. -/
private theorem exists_disjoint_gluing {ι : Type*} [Finite ι]
    (D : (N → N) → Set N → Prop) (hid : D id ∅)
    (hmono : ∀ {f A B}, D f A → A ⊆ B → D f B)
    (hcomp : ∀ {f g A B}, Disjoint A B → D f A → D g B → D (g ∘ f) (A ∪ B))
    (A : ι → Set N) (hsub : ∀ i, A i ⊆ V) (hdisj : Pairwise (Disjoint on A))
    (e : ι → Diffeomorph J J N N ∞) (hfix : ∀ i, ∀ x ∉ A i, e i x = x) :
    ∃ Φ : Diffeomorph J J N N ∞,
      (∀ x ∉ ⋃ i, A i, Φ x = x ∧ Φ.symm x = x) ∧
      ((∀ i, D (e i) (A i)) → D Φ V) ∧
      ∀ (i : ι) (X Y : Set N),
        (∀ j, i ≠ j → A j ⊆ X ∨ Disjoint (A j) X) →
        (∀ x ∈ V, e i x ∈ Y ↔ x ∈ X) →
        ∀ x ∈ V, Φ x ∈ Y ↔ x ∈ X := by
  classical
  have hm (i) : MapsTo (e i) (A i) (A i) := by
    intro x hx
    by_contra hn
    have he := (e i).injective (hfix i _ hn)
    exact hn (he.symm ▸ hx)
  let U (s : Finset ι) := ⋃ i ∈ s, A i
  have hpiece (s : Finset ι) : ∃ Φ : Diffeomorph J J N N ∞,
      ((∀ i, D (e i) (A i)) → D Φ (U s)) ∧
      (∀ x, (∀ i ∈ s, x ∉ A i) → Φ x = x) ∧
      ∀ i ∈ s, EqOn Φ (e i) (A i) := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨Diffeomorph.refl J N ∞, fun _ ↦ hmono hid (empty_subset _),
        fun _ _ ↦ rfl, fun i hi ↦ (Finset.notMem_empty i hi).elim⟩
    | @insert i s hi ih =>
      obtain ⟨Ψ, hΨ, hout, hin⟩ := ih
      refine ⟨Ψ.trans (e i), ?_, ?_, ?_⟩
      · intro hh
        have hd : Disjoint (U s) (A i) := by
          refine disjoint_left.mpr fun x hx hxi ↦ ?_
          obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
          exact disjoint_left.mp (hdisj (ne_of_mem_of_not_mem hj hi)) hxj hxi
        refine hmono (hcomp (f := Ψ) (g := e i) hd (hΨ hh) (hh i)) ?_
        rintro x (hx | hx)
        · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
          exact mem_iUnion₂.mpr ⟨j, Finset.mem_insert_of_mem hj, hxj⟩
        · exact mem_iUnion₂.mpr ⟨i, Finset.mem_insert_self _ _, hx⟩
      · intro x hx
        change e i (Ψ x) = x
        rw [hout x (fun j hj ↦ hx j (Finset.mem_insert_of_mem hj))]
        exact hfix i x (hx i (Finset.mem_insert_self _ _))
      · intro j hj x hx
        change e i (Ψ x) = e j x
        rcases Finset.mem_insert.mp hj with rfl | hj
        · rw [hout x (fun k hk ↦
            disjoint_left.mp (hdisj (ne_of_mem_of_not_mem hk hi)).symm hx)]
        · rw [hin j hj hx]
          exact hfix i _
            (disjoint_left.mp (hdisj (ne_of_mem_of_not_mem hj hi)) (hm j hx))
  let _ := Fintype.ofFinite ι
  obtain ⟨Φ, hΦ, hout, hin⟩ := hpiece Finset.univ
  have ho (x) (hx : x ∉ ⋃ i, A i) : Φ x = x :=
    hout x fun i _ h ↦ hx (mem_iUnion.mpr ⟨i, h⟩)
  refine ⟨Φ, fun x hx ↦ ⟨ho x hx, (congrArg Φ.symm (ho x hx)).symm.trans
    (Φ.symm_apply_apply _)⟩, ?_, ?_⟩
  · intro hh
    exact hmono (hΦ hh) (iUnion₂_subset fun i _ ↦ hsub i)
  intro i X Y hconst hmatch x hx
  by_cases ha : x ∈ ⋃ j, A j
  · obtain ⟨j, hj⟩ := mem_iUnion.mp ha
    rw [hin j (Finset.mem_univ _) hj]
    by_cases hij : i = j
    · subst j
      exact hmatch x hx
    have hy := hm j hj
    have hxy := hmatch _ (hsub j hy)
    rw [hfix i _ (disjoint_left.mp (hdisj hij).symm hy)] at hxy
    refine hxy.trans ?_
    rcases hconst j hij with h | h
    · exact iff_of_true (h hy) (h hj)
    · exact iff_of_false (disjoint_left.mp h hy) (disjoint_left.mp h hj)
  · rw [ho x ha, ← hmatch x hx, hfix i _ (fun h ↦ ha (mem_iUnion.mpr ⟨i, h⟩))]

/-- Combine finitely many disjointly supported changes of sets on a common
region. Only the original sets are required to be constant on the other
supports. No hypothesis on the target sets outside the region is needed. -/
public theorem exists_diffeomorph_matching_disjoint_sets {ι : Type*} [Finite ι]
    (A X Y : ι → Set N) (hsub : ∀ i, A i ⊆ V) (hdisj : Pairwise (Disjoint on A))
    (hconst : ∀ i j, i ≠ j → A j ⊆ X i ∨ Disjoint (A j) (X i))
    (e : ι → Diffeomorph J J N N ∞) (hfix : ∀ i, ∀ x ∉ A i, e i x = x)
    (hmatch : ∀ i, ∀ x ∈ V, e i x ∈ Y i ↔ x ∈ X i) :
    ∃ Φ : Diffeomorph J J N N ∞,
      (∀ x ∉ ⋃ i, A i, Φ x = x ∧ Φ.symm x = x) ∧
      ∀ i, ∀ x ∈ V, Φ x ∈ Y i ↔ x ∈ X i := by
  obtain ⟨Φ, hΦ, _, htransfer⟩ := exists_disjoint_gluing
    (fun _ _ ↦ True) trivial (fun _ _ ↦ trivial) (fun _ _ _ ↦ trivial) A hsub hdisj e hfix
  exact ⟨Φ, hΦ, fun i ↦ htransfer i (X i) (Y i) (hconst i) (hmatch i)⟩

variable {E : Type*} [NormedAddCommGroup E] {Q Z : Set E} {cap r : E → ℝ} {a b δ R : ℝ}

/-- Glue the outer adjustment and the finitely many inner adjustments.
The resulting map transfers any outer test between the open and closed
outer balls, and any inner exclusions contained in the corresponding
closed balls, provided the individual adjustments match these tests.

In particular the same gluing can be tested first on the open excised
slice and then on the closed excised slice. -/
private theorem exists_buffered_gluing
    (h : ExcisedSliceBuffer Q cap Z a b δ)
    (D : (N → N) → Set N → Prop) (hid : D id ∅)
    (hmono : ∀ {f A B}, D f A → A ⊆ B → D f B)
    (hcomp : ∀ {f g A B}, Disjoint A B → D f A → D g B → D (g ∘ f) (A ∪ B))
    (hR : R ∈ Ioo a b) (hr : ∀ q ∈ Q, r q ∈ Ioo (δ / 2) δ)
    (G F : N → E)
    (houterV : ∀ x, dist (G x) 0 ∈ Ioo a b → x ∈ V)
    (hinnerV : ∀ q ∈ Z, ∀ x, dist (G x) q ∈ Ioo (δ / 2) δ → x ∈ V)
    (e₀ : Diffeomorph J J N N ∞) (e₁ : Z → Diffeomorph J J N N ∞)
    (hfix₀ : ∀ x, dist (G x) 0 ∉ Ioo a b → e₀ x = x)
    (hfix₁ : ∀ q : Z, ∀ x, dist (G x) q.val ∉ Ioo (δ / 2) δ → e₁ q x = x) :
    ∃ Φ : Diffeomorph J J N N ∞,
      (∀ x, dist (G x) 0 ∉ Ioo a b → (∀ q ∈ Z, dist (G x) q ∉ Ioo (δ / 2) δ) →
        Φ x = x ∧ Φ.symm x = x) ∧
      (D e₀ {x | dist (G x) 0 ∈ Ioo a b} →
        (∀ q : Z, D (e₁ q)
          {x | dist (G x) q.val ∈ Ioo (δ / 2) δ}) →
        D Φ V) ∧
      ∀ (K : Set E) (U : E → Set E),
        ball 0 R ⊆ K → K ⊆ closedBall 0 R →
        (∀ q ∈ Q, U q ⊆ closedBall q (r q)) →
        (∀ x ∈ V, F (e₀ x) ∈ K ↔ G x ∈ K) →
        (∀ q : Z, ∀ x ∈ V, F (e₁ q x) ∉ U q.val ↔ G x ∉ U q.val) →
        (∀ x ∈ V, F (Φ x) ∈ K ↔ G x ∈ K) ∧
        (∀ q ∈ Z, ∀ x ∈ V, F (Φ x) ∉ U q ↔ G x ∉ U q) ∧
        ∀ x ∈ V, F (Φ x) ∈ K \ (⋃ q ∈ Q, U q) ↔
          G x ∈ K \ (⋃ q ∈ Q, U q) := by
  let _ := h.finite.fintype
  let A : Option Z → Set N := fun i ↦ i.elim {x | dist (G x) 0 ∈ Ioo a b}
    (fun q ↦ {x | dist (G x) q.val ∈ Ioo (δ / 2) δ})
  let e : Option Z → Diffeomorph J J N N ∞ := fun i ↦ i.elim e₀ e₁
  have hsub : ∀ i, A i ⊆ V := by
    rintro (_ | q) x hx
    · exact houterV x hx
    · exact hinnerV q.val q.property x hx
  have h4 : δ ≤ 4 * δ := by linarith only [h.width_pos]
  have hA (q : Z) {x : N} (hx : x ∈ A (some q)) :
      G x ∈ closedBall q.val (4 * δ) :=
    mem_closedBall.mpr (hx.2.le.trans h4)
  have hsep (q : Z) : Disjoint (A none) (A (some q)) :=
    disjoint_left.mpr fun _ hx hy ↦
      hx.1.not_ge (mem_ball.mp (h.inside q.val q.property (hA q hy))).le
  have hd (p q : Z) (hpq : p ≠ q) :
      Disjoint (closedBall p.val (4 * δ)) (closedBall q.val (4 * δ)) :=
    h.disjoint p.property q.property (fun he ↦ hpq (Subtype.ext he))
  have hdisj : Pairwise (Disjoint on A) := by
    rintro (_ | p) (_ | q) hne
    · exact (hne rfl).elim
    · exact hsep q
    · exact (hsep p).symm
    · exact disjoint_left.mpr fun _ hx hy ↦
        disjoint_left.mp (hd p q (fun he ↦ hne (congrArg some he))) (hA p hx) (hA q hy)
  have hfix : ∀ i, ∀ x ∉ A i, e i x = x := by
    rintro (_ | q)
    · exact hfix₀
    · exact hfix₁ q
  obtain ⟨Φ, hfix', hhom, htransfer⟩ := exists_disjoint_gluing D hid hmono hcomp A hsub hdisj e hfix
  refine ⟨Φ, ?_, ?_, ?_⟩
  · intro x h₁ h₂
    apply hfix'
    intro hx
    obtain ⟨i, hai⟩ := mem_iUnion.mp hx
    cases i with
    | none => exact h₁ hai
    | some q => exact h₂ q.val q.property hai
  · intro hh₀ hh₁
    apply hhom
    rintro (_ | q)
    · exact hh₀
    · exact hh₁ q
  · intro K U hK₁ hK₂ hU ho hi
    have hsmall (q) (hq : q ∈ Q) : U q ⊆ closedBall q (4 * δ) :=
      (hU q hq).trans (closedBall_subset_closedBall ((hr q hq).2.le.trans h4))
    have hout : ∀ x ∈ V, F (Φ x) ∈ K ↔ G x ∈ K := by
      refine htransfer none (G ⁻¹' K) (F ⁻¹' K) ?_ ho
      rintro (_ | q) hne
      · exact (hne rfl).elim
      · left
        exact fun _ hx ↦ hK₁ (ball_subset_ball hR.1.le
          (h.inside q.val q.property (hA q hx)))
    have hin : ∀ p ∈ Z, ∀ x ∈ V, F (Φ x) ∉ U p ↔ G x ∉ U p := by
      intro p hp
      let z : Z := ⟨p, hp⟩
      refine htransfer (some z) (G ⁻¹' (U p)ᶜ) (F ⁻¹' (U p)ᶜ) ?_ (hi z)
      rintro (_ | q) hne <;> left
      · intro x hx hxp
        exact hx.1.not_ge (mem_ball.mp (h.inside p hp
          (hsmall p (h.subset hp) hxp))).le
      · intro x hx hxp
        exact disjoint_left.mp (hd z q (fun he ↦ hne (congrArg some he)))
          (hsmall p (h.subset hp) hxp) (hA q hx)
    refine ⟨hout, hin, ?_⟩
    intro x hx
    rw [h.sdiff_biUnion (hK₂.trans (closedBall_subset_closedBall hR.2.le)) hsmall]
    simp only [mem_sdiff, mem_iUnion, not_exists]
    exact and_congr (hout x hx) (forall_congr' fun q ↦ forall_congr' fun hq ↦ hin q hq x hx)

/-- Simultaneously adjust the outer ball and every inner excision. Only the
finitely many centers in `Z` require an adjustment, but the final comparison
uses the original union over all of `Q` for both maps. -/
public theorem ExcisedSliceBuffer.exists_diffeomorph_matching_excisedSlice
    (h : ExcisedSliceBuffer Q cap Z a b δ)
    (hR : R ∈ Ioo a b) (hr : ∀ q ∈ Q, r q ∈ Ioo (δ / 2) δ)
    (G F : N → E)
    (houterV : ∀ x, dist (G x) 0 ∈ Ioo a b → x ∈ V)
    (hinnerV : ∀ q ∈ Z, ∀ x, dist (G x) q ∈ Ioo (δ / 2) δ → x ∈ V)
    (houter : ∃ e : Diffeomorph J J N N ∞,
      (∀ x, dist (G x) 0 ∉ Ioo a b → e x = x) ∧
      ∀ x ∈ V, F (e x) ∈ ball 0 R ↔ G x ∈ ball 0 R)
    (hinner : ∀ q ∈ Z, ∃ e : Diffeomorph J J N N ∞,
      (∀ x, dist (G x) q ∉ Ioo (δ / 2) δ → e x = x) ∧
      ∀ x ∈ V, F (e x) ∉ closedBall q (r q) ↔ G x ∉ closedBall q (r q)) :
    ∃ Φ : Diffeomorph J J N N ∞,
      (∀ x, dist (G x) 0 ∉ Ioo a b → (∀ q ∈ Z, dist (G x) q ∉ Ioo (δ / 2) δ) →
        Φ x = x ∧ Φ.symm x = x) ∧
      (∀ x ∈ V, F (Φ x) ∈ ball 0 R ↔ G x ∈ ball 0 R) ∧
      (∀ q ∈ Z, ∀ x ∈ V, F (Φ x) ∉ closedBall q (r q) ↔ G x ∉ closedBall q (r q)) ∧
      ∀ x ∈ V, F (Φ x) ∈ ball 0 R \ (⋃ q ∈ Q, closedBall q (r q)) ↔
        G x ∈ ball 0 R \ (⋃ q ∈ Q, closedBall q (r q)) := by
  obtain ⟨e₀, hfix₀, ho⟩ := houter
  choose e₁ hfix₁ hi using fun q : Z ↦ hinner q.val q.property
  obtain ⟨Φ, hfix, _, hmatch⟩ :=
    exists_buffered_gluing h (fun _ _ ↦ True) trivial (fun _ _ ↦ trivial) (fun _ _ _ ↦ trivial)
      hR hr G F houterV hinnerV e₀ e₁ hfix₀ hfix₁
  exact ⟨Φ, hfix, hmatch (ball 0 R) (fun q ↦ closedBall q (r q))
    (fun _ hx ↦ hx) ball_subset_closedBall (fun _ _ _ hx ↦ hx) ho hi⟩

/-- Disjointly supported adjustments transfer any property stable under
enlarging the support and composing on disjoint sets. In particular the
same bound on track diameters can be kept across all excisions. -/
public theorem ExcisedSliceBuffer.exists_excisedSlice_of_disjoint
    (h : ExcisedSliceBuffer Q cap Z a b δ)
    (D : (N → N) → Set N → Prop) (hid : D id ∅)
    (hmono : ∀ {f A B}, D f A → A ⊆ B → D f B)
    (hcomp : ∀ {f g A B}, Disjoint A B → D f A → D g B → D (g ∘ f) (A ∪ B))
    (hR : R ∈ Ioo a b) (hr : ∀ q ∈ Q, r q ∈ Ioo (δ / 2) δ)
    (G F : N → E)
    (houterV : ∀ x, dist (G x) 0 ∈ Ioo a b → x ∈ V)
    (hinnerV : ∀ q ∈ Z, ∀ x, dist (G x) q ∈ Ioo (δ / 2) δ → x ∈ V)
    (houter : ∃ e : Diffeomorph J J N N ∞,
      (∀ x, dist (G x) 0 ∉ Ioo a b → e x = x) ∧
      D e {x | dist (G x) 0 ∈ Ioo a b} ∧
      (∀ x ∈ V, F (e x) ∈ ball 0 R ↔ G x ∈ ball 0 R) ∧
      ∀ x ∈ V, F (e x) ∈ closedBall 0 R ↔ G x ∈ closedBall 0 R)
    (hinner : ∀ q ∈ Z, ∃ e : Diffeomorph J J N N ∞,
      (∀ x, dist (G x) q ∉ Ioo (δ / 2) δ → e x = x) ∧
      D e {x | dist (G x) q ∈ Ioo (δ / 2) δ} ∧
      (∀ x ∈ V, F (e x) ∈ ball q (r q) ↔ G x ∈ ball q (r q)) ∧
      ∀ x ∈ V, F (e x) ∈ closedBall q (r q) ↔ G x ∈ closedBall q (r q)) :
    ∃ Φ : Diffeomorph J J N N ∞,
      (∀ x, dist (G x) 0 ∉ Ioo a b → (∀ q ∈ Z, dist (G x) q ∉ Ioo (δ / 2) δ) →
        Φ x = x ∧ Φ.symm x = x) ∧
      D Φ V ∧
      (∀ x ∈ V, F (Φ x) ∈ ball 0 R ↔ G x ∈ ball 0 R) ∧
      (∀ q ∈ Z, ∀ x ∈ V, F (Φ x) ∉ closedBall q (r q) ↔ G x ∉ closedBall q (r q)) ∧
      (∀ x ∈ V, F (Φ x) ∈ ball 0 R \ (⋃ q ∈ Q, closedBall q (r q)) ↔
        G x ∈ ball 0 R \ (⋃ q ∈ Q, closedBall q (r q))) ∧
      ∀ x ∈ V, F (Φ x) ∈ closedBall 0 R \ (⋃ q ∈ Q, ball q (r q)) ↔
        G x ∈ closedBall 0 R \ (⋃ q ∈ Q, ball q (r q)) := by
  obtain ⟨e₀, hfix₀, hh₀, hoBall, hoClosed⟩ := houter
  choose e₁ hfix₁ hh₁ hiBall hiClosed using fun q : Z ↦ hinner q.val q.property
  obtain ⟨Φ, hfix, hhom, hmatch⟩ :=
    exists_buffered_gluing h D hid hmono hcomp hR hr G F houterV hinnerV e₀ e₁ hfix₀ hfix₁
  obtain ⟨ho, hi, hopen⟩ :=
    hmatch (ball 0 R) (fun q ↦ closedBall q (r q))
      (fun _ hx ↦ hx) ball_subset_closedBall (fun _ _ _ hx ↦ hx)
      hoBall (fun q x hx ↦ not_congr (hiClosed q x hx))
  obtain ⟨_, _, hclosed⟩ :=
    hmatch (closedBall 0 R) (fun q ↦ ball q (r q))
      ball_subset_closedBall (fun _ hx ↦ hx) (fun _ _ ↦ ball_subset_closedBall)
      hoClosed (fun q x hx ↦ not_congr (hiBall q x hx))
  exact ⟨Φ, hfix, hhom hh₀ hh₁, ho, hi, hopen, hclosed⟩

/-- Simultaneously compare the open and closed excised slices using one
diffeomorphism homotopic to the identity through maps supported in `V`.

Each individual adjustment is supported in its own radial band and matches
both strict and non-strict radial membership. The open cut removes closed
inner balls, while the closed cut removes open inner balls. Both comparisons
retain the original union over all of `Q`, not just the finite family `Z`.

This supplies the disjoint-band gluing for the additional homotopy in
Ilmanen (1995), p. 25; construction of the individual adjustments is a
separate input. -/
public theorem ExcisedSliceBuffer.exists_supported_excisedSlice
    (h : ExcisedSliceBuffer Q cap Z a b δ)
    (hR : R ∈ Ioo a b) (hr : ∀ q ∈ Q, r q ∈ Ioo (δ / 2) δ)
    (G F : N → E)
    (houterV : ∀ x, dist (G x) 0 ∈ Ioo a b → x ∈ V)
    (hinnerV : ∀ q ∈ Z, ∀ x, dist (G x) q ∈ Ioo (δ / 2) δ → x ∈ V)
    (houter : ∃ e : Diffeomorph J J N N ∞,
      (∀ x, dist (G x) 0 ∉ Ioo a b → e x = x) ∧
      HasSupportedHomotopy e {x | dist (G x) 0 ∈ Ioo a b} ∧
      (∀ x ∈ V, F (e x) ∈ ball 0 R ↔ G x ∈ ball 0 R) ∧
      ∀ x ∈ V, F (e x) ∈ closedBall 0 R ↔ G x ∈ closedBall 0 R)
    (hinner : ∀ q ∈ Z, ∃ e : Diffeomorph J J N N ∞,
      (∀ x, dist (G x) q ∉ Ioo (δ / 2) δ → e x = x) ∧
      HasSupportedHomotopy e {x | dist (G x) q ∈ Ioo (δ / 2) δ} ∧
      (∀ x ∈ V, F (e x) ∈ ball q (r q) ↔ G x ∈ ball q (r q)) ∧
      ∀ x ∈ V, F (e x) ∈ closedBall q (r q) ↔ G x ∈ closedBall q (r q)) :
    ∃ Φ : Diffeomorph J J N N ∞,
      (∀ x, dist (G x) 0 ∉ Ioo a b → (∀ q ∈ Z, dist (G x) q ∉ Ioo (δ / 2) δ) →
        Φ x = x ∧ Φ.symm x = x) ∧
      HasSupportedHomotopy Φ V ∧
      (∀ x ∈ V, F (Φ x) ∈ ball 0 R ↔ G x ∈ ball 0 R) ∧
      (∀ q ∈ Z, ∀ x ∈ V, F (Φ x) ∉ closedBall q (r q) ↔ G x ∉ closedBall q (r q)) ∧
      (∀ x ∈ V, F (Φ x) ∈ ball 0 R \ (⋃ q ∈ Q, closedBall q (r q)) ↔
        G x ∈ ball 0 R \ (⋃ q ∈ Q, closedBall q (r q))) ∧
      ∀ x ∈ V, F (Φ x) ∈ closedBall 0 R \ (⋃ q ∈ Q, ball q (r q)) ↔
        G x ∈ closedBall 0 R \ (⋃ q ∈ Q, ball q (r q)) :=
  h.exists_excisedSlice_of_disjoint HasSupportedHomotopy (HasSupportedHomotopy.id ∅)
    (fun hf hsub ↦ hf.mono hsub)
    (fun _ hf hg ↦ (hg.mono subset_union_right).comp (hf.mono subset_union_left))
    hR hr G F houterV hinnerV houter hinner

end LeanGeometry.Ilmanen1995
