module

public import LeanGeometry.Ilmanen1995.MaterialPrefixBoundaryOpenOccurrences
public import LeanGeometry.Ilmanen1995.MaterialBoundaryOpenEdgeCatalog
import all LeanGeometry.Ilmanen1995.MaterialBoundaryOpenEdgeCatalog

/-! # The old shores and both subdivided sides of one new cut -/

namespace LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily

open Function Set

variable {M J : Type*} [TopologicalSpace M] {U : Set M}
  (F : MaterialFaceSlitFamily U) (f : ConnectedComponents ↥U) (α : J → ℝ → M)
  {n : J ⊕ F.Cut → ℕ} (p : ∀ i, Fin (n i + 1) → ℝ)

local notation "Edge" => Σ i : J ⊕ F.Cut, Fin (n i)
local notation "Shore" => F.RefinedBoundaryOpenShore α p f
local notation "Ret[" k "]" => F.RetainedBoundaryShore (fun _ ↦ k) (fun s : Shore ↦ Sigma.fst s)

/-- A physical edge survives a constant-depth restriction precisely when its
parent is original or its cut index is below that depth. -/
public theorem range_retainedEdge_iff (k : ℕ) (e : Edge) :
    e ∈ range (MaterialIntervalSubdivision.retainedEdge
      (F.prefixArcEmbedding (ι := J) (fun _ ↦ k)) n) ↔
      match e.1 with
      | Sum.inl _ => True
      | Sum.inr d => d.2.val < k := by
  rcases e with ⟨i,l⟩
  cases i with
  | inl i =>
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨⟨Sum.inl i,l⟩, rfl⟩⟩
  | inr d =>
    constructor
    · rintro ⟨⟨i,t⟩, hi⟩
      cases i with
      | inl i =>
        exact (Sum.inl_ne_inr (congrArg Sigma.fst hi)).elim
      | inr c =>
        have hc : c.val = d := Sum.inr.inj (congrArg Sigma.fst hi)
        change d.2.val < k
        exact hc ▸ c.property
    · intro hd
      exact ⟨⟨Sum.inr ⟨d,hd⟩,l⟩, rfl⟩

/-- Inserting the next cut retains each previous shore with its original label. -/
@[expose] public def retainedBoundaryShoreStepEmbedding (k : ℕ) : Ret[k] ↪ Ret[k + 1] where
  toFun s := ⟨s.val, by
    have h := (F.range_retainedEdge_iff k s.val.1).mp s.property
    apply (F.range_retainedEdge_iff (k+1) s.val.1).mpr
    cases hx : s.val.1.1 with
    | inl i => trivial
    | inr d =>
      rw [hx] at h
      exact Nat.lt_trans (show d.2.val < k from h) (Nat.lt_succ_self k)⟩
  inj' _ _ h := Subtype.ext (congrArg (fun s : Ret[k + 1] ↦ s.val) h)

set_option quotPrecheck false in
local notation "Child" k => Fin (n (Sum.inr ⟨f,k⟩))

/-- Both labelled shores of every child of the newly inserted cut. -/
@[expose] public def newSlitRetainedBoundaryShore (k : Fin (F.cuts f).length)
    (b : Bool) (j : Child k) : Ret[k.val + 1] :=
  ⟨⟨⟨Sum.inr ⟨f,k⟩,j⟩, (F.refinedOpenShoreLabelSlitEquiv α p f k j).symm b⟩,
    (F.range_retainedEdge_iff (k.val+1) _).mpr (Nat.lt_succ_self _)⟩

/-- The native labels after one cut are exactly the old labels and the two
material-parameter-ordered rows of children of that same cut. -/
@[expose] public noncomputable def retainedBoundaryShoreStepEquiv (k : Fin (F.cuts f).length) :
    Ret[k.val] ⊕ (Σ _ : Bool, Child k) ≃ Ret[k.val + 1] :=
  Equiv.ofBijective
    (Sum.elim (F.retainedBoundaryShoreStepEmbedding f α p k.val)
      (fun t ↦ F.newSlitRetainedBoundaryShore f α p k t.1 t.2)) (by
    classical
    have hNew (b : Bool) (j : Child k) :
        (F.newSlitRetainedBoundaryShore f α p k b j).val.1.1 = Sum.inr ⟨f,k⟩ := rfl
    have hDisj (a : Ret[k.val]) (b : Bool) (j : Child k) :
        F.retainedBoundaryShoreStepEmbedding f α p k.val a ≠
          F.newSlitRetainedBoundaryShore f α p k b j := by
      intro h
      have ha : a.val.1.1 = Sum.inr ⟨f,k⟩ :=
        (congrArg (fun s : Ret[k.val+1] ↦ s.val.1.1) h).trans (hNew b j)
      have hOld := (F.range_retainedEdge_iff k.val a.val.1).mp a.property
      have hOld' : (match a.val.1.1 with | Sum.inl _ => True | Sum.inr d => d.2.val < k.val) := hOld
      rw [ha] at hOld'
      exact (Nat.lt_irrefl k.val) hOld'
    constructor
    · intro a b h
      rcases a with a | ⟨s,j⟩ <;> rcases b with b | ⟨t,l⟩
      · exact congrArg Sum.inl ((F.retainedBoundaryShoreStepEmbedding f α p k.val).injective h)
      · exact (hDisj a t l h).elim
      · exact (hDisj b s j h.symm).elim
      · have hP := congrArg (fun u : Ret[k.val+1] ↦ u.val.1) h
        have hj : j = l := eq_of_heq (Sigma.mk.inj hP).2
        subst l
        let E := F.refinedOpenShoreLabelSlitEquiv α p f k j
        have hSigns : E.symm s = E.symm t :=
          eq_of_heq (Sigma.mk.inj (congrArg (fun u : Ret[k.val+1] ↦ u.val) h)).2
        exact congrArg Sum.inr (by cases E.symm.injective hSigns; rfl)
    · intro s
      by_cases hOld : s.val.1 ∈ range
          (MaterialIntervalSubdivision.retainedEdge
            (F.prefixArcEmbedding (ι := J) (fun _ ↦ k.val)) n)
      · exact ⟨Sum.inl ⟨s.val,hOld⟩, Subtype.ext rfl⟩
      · rcases s with ⟨⟨⟨i,l⟩,b⟩,hFine⟩
        cases i with
        | inl i =>
          exact (hOld ((F.range_retainedEdge_iff k.val _).mpr trivial)).elim
        | inr c =>
          have hK : c.2.val = k.val := by
            have hLe : c.2.val < k.val + 1 :=
              (F.range_retainedEdge_iff (k.val+1) (⟨Sum.inr c,l⟩ : Edge)).mp hFine
            have hNot : ¬c.2.val < k.val := fun h ↦
              hOld ((F.range_retainedEdge_iff k.val (⟨Sum.inr c,l⟩ : Edge)).mpr h)
            omega
          have hFace : c.1 = f := by
            by_contra hn
            exact (F.isEmpty_refinedOpenShoreLabel_otherSlit α p f c hn l).false b
          obtain ⟨g,c⟩ := c
          change g = f at hFace
          subst g
          have hc : c = k := Fin.ext hK
          subst c
          let e := F.refinedOpenShoreLabelSlitEquiv α p f k l
          refine ⟨Sum.inr ⟨e b,l⟩,Subtype.ext ?_⟩
          change Sigma.mk _ (e.symm (e b)) = Sigma.mk _ b
          rw [e.symm_apply_apply])

/-- The native new label is exactly the specified physical edge and side sign. -/
public theorem newSlitRetainedBoundaryShore_val (k : Fin (F.cuts f).length)
    (b : Bool) (j : Child k) :
    (F.newSlitRetainedBoundaryShore f α p k b j).val =
      ⟨⟨Sum.inr ⟨f,k⟩,j⟩,⟨some b,⟨k,rfl⟩⟩⟩ := by
  rfl

@[simp] public theorem retainedBoundaryShoreStepEquiv_inl (k : Fin (F.cuts f).length)
    (s : Ret[k.val]) :
    F.retainedBoundaryShoreStepEquiv f α p k (Sum.inl s) =
      F.retainedBoundaryShoreStepEmbedding f α p k.val s := rfl

@[simp] public theorem retainedBoundaryShoreStepEquiv_inr (k : Fin (F.cuts f).length)
    (b : Bool) (j : Child k) :
    F.retainedBoundaryShoreStepEquiv f α p k (Sum.inr ⟨b,j⟩) =
      F.newSlitRetainedBoundaryShore f α p k b j := rfl

end LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily
