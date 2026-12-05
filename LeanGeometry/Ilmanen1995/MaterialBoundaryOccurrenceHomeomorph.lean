module

public import LeanGeometry.Ilmanen1995.MaterialCutOpenBoundary
public import LeanGeometry.Ilmanen1995.SlitBoundaryHalfEdges

/-! # The material boundary from its oriented interval occurrences

Continuous lifted edge paths respecting the actual successor descend to the
occurrence quotient. The global correspondence is proved by comparing the
complete material fibers of the two spaces, preserving every corner visit
and both occurrences of each open slit edge.
-/

namespace LeanGeometry.Ilmanen1995

open Function Set Topology

local notation "I" => unitInterval
local notation "I°" => Ioo (0 : ℝ) 1

private theorem bijective_of_matched_fiber_labels
    {X Y Z : Type*} (f : X → Y) (p : X → Z) (q : Y → Z) (hComm : ∀ x, q (f x) = p x)
    (hMatch : ∀ z ∈ range q, ∃ (ι : Type) (eX : ι ≃ {x : X // p x = z})
      (eY : ι ≃ {y : Y // q y = z}), ∀ i, f (eX i).val = (eY i).val) :
    Bijective f := by
  constructor
  · intro x x' hEq
    let z := q (f x)
    obtain ⟨ι, eX, eY, hLabel⟩ := hMatch z (mem_range_self (f x))
    let a : {x : X // p x = z} := ⟨x, (hComm x).symm⟩
    let b : {x : X // p x = z} := ⟨x', (hComm x').symm.trans (congrArg q hEq.symm)⟩
    obtain ⟨i, hi⟩ := eX.surjective a
    obtain ⟨j, hj⟩ := eX.surjective b
    have hij : i = j := eY.injective (Subtype.ext (by rw [← hLabel i, ← hLabel j, hi, hj]; exact hEq))
    subst j
    exact congrArg Subtype.val (hi.symm.trans hj)
  · intro y
    let z := q y
    obtain ⟨ι, eX, eY, hLabel⟩ := hMatch z (mem_range_self y)
    obtain ⟨i, hi⟩ := eY.surjective ⟨y, rfl⟩
    exact ⟨(eX i).val, (hLabel i).trans (congrArg Subtype.val hi)⟩

namespace MaterialCutOpen

variable {M : Type*} [TopologicalSpace M] {A : Set M}

/-- The complete physical boundary fiber is indexed by the actual local
centered bank labels. -/
public noncomputable def boundaryFiberEquivBank {x : M} (hx : x ∈ frontier A) {ι : Type}
    (B : MaterialCenteredBankFamily A x ι) :
    ι ≃ {y : ↥(boundary A) // y.val.project.val = x} := by
  let xC : ↥(closure A) := ⟨x, frontier_subset_closure hx⟩
  let e : {y : MaterialCutOpen A // y.project = xC} ≃
      {y : ↥(boundary A) // y.val.project.val = x} :=
    { toFun := fun y ↦ ⟨⟨y.val, by
        change y.val.project.val ∈ frontier A
        exact (congrArg Subtype.val y.property).symm ▸ hx⟩, congrArg Subtype.val y.property⟩
      invFun := fun y ↦ ⟨y.val.val, Subtype.ext y.property⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
  exact (projectFiberEquivBank xC B).symm.trans e

/-- Above its physical frontier point each label gives precisely its
germ in the material cut-open boundary. -/
@[simp] public theorem boundaryFiberEquivBank_apply {x : M} (hx : x ∈ frontier A) {ι : Type}
    (B : MaterialCenteredBankFamily A x ι) (i : ι) :
    ((boundaryFiberEquivBank hx B i).val).val =
      (⟨⟨x, frontier_subset_closure hx⟩, MaterialBankGerm.ofBank B i⟩ : MaterialCutOpen A) := by
  unfold boundaryFiberEquivBank
  exact projectFiberEquivBank_symm_apply _ _ _

end MaterialCutOpen

section OrientedOccurrences

variable {D : Type} {M : Type*}

/-- The physical labels over one material point comprise the outgoing corner
visits and the distinct directed edge visits at their open parameters.
There is no requirement that both orientations of a physical edge occur. -/
@[expose] public def SlitBoundaryPhysicalLabels (path : D → I → M) (x : M) : Type :=
  {d : D // path d 0 = x} ⊕
    {dt : D × I° // path dt.1 ⟨dt.2.val, Ioo_subset_Icc_self dt.2.property⟩ = x}

/-- The physical labels parametrize the whole quotient fiber. Terminal
endpoints give the outgoing visits of their successors. -/
public noncomputable def slitBoundaryPhysicalFiberEquiv (next : Equiv.Perm D) (path : D → I → M)
    (hEnd : ∀ d, path d 1 = path (next d) 0) (x : M) :
    SlitBoundaryPhysicalLabels path x ≃
      {z : SlitBoundaryOccurrence next // slitBoundaryProjection next path hEnd z = x} := by
  let f : SlitBoundaryPhysicalLabels path x →
      {z : SlitBoundaryOccurrence next // slitBoundaryProjection next path hEnd z = x} :=
    fun a ↦ match a with
      | .inl d => ⟨slitBoundaryCorner next d.val, d.property⟩
      | .inr t => ⟨slitBoundaryPoint next t.val.1 ⟨t.val.2.val, Ioo_subset_Icc_self t.val.2.property⟩,
          t.property⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro (a | a) (b | b) h
    · have h' : slitBoundaryCorner next a.val = slitBoundaryCorner next b.val := congrArg Subtype.val h
      exact congrArg Sum.inl (Subtype.ext (slitBoundaryCorner_injective next h'))
    · exact (slitBoundaryPoint_interior_ne_corner next b.val.1 a.val b.val.2
        (congrArg Subtype.val h.symm)).elim
    · exact (slitBoundaryPoint_interior_ne_corner next a.val.1 b.val a.val.2
        (congrArg Subtype.val h)).elim
    · have h' := (slitBoundaryPoint_interior_eq_iff next a.val.1 b.val.1 a.val.2 b.val.2).mp
        (congrArg Subtype.val h)
      exact congrArg Sum.inr (Subtype.ext (Prod.ext h'.1 h'.2))
  · rintro ⟨z, hz⟩
    induction z using Quotient.inductionOn with
    | _ z =>
      rcases z with ⟨d, t⟩
      change path d t = x at hz
      by_cases h₀ : t = 0
      · subst t
        exact ⟨Sum.inl ⟨d, hz⟩, rfl⟩
      by_cases h₁ : t = 1
      · subst t
        refine ⟨Sum.inl ⟨next d, (hEnd d).symm.trans hz⟩, Subtype.ext ?_⟩
        exact (slitBoundaryPoint_end next d).symm
      have ht : t.val ∈ I° :=
        ⟨lt_of_le_of_ne t.property.1 (fun h ↦ h₀ (Subtype.ext h.symm)),
        lt_of_le_of_ne t.property.2 (fun h ↦ h₁ (Subtype.ext h))⟩
      exact ⟨Sum.inr ⟨(d, ⟨t.val, ht⟩), hz⟩, rfl⟩

/-- The vertex case reads at the actual start of its outgoing occurrence. -/
@[simp] public theorem slitBoundaryPhysicalFiberEquiv_apply_corner
    (next : Equiv.Perm D) (path : D → I → M) (hEnd : ∀ d, path d 1 = path (next d) 0)
    (x : M) (d : {d : D // path d 0 = x}) :
    (slitBoundaryPhysicalFiberEquiv next path hEnd x (Sum.inl d)).val =
      slitBoundaryCorner next d.val := by
  unfold slitBoundaryPhysicalFiberEquiv
  rfl

/-- The open-edge case reads at its actual directed parameter. -/
@[simp] public theorem slitBoundaryPhysicalFiberEquiv_apply_open
    (next : Equiv.Perm D) (path : D → I → M) (hEnd : ∀ d, path d 1 = path (next d) 0)
    (x : M) (d : D) (t : I°)
    (ht : path d ⟨t.val, Ioo_subset_Icc_self t.property⟩ = x) :
    (slitBoundaryPhysicalFiberEquiv next path hEnd x (Sum.inr ⟨(d, t), ht⟩)).val =
      slitBoundaryPoint next d ⟨t.val, Ioo_subset_Icc_self t.property⟩ := by
  unfold slitBoundaryPhysicalFiberEquiv
  rfl

variable [TopologicalSpace M] [T2Space M] {A : Set M}
  [Finite D] [TopologicalSpace D] [DiscreteTopology D]

/-- Assemble the cut-open boundary from finite admissible oriented
occurrences. The exact material label table is used only fiber by fiber,
and the continuation identifies only successive interval endpoints. -/
public theorem exists_boundaryOccurrenceHomeomorph_of_matched_banks
    (next : Equiv.Perm D) (path : D → I → M) (hEnd : ∀ d, path d 1 = path (next d) 0)
    (hFrontier : range (slitBoundaryProjection next path hEnd) = frontier A)
    (lift : D → I → MaterialCutOpen A)
    (hContinuous : ∀ d, Continuous (lift d))
    (hJoin : ∀ d, lift d 1 = lift (next d) 0)
    (hProject : ∀ d t, (lift d t).project.val = path d t)
    (hBanks : ∀ x (hx : x ∈ frontier A),
      ∃ B : MaterialCenteredBankFamily A x (SlitBoundaryPhysicalLabels path x),
        (∀ d : {d : D // path d 0 = x},
          lift d.val 0 = ⟨⟨x, frontier_subset_closure hx⟩, MaterialBankGerm.ofBank B (Sum.inl d)⟩) ∧
        (∀ (d : D) (t : I°) (ht : path d ⟨t.val, Ioo_subset_Icc_self t.property⟩ = x),
          lift d ⟨t.val, Ioo_subset_Icc_self t.property⟩ =
            ⟨⟨x, frontier_subset_closure hx⟩, MaterialBankGerm.ofBank B (Sum.inr ⟨(d, t), ht⟩)⟩)) :
    ∃ H : SlitBoundaryOccurrence next ≃ₜ ↥(MaterialCutOpen.boundary A),
      (∀ d t, (H (slitBoundaryPoint next d t)).val = lift d t) ∧
      (∀ z, (H z).val.project.val = slitBoundaryProjection next path hEnd z) := by
  let f₀ := slitBoundaryProjection next lift hJoin
  let π := slitBoundaryProjection next path hEnd
  have hRead (d : D) (t : I) : f₀ (slitBoundaryPoint next d t) = lift d t := rfl
  have hProj (z : SlitBoundaryOccurrence next) : (f₀ z).project.val = π z := by
    induction z using Quotient.inductionOn with
    | _ z =>
      rcases z with ⟨d, t⟩
      exact hProject d t
  let q (z : ↥(MaterialCutOpen.boundary A)) : M := z.val.project.val
  let f (z : SlitBoundaryOccurrence next) : ↥(MaterialCutOpen.boundary A) := ⟨f₀ z, by
    change (f₀ z).project.val ∈ frontier A
    rw [hProj, ← hFrontier]
    exact mem_range_self z⟩
  have hf : Continuous f := (continuous_slitBoundaryProjection next lift hJoin hContinuous).subtype_mk _
  have hBij : Bijective f := by
    apply bijective_of_matched_fiber_labels f π q hProj
    intro x hx
    obtain ⟨z, hz⟩ := hx
    have hxF : x ∈ frontier A := hz ▸ z.property
    obtain ⟨B, hCorner, hOpen⟩ := hBanks x hxF
    refine ⟨_, slitBoundaryPhysicalFiberEquiv next path hEnd x,
      MaterialCutOpen.boundaryFiberEquivBank hxF B, ?_⟩
    intro i
    apply Subtype.ext
    change f₀ (slitBoundaryPhysicalFiberEquiv next path hEnd x i).val =
      (MaterialCutOpen.boundaryFiberEquivBank hxF B i).val.val
    rw [MaterialCutOpen.boundaryFiberEquivBank_apply]
    rcases i with d | ⟨⟨d, t⟩, ht⟩
    · exact hCorner d
    · exact hOpen d t ht
  let : T2Space (MaterialCutOpen A) := MaterialCutOpen.t2Space
  let H := hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hBij)
  exact ⟨H, hRead, hProj⟩

end OrientedOccurrences

end LeanGeometry.Ilmanen1995
