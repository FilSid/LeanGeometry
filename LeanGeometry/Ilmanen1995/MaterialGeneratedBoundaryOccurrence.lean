module

public import LeanGeometry.Ilmanen1995.MaterialBoundaryEndpointPairing
public import LeanGeometry.Ilmanen1995.MaterialBoundaryBankRelabeling
public import LeanGeometry.Ilmanen1995.MaterialBoundaryOrientation

/-! # Oriented boundary occurrences from unoriented material shores -/

namespace LeanGeometry.Ilmanen1995

open Function Set

local notation "I" => unitInterval
local notation "I°" => Ioo (0 : ℝ) 1

private def intoInterval (t : I°) : I := ⟨t.val, Ioo_subset_Icc_self t.property⟩

private def orientInterior : Bool → I° → I°
  | false => id
  | true => fun t ↦ ⟨1 - t.val, sub_pos.mpr t.property.2, sub_lt_self _ t.property.1⟩

private theorem orientInterior_involutive (b : Bool) : Involutive (orientInterior b) := by
  cases b
  · exact fun _ ↦ rfl
  · intro t
    exact Subtype.ext (sub_sub_cancel _ _)

private theorem intoInterval_orientInterior (b : Bool) (t : I°) :
    intoInterval (orientInterior b t) = if b then unitInterval.symm (intoInterval t)
      else intoInterval t := by
  cases b <;> rfl

section Occurrences

variable {M : Type*} [TopologicalSpace M] [T2Space M] {A V : Set M}
  {S : Type} [Finite S] [TopologicalSpace S] [DiscreteTopology S]

/-- A finite collection of actual closed shores determines an oriented
occurrence presentation of the boundary when its open fibers are single
occurrences and each vertex fiber over one lifted corner has exactly two
ports. The occurrence orientation, successor and indexed bank matching are
constructed by the theorem. A physical vertex can still have several
different lifted corners. -/
public theorem exists_boundaryOccurrenceHomeomorph_of_shore_fibers
    (lift : S → I → ↥(MaterialCutOpen.boundary A)) (hContinuous : ∀ s, Continuous (lift s))
    (hLocal : ∀ x : ↥(closure A), ∃ ι : Type, Nonempty (MaterialCenteredBankFamily A x.val ι))
    (hEndAt : ∀ p : S × Bool, (materialShoreEndpoint lift p).val.project.val ∈ V)
    (hOpenAway : ∀ s (t : I°), (lift s ⟨t.val, Ioo_subset_Icc_self t.property⟩).val.project.val ∉ V)
    (hCornerAt : ∀ y : ↥(MaterialCutOpen.boundary A), y.val.project.val ∈ V →
      Nonempty (Bool ≃ {p : S × Bool // materialShoreEndpoint lift p = y}))
    (hOpenAt : ∀ y : ↥(MaterialCutOpen.boundary A), y.val.project.val ∉ V →
      ∃! st : S × I°, lift st.1 ⟨st.2.val, Ioo_subset_Icc_self st.2.property⟩ = y) :
    ∃ (start : S → Bool) (next : Equiv.Perm S)
      (H : SlitBoundaryOccurrence next ≃ₜ ↥(MaterialCutOpen.boundary A)),
      ∀ s t, H (slitBoundaryPoint next s t) = slitDirectedEdgePath lift (s, start s) t := by
  classical
  obtain ⟨pair, hInv, hFree, hPair⟩ := exists_materialShoreEndpointPairing lift
    (fun p ↦ hCornerAt _ (hEndAt p))
  obtain ⟨start, next, hNext, hPrev⟩ := exists_materialBoundaryOrientation_of_portPairing pair hInv hFree
  let dir (s : S) := slitDirectedEdgePath lift (s, start s)
  let π (s : S) (t : I) := (dir s t).val.project.val
  have hZero (s : S) : dir s 0 = materialShoreEndpoint lift (s, start s) := by
    cases hs : start s <;> simp [dir, slitDirectedEdgePath, materialShoreEndpoint, hs]
  have hOne (s : S) : dir s 1 = materialShoreEndpoint lift (s, !start s) := by
    cases hs : start s <;> simp [dir, slitDirectedEdgePath, materialShoreEndpoint, hs]
  have hDirOpen (s : S) (t : I°) : dir s (intoInterval t) =
      lift s (intoInterval (orientInterior (start s) t)) := by
    rw [intoInterval_orientInterior]
    rfl
  have hJoin (s : S) : dir s 1 = dir (next s) 0 := by
    rw [hOne, hZero]
    exact ((hPair _ _).mpr (Or.inr (hNext s).symm)).symm
  have hEnd (s : S) : π s 1 = π (next s) 0 :=
    congrArg (fun y : ↥(MaterialCutOpen.boundary A) ↦ y.val.project.val) (hJoin s)
  have hAtStart (s : S) : (dir s 0).val.project.val ∈ V := hZero s ▸ hEndAt (s, start s)
  have hAway (s : S) (t : I°) : (dir s (intoInterval t)).val.project.val ∉ V :=
    (hDirOpen s t).symm ▸ hOpenAway s (orientInterior (start s) t)
  have hInjectStart {s u : S} (h : dir s 0 = dir u 0) : s = u := by
    rw [hZero, hZero] at h
    rcases (hPair (s, start s) (u, start u)).mp h.symm with he | he
    · exact (congrArg Prod.fst he).symm
    · rw [hPrev] at he
      have hu : u = next.symm s := congrArg Prod.fst he
      subst u
      exact ((Bool.not_eq_self _).mp (congrArg Prod.snd he).symm).elim
  have hUniqueOpen (y : ↥(MaterialCutOpen.boundary A)) (hy : y.val.project.val ∉ V) :
      ∃! st : S × I°, dir st.1 (intoInterval st.2) = y := by
    obtain ⟨⟨s, t⟩, hst, hUnique⟩ := hOpenAt y hy
    have hst' : dir s (intoInterval (orientInterior (start s) t)) = y := by
      rw [hDirOpen, orientInterior_involutive]
      exact hst
    refine ⟨(s, orientInterior (start s) t), hst', ?_⟩
    rintro ⟨u, v⟩ hv
    have he := hUnique (u, orientInterior (start u) v) ((hDirOpen u v).symm.trans hv)
    have hs : u = s := congrArg Prod.fst he
    subst u
    have hT : orientInterior (start s) v = t := congrArg Prod.snd he
    exact Prod.ext rfl ((orientInterior_involutive (start s) v).symm.trans
      (congrArg (orientInterior (start s)) hT))
  have hStartCovers (y : ↥(MaterialCutOpen.boundary A)) (hy : y.val.project.val ∈ V) :
      ∃ s, dir s 0 = y := by
    obtain ⟨e⟩ := hCornerAt y hy
    obtain ⟨⟨s, b⟩, hs⟩ := e false
    by_cases hb : b = start s
    · exact ⟨s, (hZero s).trans (by simpa only [hb] using hs)⟩
    · have hb' : b = !start s := (Bool.not_eq.mpr (Ne.symm hb)).symm
      exact ⟨next s, (hJoin s).symm.trans ((hOne s).trans (by simpa only [hb'] using hs))⟩
  have hRange : range (slitBoundaryProjection next π hEnd) = frontier A := by
    apply Subset.antisymm
    · rintro x ⟨z, rfl⟩
      induction z using Quotient.inductionOn with
      | _ z => exact (dir z.1 z.2).property
    · intro x hx
      obtain ⟨y, hy⟩ := MaterialCutOpen.surjective_projectBoundary (MaterialCutOpen.surjective_project hLocal)
        ⟨x, hx⟩
      have hy' : y.val.project.val = x := congrArg Subtype.val hy
      by_cases hV : y.val.project.val ∈ V
      · obtain ⟨s, hs⟩ := hStartCovers y hV
        refine ⟨slitBoundaryPoint next s 0, ?_⟩
        change (dir s 0).val.project.val = x
        rw [hs, hy']
      · obtain ⟨⟨s, t⟩, hs, _⟩ := hUniqueOpen y hV
        refine ⟨slitBoundaryPoint next s (intoInterval t), ?_⟩
        change (dir s (intoInterval t)).val.project.val = x
        rw [hs, hy']
  have hBank (x : M) (hx : x ∈ frontier A) :
      ∃ B : MaterialCenteredBankFamily A x (SlitBoundaryPhysicalLabels π x),
        (∀ d : {s : S // π s 0 = x}, (dir d.val 0).val =
          ⟨⟨x, frontier_subset_closure hx⟩, MaterialBankGerm.ofBank B (Sum.inl d)⟩) ∧
        (∀ (s : S) (t : I°) (ht : π s (intoInterval t) = x), (dir s (intoInterval t)).val =
          ⟨⟨x, frontier_subset_closure hx⟩, MaterialBankGerm.ofBank B (Sum.inr ⟨(s, t), ht⟩)⟩) := by
    let eval : SlitBoundaryPhysicalLabels π x →
        {y : ↥(MaterialCutOpen.boundary A) // y.val.project.val = x}
      | .inl d => ⟨dir d.val 0, d.property⟩
      | .inr a => ⟨dir a.val.1 (intoInterval a.val.2), a.property⟩
    have hEval : Bijective eval := by
      constructor
      · rintro (⟨s, hs⟩ | ⟨⟨s, t⟩, hs⟩) (⟨u, hu⟩ | ⟨⟨u, v⟩, hu⟩) he
        · exact congrArg Sum.inl (Subtype.ext (hInjectStart (congrArg Subtype.val he)))
        · apply ((hAway u v) ?_).elim
          change π u (intoInterval v) = x at hu
          change π u (intoInterval v) ∈ V
          rw [hu, ← hs]
          exact hAtStart s
        · apply ((hAway s t) ?_).elim
          change π s (intoInterval t) = x at hs
          change π s (intoInterval t) ∈ V
          rw [hs, ← hu]
          exact hAtStart u
        · obtain ⟨w, _, hw⟩ := hUniqueOpen (dir s (intoInterval t)) (hAway s t)
          have hp := (hw (s, t) rfl).trans (hw (u, v) (congrArg Subtype.val he.symm)).symm
          exact congrArg Sum.inr (Subtype.ext hp)
      · intro ⟨y, hy⟩
        by_cases hV : y.val.project.val ∈ V
        · obtain ⟨s, hs⟩ := hStartCovers y hV
          exact ⟨Sum.inl ⟨s, congrArg (fun z : ↥(MaterialCutOpen.boundary A) ↦ z.val.project.val) hs |>.trans hy⟩,
            Subtype.ext hs⟩
        · obtain ⟨⟨s, t⟩, hs, _⟩ := hUniqueOpen y hV
          exact ⟨Sum.inr ⟨(s, t), congrArg (fun z : ↥(MaterialCutOpen.boundary A) ↦ z.val.project.val) hs |>.trans hy⟩,
            Subtype.ext hs⟩
    obtain ⟨ι, ⟨B⟩⟩ := hLocal ⟨x, frontier_subset_closure hx⟩
    obtain ⟨B', hB'⟩ := MaterialCutOpen.exists_centeredBankFamily_of_boundaryFiberEquiv hx B
      (Equiv.ofBijective eval hEval)
    exact ⟨B', fun d ↦ hB' (Sum.inl d), fun s t ht ↦ hB' (Sum.inr ⟨(s, t), ht⟩)⟩
  have hDirContinuous (s : S) : Continuous (dir s) := by
    change Continuous (slitDirectedEdgePath lift (s, start s))
    cases start s
    · exact hContinuous s
    · exact (hContinuous s).comp unitInterval.continuous_symm
  obtain ⟨H, hRead, _⟩ := exists_boundaryOccurrenceHomeomorph_of_matched_banks next π hEnd hRange
    (fun s t ↦ (dir s t).val) (fun s ↦ continuous_subtype_val.comp (hDirContinuous s))
    (fun s ↦ congrArg Subtype.val (hJoin s)) (fun _ _ ↦ rfl) hBank
  exact ⟨start, next, H, fun s t ↦ Subtype.ext (hRead s t)⟩

end Occurrences

end LeanGeometry.Ilmanen1995
