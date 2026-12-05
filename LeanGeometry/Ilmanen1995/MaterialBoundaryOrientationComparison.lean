module

public import LeanGeometry.Ilmanen1995.MaterialBoundarySplicePairing

/-! # Comparing two orientations of the same lifted endpoint pairing -/

namespace LeanGeometry.Ilmanen1995

open Function Set

local notation "I" => unitInterval

variable {S : Type}

/-- Two directions for the same pairing either agree at both ends of an oriented
edge step or reverse the traversal at both ends. -/
public theorem materialBoundaryOrientation_step_comparison
    (pair : S × Bool → S × Bool) (hInv : Involutive pair)
    (start other : S → Bool) (next alt : Equiv.Perm S)
    (hNext : ∀ d, pair (d, !start d) = (next d, start (next d)))
    (hAlt : ∀ d, pair (d, !other d) = (alt d, other (alt d))) (d : S) :
    (start d = other d ∧ next d = alt d ∧ start (next d) = other (next d)) ∨
    (start d ≠ other d ∧ next d = alt.symm d ∧ start (next d) ≠ other (next d)) := by
  by_cases hd : start d = other d
  · have hEq := (hNext d).symm.trans (show pair (d, !start d) = _ by rw [hd, hAlt])
    have hsucc : next d = alt d := congrArg Prod.fst hEq
    exact Or.inl ⟨hd, hsucc, hsucc ▸ congrArg Prod.snd hEq⟩
  · have hn : (!start d) = other d := Bool.not_eq.mpr hd
    have hPrev : pair (d, other d) = (alt.symm d, !other (alt.symm d)) := by
      have h := congrArg pair (hAlt (alt.symm d))
      simpa only [hInv _, alt.apply_symm_apply] using h.symm
    have hPair : pair (d, !start d) = (alt.symm d, !other (alt.symm d)) := by
      rw [hn]
      exact hPrev
    have hEq := (hNext d).symm.trans hPair
    have hsucc : next d = alt.symm d := congrArg Prod.fst hEq
    have hSign : start (next d) = !other (next d) := by
      have h := congrArg Prod.snd hEq
      change start (next d) = !other (alt.symm d) at h
      rwa [← hsucc] at h
    exact Or.inr ⟨hd, hsucc, fun h ↦ (Bool.not_eq_self _).mp (hSign.symm.trans h)⟩

section Comparison

variable [TopologicalSpace S] [DiscreteTopology S]

/-- The two presentations of an unsigned endpoint pairing are homeomorphic by
preserving each named interval, reversing its parameter precisely when its
orientation changes. This comparison respects all lifted corner visits. -/
public theorem exists_materialBoundaryOrientation_homeomorph
    (pair : S × Bool → S × Bool) (hInv : Involutive pair)
    (start other : S → Bool) (next alt : Equiv.Perm S)
    (hNext : ∀ d, pair (d, !start d) = (next d, start (next d)))
    (hAlt : ∀ d, pair (d, !other d) = (alt d, other (alt d))) :
    ∃ H : SlitBoundaryOccurrence next ≃ₜ SlitBoundaryOccurrence alt,
      ∀ d t, H (slitBoundaryPoint next d t) =
        slitBoundaryPoint alt d (if start d = other d then t else unitInterval.symm t) := by
  let P (d : S) (t : I) : SlitBoundaryOccurrence alt :=
    slitBoundaryPoint alt d (if start d = other d then t else unitInterval.symm t)
  let Q (d : S) (t : I) : SlitBoundaryOccurrence next :=
    slitBoundaryPoint next d (if other d = start d then t else unitInterval.symm t)
  have hGlue {f g : S → Bool} {p q : Equiv.Perm S}
      (hp : ∀ d, pair (d, !f d) = (p d, f (p d)))
      (hq : ∀ d, pair (d, !g d) = (q d, g (q d))) (d : S) :
      slitBoundaryPoint q d (if f d = g d then 1 else unitInterval.symm 1) =
        slitBoundaryPoint q (p d) (if f (p d) = g (p d) then 0 else unitInterval.symm 0) := by
    rcases materialBoundaryOrientation_step_comparison pair hInv f g p q hp hq d with
      ⟨hdir, hsucc, hdir'⟩ | ⟨hdir, hsucc, hdir'⟩
    · rw [ite_eq_left hdir, ite_eq_left hdir', hsucc]
      exact slitBoundaryPoint_end q d
    · rw [ite_eq_right hdir, ite_eq_right hdir', unitInterval.symm_one, unitInterval.symm_zero]
      simpa only [slitBoundaryCorner, hsucc, q.apply_symm_apply] using
        (slitBoundaryPoint_end q (p d)).symm
  have hCont (p : Equiv.Perm S) (f g : S → Bool) (d : S) :
      Continuous (fun t : I ↦ slitBoundaryPoint p d
        (if f d = g d then t else unitInterval.symm t)) := by
    by_cases h : f d = g d
    · simpa only [ite_eq_left h] using continuous_slitBoundaryPoint p d
    · simpa only [ite_eq_right h, Function.comp_def] using
        (continuous_slitBoundaryPoint p d).comp unitInterval.continuous_symm
  let F := slitBoundaryProjection next P (hGlue hNext hAlt)
  let G := slitBoundaryProjection alt Q (hGlue hAlt hNext)
  have hF : Continuous F := continuous_slitBoundaryProjection next P _ (hCont alt start other)
  have hG : Continuous G := continuous_slitBoundaryProjection alt Q _ (hCont next other start)
  have hRev (f g : S → Bool) (d : S) (t : I) :
      (if g d = f d then (if f d = g d then t else unitInterval.symm t)
        else unitInterval.symm (if f d = g d then t else unitInterval.symm t)) = t := by
    by_cases h : f d = g d
    · simp only [ite_eq_left h, ite_eq_left h.symm]
    · simp only [ite_eq_right h, ite_eq_right (Ne.symm h), unitInterval.symm_symm]
  have hLeft : LeftInverse G F := by
    intro z
    obtain ⟨⟨d,t⟩,rfl⟩ := Quotient.exists_rep z
    change slitBoundaryPoint next d _ = slitBoundaryPoint next d t
    rw [hRev start other d t]
  have hRight : RightInverse G F := by
    intro z
    obtain ⟨⟨d,t⟩,rfl⟩ := Quotient.exists_rep z
    change slitBoundaryPoint alt d _ = slitBoundaryPoint alt d t
    rw [hRev other start d t]
  exact ⟨{ toEquiv := ⟨F, G, hLeft, hRight⟩, continuous_toFun := hF, continuous_invFun := hG },
    fun _ _ ↦ rfl⟩

/-- The unoriented cycle partition of the physical labels is independent of
the choice of directions. This also applies when the successors themselves
differ because a boundary component is traversed in the opposite direction. -/
public theorem materialBoundaryOrientation_sameCycle_iff
    (pair : S × Bool → S × Bool) (hInv : Involutive pair)
    (start other : S → Bool) (next alt : Equiv.Perm S)
    (hNext : ∀ d, pair (d, !start d) = (next d, start (next d)))
    (hAlt : ∀ d, pair (d, !other d) = (alt d, other (alt d))) (d u : S) :
    next.SameCycle d u ↔ alt.SameCycle d u := by
  have transfer (f g : S → Bool) (p q : Equiv.Perm S)
      (hp : ∀ v, pair (v, !f v) = (p v, f (p v)))
      (hq : ∀ v, pair (v, !g v) = (q v, g (q v))) :
      p.SameCycle d u → q.SameCycle d u := by
    intro h
    obtain ⟨H, hH⟩ := exists_materialBoundaryOrientation_homeomorph pair hInv f g p q hp hq
    have he : edgeSideOrbitOf p d = edgeSideOrbitOf p u := Quotient.sound h
    have hm : slitBoundaryPoint p u 0 ∈ connectedComponent (slitBoundaryPoint p d 0) := by
      rw [slitBoundary_connectedComponent_eq_cycle_fiber]
      exact he.symm
    have hm' := H.continuous.mapsTo_connectedComponent (slitBoundaryPoint p d 0) hm
    change H (slitBoundaryPoint p u 0) ∈ connectedComponent (H (slitBoundaryPoint p d 0)) at hm'
    rw [slitBoundary_connectedComponent_eq_cycle_fiber, hH, hH] at hm'
    have he' : edgeSideOrbitOf q u = edgeSideOrbitOf q d := hm'
    exact Quotient.exact he'.symm
  exact ⟨transfer start other next alt hNext hAlt, transfer other start alt next hAlt hNext⟩

/-- Reorient an existing homeomorphism onto the actual successor boundary to use the chosen
splice. Even when the existing presentation has reversed an entire boundary walk, the
new homeomorphism retains the old directed intervals and the prescribed two slit directions.
Only the lifted endpoint joins of the splice are needed in addition to the actual two-port
table and the existing homeomorphism. -/
public theorem exists_materialBoundaryOccurrenceHomeomorph_for_cycleSplice
    {M : Type*} [TopologicalSpace M] {A : Set M} {D : Type}
    (p : Equiv.Perm D) {a b : D} (e : D ⊕ Bool ≃ S)
    (start : D → Bool) (fresh : Bool → Bool)
    (lift : S → I → ↥(MaterialCutOpen.boundary A))
    (hTable : ∀ u : S × Bool, Nonempty (Bool ≃
      {v : S × Bool // materialShoreEndpoint lift v = materialShoreEndpoint lift u}))
    (hJoin : ∀ z, materialShoreEndpoint lift (e z, !(Sum.elim start fresh z)) =
      materialShoreEndpoint lift (e (slitBoundaryCycleSplice p a b z),
        Sum.elim start fresh (slitBoundaryCycleSplice p a b z)))
    (other : S → Bool) (alt : Equiv.Perm S)
    (H : SlitBoundaryOccurrence alt ≃ₜ ↥(MaterialCutOpen.boundary A))
    (hH : ∀ d t, H (slitBoundaryPoint alt d t) = slitDirectedEdgePath lift (d, other d) t) :
    ∃ (next : Equiv.Perm S) (J : SlitBoundaryOccurrence next ≃ₜ ↥(MaterialCutOpen.boundary A)),
      (∀ z, next (e z) = e (slitBoundaryCycleSplice p a b z)) ∧
      ∀ z t, J (slitBoundaryPoint next (e z) t) =
        slitDirectedEdgePath lift (e z, Sum.elim start fresh z) t := by
  let q := slitBoundaryCycleSplice p a b
  let next := (e.symm.trans q).trans e
  let f := Sum.elim start fresh ∘ e.symm
  obtain ⟨pair, hInv, _, hPair⟩ := exists_materialShoreEndpointPairing lift hTable
  have hStep (g : S → Bool) (r : Equiv.Perm S)
      (hr : ∀ d, materialShoreEndpoint lift (d, !g d) = materialShoreEndpoint lift (r d, g (r d)))
      (d : S) : pair (d, !g d) = (r d, g (r d)) := by
    rcases (hPair _ _).mp (hr d).symm with he | he
    · have hd : r d = d := congrArg Prod.fst he
      have hf : g (r d) = !g d := congrArg Prod.snd he
      rw [hd] at hf
      exact ((Bool.not_eq_self _).mp hf.symm).elim
    · exact he.symm
  have hNext : ∀ d, pair (d, !f d) = (next d, f (next d)) := by
    apply hStep
    intro d
    obtain ⟨z, rfl⟩ := e.surjective d
    simpa only [next, f, Equiv.trans_apply, Equiv.symm_apply_apply, Function.comp_apply] using hJoin z
  have hStart (d : S) : slitDirectedEdgePath lift (d, other d) 0 =
      materialShoreEndpoint lift (d, other d) := by
    cases other d <;> simp [slitDirectedEdgePath, materialShoreEndpoint]
  have hFinish (d : S) : slitDirectedEdgePath lift (d, other d) 1 =
      materialShoreEndpoint lift (d, !other d) := by
    cases other d <;> simp [slitDirectedEdgePath, materialShoreEndpoint]
  have hAlt : ∀ d, pair (d, !other d) = (alt d, other (alt d)) := by
    apply hStep
    intro d
    rw [← hFinish, ← hStart, ← hH, ← hH, slitBoundaryPoint_end]
    rfl
  obtain ⟨K, hK⟩ := exists_materialBoundaryOrientation_homeomorph pair hInv f other next alt hNext hAlt
  refine ⟨next, K.trans H, fun z ↦ ?_, fun z t ↦ ?_⟩
  · simp only [next, Equiv.trans_apply, Equiv.symm_apply_apply, q]
  · change H (K (slitBoundaryPoint next (e z) t)) = _
    rw [hK, hH]
    have hf : f (e z) = Sum.elim start fresh z := by simp [f]
    rw [← hf]
    cases f (e z) <;> cases other (e z) <;> simp [slitDirectedEdgePath]

end Comparison

end LeanGeometry.Ilmanen1995
