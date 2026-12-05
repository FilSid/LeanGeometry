module

public import LeanGeometry.Ilmanen1995.MaterialClosedShoreOccurrenceReadout

/-! # Matching two actual labelled endpoints to an oriented corner visit -/

namespace LeanGeometry.Ilmanen1995

open Function
open scoped unitInterval

variable {M S : Type*} [TopologicalSpace M] {A : Set M} {m : ℕ}

/-- Two specified flags exhausting the fiber over an actual lifted endpoint
coincide, up to a permutation of those flags, with the outgoing start and
incoming finish at that particular occurrence corner. The incoming and
outgoing occurrence may belong to the same interval. -/
public theorem exists_materialBoundaryCorner_portMatch
    (L : S → I → ↥(MaterialCutOpen.boundary A))
    (index : Fin m ≃ S) (start : Fin m → Bool) (next : Equiv.Perm (Fin m))
    (H : SlitBoundaryOccurrence next ≃ₜ ↥(MaterialCutOpen.boundary A))
    (hH : ∀ d t, H (slitBoundaryPoint next d t) = slitDirectedEdgePath L (index d,start d) t)
    (pre : Bool → S × Bool)
    (hFiber : ∀ u, materialShoreEndpointAt L u = materialShoreEndpointAt L (pre false) ↔
      ∃ s, u = pre s) :
    ∃ a : Fin m, H (slitBoundaryCorner next a) = materialShoreEndpointAt L (pre false) ∧
      ∃ signMatch : Bool ≃ Bool, ∀ b, pre (signMatch b) =
        if b then (index a,start a) else (index (next.symm a),!(start (next.symm a))) := by
  have hStart (d : Fin m) : H (slitBoundaryCorner next d) =
      materialShoreEndpointAt L (index d,start d) := by
    change H (slitBoundaryPoint next d 0) = _
    rw [hH]
    cases start d <;> simp [slitDirectedEdgePath,materialShoreEndpointAt]
  have hFinish (d : Fin m) : H (slitBoundaryCorner next (next d)) =
      materialShoreEndpointAt L (index d,!(start d)) := by
    rw [← slitBoundaryPoint_end, hH]
    cases start d <;> simp [slitDirectedEdgePath,materialShoreEndpointAt]
  have hCorner (u : S × Bool) : ∃ a : Fin m,
      H (slitBoundaryCorner next a) = materialShoreEndpointAt L u := by
    obtain ⟨s,b⟩ := u
    let d := index.symm s
    have hd : index d = s := index.apply_symm_apply s
    by_cases h : b = start d
    · exact ⟨d, by simpa only [hd,← h] using hStart d⟩
    · have hb : b = !start d := (Bool.not_eq.mpr (Ne.symm h)).symm
      exact ⟨next d, by simpa only [hd,← hb] using hFinish d⟩
  obtain ⟨a,ha⟩ := hCorner (pre false)
  let initial : S × Bool := (index a,start a)
  let terminal : S × Bool := (index (next.symm a),!(start (next.symm a)))
  have hTerminal : materialShoreEndpointAt L terminal = materialShoreEndpointAt L (pre false) := by
    change materialShoreEndpointAt L (index (next.symm a),!(start (next.symm a))) = _
    rw [← hFinish, next.apply_symm_apply,ha]
  have hInitial : materialShoreEndpointAt L initial = materialShoreEndpointAt L (pre false) :=
    (hStart a).symm.trans ha
  obtain ⟨b₁,h₁⟩ := (hFiber _).mp hInitial
  obtain ⟨b₀,h₀⟩ := (hFiber _).mp hTerminal
  have hNe : initial ≠ terminal := by
    intro h
    have ht : a = next.symm a := index.injective (congrArg Prod.fst h)
    have hb : start a = !start (next.symm a) := congrArg Prod.snd h
    rw [← ht] at hb
    exact (Bool.not_eq_self _).mp hb.symm
  have hDifferent : b₁ ≠ b₀ := fun h ↦ hNe (h₁.trans ((congrArg pre h).trans h₀.symm))
  have hOrder (b : Bool) : pre (if b then b₁ else b₀) = if b then initial else terminal := by
    cases b
    · exact h₀.symm
    · exact h₁.symm
  have hB : Bijective (fun b : Bool ↦ if b then b₁ else b₀) := by
    constructor
    · intro u v h
      cases u <;> cases v
      · rfl
      · exact (hDifferent h.symm).elim
      · exact (hDifferent h).elim
      · rfl
    · intro u
      cases b₁ <;> cases b₀
      · exact (hDifferent rfl).elim
      · cases u
        · exact ⟨true,rfl⟩
        · exact ⟨false,rfl⟩
      · exact ⟨u,by cases u <;> rfl⟩
      · exact (hDifferent rfl).elim
  exact ⟨a,ha,Equiv.ofBijective _ hB,hOrder⟩

end LeanGeometry.Ilmanen1995
