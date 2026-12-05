module

public import LeanGeometry.Ilmanen1995.MaterialPrefixNewSlitMidpoints
public import LeanGeometry.Ilmanen1995.MaterialPrefixStepShoreLabels
public import LeanGeometry.Ilmanen1995.MaterialSlitChildChain

/-! # Compressing a row of native lifted children of a newly inserted slit -/

namespace LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily

open Function Set Topology

local notation "I" => unitInterval
local notation "I°" => Ioo (0 : ℝ) 1

variable {M J : Type*} [TopologicalSpace M] [T2Space M] [LocallyConnectedSpace M]
  {U marks : Set M} [Finite J] [Finite (ConnectedComponents ↥U)]
  (F : MaterialFaceSlitFamily U) (f : ConnectedComponents ↥U) (α : J → ℝ → M)
  {n : J ⊕ F.Cut → ℕ} {p : ∀ i, Fin (n i+1) → ℝ}
  (data : MaterialIntervalSubdivision (Sum.elim α F.path) marks n p)

local notation "Γ" => Sum.elim α F.path
local notation "Edge" => Σ i : J ⊕ F.Cut, Fin (n i)
local notation "Shore" => F.RefinedBoundaryOpenShore α p f
set_option quotPrecheck false in
local notation "Child[" k "]" => Fin (n (Sum.inr ⟨f,k⟩))
local notation "C" => F.finalFace f

/-- For either actual signed bank of the newly inserted slit, its whole
ordered row of refined children glues to one embedded closed lifted
interval. This uses the true successor germ at an interior node, so
the common subdivision may already record contacts of later cuts.
Either traversal preserves both literal outer endpoint lifts. -/
public theorem exists_compressed_newSlitShore
    (hU : IsOpen U) (hOutside : ∀ i, Disjoint (α i '' I) U)
    (L : Shore → I → ↥(MaterialCutOpen.boundary C))
    (hRead : ∀ s t, (L s t).val.project.val = periodicGraphEdgePath Γ p s.1 t.val)
    (hL : ∀ s, Continuous (L s))
    (hNative : ∀ (d : F.RefinedSlitIndex (n := n) f) (b : Bool) (t : I°),
      (L ⟨(⟨Sum.inr ⟨f,d.1⟩,d.2⟩ : Edge),⟨some b,⟨d.1,rfl⟩⟩⟩
        (MaterialCutOpen.openUnitParam t)).val =
        F.refinedSlitOpenEdgeLift α data hU hOutside f d b (F.refinedSlitParameter α data f d t))
    (k : Fin (F.cuts f).length)
    (P : MaterialCutOpen.RetainedBoundaryPresentation (F.prefixFace f (k.val+1)) C
      ((⋃ i, α i '' I) ∪ F.prefixSlitCarrier (fun _ ↦ k.val+1)))
    (hLocal : ∀ x : ↥(closure C), ∃ ι : Type,
      Nonempty (MaterialCenteredBankFamily (F.prefixFace f (k.val+1)) x.val ι))
    (hCanonical : ∀ w, (P.map w).val =
      MaterialCutOpen.forgetCuts (F.finalFace_subset_prefixFace f (k.val+1)) hLocal w.val.val)
    (sign direction : Bool) :
    let d : F.Cut := ⟨f,k⟩
    let R := F.retainedBoundaryShoreLift f (fun _ ↦ k.val+1) α data P (fun s : Shore ↦ Sigma.fst s) L hRead
    let sub (j : Child[k]) (t : I) :=
      slitDirectedEdgePath R
        (F.newSlitRetainedBoundaryShore f α p k sign (materialSubdivisionCellIndex direction j),direction) t
    ∃ whole : I → ↥(MaterialCutOpen.boundary (F.prefixFace f (k.val+1))),
      IsClosedEmbedding whole ∧
      (∀ j t, whole (materialSubdivisionDirectedParameter (p (Sum.inr d)) (data.node_mem_unitInterval _)
        direction j t) = sub j t) ∧
      (∀ t, (whole t).val.project.val =
        slitDirectedEdgePath (fun _ : Unit ↦ fun u : I ↦ F.path d u.val) ((),direction) t) ∧
      (∀ j l : Child[k], j.val = 0 → l.val+1 = n (Sum.inr d) →
        whole 0 = sub j 0 ∧ whole 1 = sub l 1) ∧
      ∀ other : I → ↥(MaterialCutOpen.boundary (F.prefixFace f (k.val+1))),
        (∀ j t, other (materialSubdivisionDirectedParameter (p (Sum.inr d))
          (data.node_mem_unitInterval _) direction j t) = sub j t) → other = whole := by
  intro d R sub
  have hSame (j l : Child[k]) (h : j.val+1 = l.val) :
      R (F.newSlitRetainedBoundaryShore f α p k sign j) 1 =
        R (F.newSlitRetainedBoundaryShore f α p k sign l) 0 := by
    have hLabel (i : Child[k]) : F.newSlitRetainedBoundaryShore f α p k sign i =
        F.retainedNativeSlitShore α (p := p) f (fun _ ↦ k.val+1) ⟨k,i⟩ sign (Nat.lt_succ_self _) := by
      apply Subtype.ext
      exact F.newSlitRetainedBoundaryShore_val f α p k sign i
    rw [hLabel,hLabel]
    exact (F.retained_newSlit_consecutive_endpoints_eq_iff α data f (fun _ ↦ k.val+1)
      hU hOutside L P hRead hL hNative hLocal hCanonical k rfl j l (Fin.ext h) sign sign).mpr rfl
  have hContinuous (j : Child[k]) : Continuous (sub j) := by
    have h := F.continuous_retainedBoundaryShoreLift f (fun _ ↦ k.val+1) α data P
      (fun s : Shore ↦ Sigma.fst s) L hRead hL
      (F.newSlitRetainedBoundaryShore f α p k sign (materialSubdivisionCellIndex direction j))
    change Continuous (fun t : I ↦ slitDirectedEdgePath R
      (F.newSlitRetainedBoundaryShore f α p k sign (materialSubdivisionCellIndex direction j),direction) t)
    cases direction
    · exact h
    · exact h.comp unitInterval.continuous_symm
  have hJoin (j l : Child[k]) (h : j.val+1 = l.val) : sub j 1 = sub l 0 := by
    change slitDirectedEdgePath R
      (F.newSlitRetainedBoundaryShore f α p k sign (materialSubdivisionCellIndex direction j),direction) 1 =
      slitDirectedEdgePath R
      (F.newSlitRetainedBoundaryShore f α p k sign (materialSubdivisionCellIndex direction l),direction) 0
    cases direction
    · exact hSame j l h
    · simp only [slitDirectedEdgePath, materialSubdivisionCellIndex, ite_true, Fin.revPerm_apply,
        unitInterval.symm_one, unitInterval.symm_zero]
      have hRev : l.rev.val + 1 = j.rev.val := by
        simp only [Fin.val_rev]
        have hj := j.isLt
        have hl := l.isLt
        omega
      exact (hSame l.rev j.rev hRev).symm
  have hProject (j : Child[k]) (t : I) :
      (sub j t).val.project.val = materialSubdivisionDirectedPath (F.path d) (p (Sum.inr d)) direction j t := by
    rw [F.slitChildPath_eq_directedGraphEdge α d direction j t]
    let i := materialSubdivisionCellIndex direction j
    have h := F.retainedBoundaryShoreLift_project f (fun _ ↦ k.val+1) α data P
      (fun s : Shore ↦ Sigma.fst s) L hRead (F.newSlitRetainedBoundaryShore f α p k sign i)
      (if direction then unitInterval.symm t else t)
    exact h
  exact F.exists_closedSlitShore_of_directedChildren α data d direction sub hContinuous hJoin hProject

end LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily
