module

public import LeanGeometry.Ilmanen1995.LiftedRadialInwardProduct

/-! # Inward graph products at arbitrary actual internal boundary visits -/

namespace LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily

open Function Metric Set Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M] [LocallyConnectedSpace M] {U : Set M}
  [Finite (ConnectedComponents ↥U)] (F : MaterialFaceSlitFamily U) (f : ConnectedComponents ↥U)

local notation "I" => Icc (0 : ℝ) 1

/-- At any actual cut-open boundary visit over the interior of its
original face, the signed radial graph product is centered at the
specified visit. The proof constructs a common slit subdivision
that marks this physical point. -/
public theorem exists_lifted_inwardProduct_of_internal_boundary
    (hU : IsOpen U)
    (hLocal : ∀ z : ↥(closure (F.finalFace f)), ∃ J : Type, Finite J ∧
      Nonempty (MaterialCenteredBankFamily (F.finalFace f) z.val J))
    (q : MaterialCutOpen (F.finalFace f)) (hq : q ∈ MaterialCutOpen.boundary (F.finalFace f))
    (hx : q.project.val ∈ connectedComponentIn U (F.representative f).val) :
    ∃ (m : ℕ) (B : MaterialSlitRadialBankBasis (F.finalFace f) q.project.val m)
      (i : Fin m) (r : ℝ),
      let G := slitBankInwardProduct B.base (B.nodes i.castSucc) (B.nodes i.succ)
      let W : Set (ℝ × ℝ) := {w | ‖G w‖ < r ∧ 0 ≤ w.2}
      let U' := MaterialCutOpen.lift (A := F.finalFace f) (B.window r) (B.bank B.radius i)
      2 ≤ m ∧ B.nodes i.succ - B.nodes i.castSucc < 1 ∧ 0 < r ∧ r < B.radius ∧
        IsOpen U' ∧ ∃ H : W ≃ₜ U',
          (∀ w, (H w).val.project.val = B.chart (G w.val)) ∧
          (∀ w, (H w).val ∈ MaterialCutOpen.boundary (F.finalFace f) ↔ w.val.2 = 0) ∧
          ∀ w : W, w.val = 0 → (H w).val = q := by
  let x := q.project.val
  let C := connectedComponentIn U (F.representative f).val
  let V := insert x F.endpoints
  let β : Empty → ℝ → M := Empty.elim
  let Γ := Sum.elim β F.path
  have hC : IsOpen C := hU.connectedComponentIn
  have hCut : ∃ j : Fin (F.cuts f).length, x ∈ F.path ⟨f,j⟩ '' I := by
    change x ∈ frontier (F.finalFace f) at hq
    rw [F.frontier_finalFace f hC] at hq
    exact mem_iUnion.mp (hq.resolve_left fun h ↦ (hC.frontier_eq ▸ h).2 hx)
  obtain ⟨m,p,data⟩ := exists_common_materialIntervalSubdivision Γ V
    (F.finite_endpoints.insert x)
    (by
      rintro (d|d)
      · exact d.elim
      · exact continuousOn_iff_continuous_domRestrict.mpr (F.embedding d.1 d.2).continuous)
    (by
      rintro (d|d)
      · exact d.elim
      · intro t ht u hu htu
        exact congrArg Subtype.val ((F.embedding d.1 d.2).injective
          (a₁ := ⟨t,ht⟩) (a₂ := ⟨u,hu⟩) htu))
    (by
      rintro (d|d) (c|c) hne
      · exact d.elim
      · exact d.elim
      · exact c.elim
      · exact (F.inter_closed_paths_subset_endpoints (fun h ↦ hne (congrArg Sum.inr h))).trans
          (subset_insert _ _))
  exact F.exists_lifted_inwardProduct_of_internal_mark β data f hU (fun j ↦ j.elim)
    hx (mem_insert _ _) hCut hLocal q rfl

end LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily
