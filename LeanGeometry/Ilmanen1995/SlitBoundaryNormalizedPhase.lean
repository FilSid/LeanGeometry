module

public import LeanGeometry.Ilmanen1995.SlitBoundarySingleCircle

/-! # Normalized circle phase with literal directed edge parameters -/

namespace LeanGeometry.Ilmanen1995

open Set Function Topology
open scoped unitInterval

/-- The unit phase of the actual single occurrence cycle preserves every
oriented interval. Its zero and terminal values keep the genuine
successor identification in the occurrence space. -/
public theorem exists_normalized_singleBoundary_phase
    {D : Type*} [Finite D] [TopologicalSpace D] [DiscreteTopology D]
    (next : Equiv.Perm D) (hOne : Nat.card (EdgeSideOrbit next) = 1) :
    ∃ (n : ℕ), 0 < n ∧ ∃ index : Fin n ≃ D,
      ∃ phase : AddCircle (1 : ℝ) ≃ₜ SlitBoundaryOccurrence next,
        (∀ i, index (finRotate n i) = next (index i)) ∧
        ∀ i (t : I), phase ((((i.val : ℝ) + t.val) / (n : ℝ) : ℝ) : AddCircle (1 : ℝ)) =
          slitBoundaryPoint next (index i) t := by
  classical
  obtain ⟨hs,⟨o⟩⟩ := Nat.card_eq_one_iff_unique.mp hOne
  have hAll (w : SlitBoundaryOccurrence next) : slitBoundaryCycle next w = o :=
    hs.elim _ _
  have hSide (i : D) : edgeSideOrbitOf next i = o := hs.elim _ _
  obtain ⟨n,hn,j,H,hNext,hExact⟩ := exists_slitBoundary_cycle_homeomorph_addCircle next o
  have hUniv : {w : SlitBoundaryOccurrence next | slitBoundaryCycle next w = o} = univ :=
    eq_univ_of_forall hAll
  let all : SlitBoundaryOccurrence next ≃ₜ {w // slitBoundaryCycle next w = o} :=
    (Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr hUniv.symm)
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  let scale : AddCircle (1 : ℝ) ≃ₜ AddCircle (n : ℝ) :=
    AddCircle.homeomorphAddCircle (1 : ℝ) (n : ℝ) one_ne_zero hnR
  let order := j.trans (Equiv.subtypeUnivEquiv hSide)
  let phase := (scale.trans H.symm).trans all.symm
  refine ⟨n,hn,order,phase,hNext,?_⟩
  intro i t
  have he : scale ((((i.val : ℝ) + t.val) / (n : ℝ) : ℝ) : AddCircle (1 : ℝ)) =
      (((i.val : ℝ) + t.val : ℝ) : AddCircle (n : ℝ)) := by
    rw [show scale = AddCircle.homeomorphAddCircle (1 : ℝ) (n : ℝ) one_ne_zero hnR from rfl,
      AddCircle.homeomorphAddCircle_apply_mk,inv_one,one_mul,div_mul_cancel₀ _ hnR]
  change all.symm (H.symm (scale _)) = _
  rw [he,← hExact i t,H.symm_apply_apply]
  rfl

end LeanGeometry.Ilmanen1995
