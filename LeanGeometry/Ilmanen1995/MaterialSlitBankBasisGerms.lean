module

public import LeanGeometry.Ilmanen1995.MaterialBankGerms
public import LeanGeometry.Ilmanen1995.MaterialSlitBankBasisInternal

/-! # Centered germ representatives at actual internal slit points -/

namespace LeanGeometry.Ilmanen1995

open Set

/-- The initial radius of the actual radial basis represents one finite
centered family. All sufficiently small connected restrictions come
from that same radial basis. -/
@[expose] public noncomputable def MaterialSlitRadialBankBasis.centeredFamily
    {M : Type*} [TopologicalSpace M] [T2Space M] {A : Set M} {x : M} {m : ℕ}
    (B : MaterialSlitRadialBankBasis A x m) : MaterialCenteredBankFamily A x (Fin m) where
  banks := B.localBanks B.radius_pos le_rfl
  approaches := B.mem_closure_bank B.radius_pos le_rfl
  shrink := B.exists_restriction_in_neighborhood

/-- Every actual internal slit point admits a finite centered family
representing all the germs of the corresponding final face there. -/
public theorem MaterialFaceSlitFamily.exists_centered_finalFace_banks_of_mem_internal_slit
    {M : Type*} [TopologicalSpace M] [T2Space M] {U : Set M}
    [Finite (ConnectedComponents ↥U)] (F : MaterialFaceSlitFamily U) (hU : IsOpen U)
    (f : ConnectedComponents ↥U) {x : M}
    (hx : x ∈ connectedComponentIn U (F.representative f).val)
    (k : Fin (F.cuts f).length) (hCut : x ∈ F.path ⟨f,k⟩ '' Icc 0 1) :
    ∃ m : ℕ, 0 < m ∧ Nonempty (MaterialCenteredBankFamily (F.finalFace f) x (Fin m)) := by
  obtain ⟨m,⟨B⟩⟩ := F.exists_radial_bank_basis_of_mem_internal_slit hU f hx k hCut
  exact ⟨m,B.nonzero,⟨B.centeredFamily⟩⟩

end LeanGeometry.Ilmanen1995
