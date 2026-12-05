module

public import LeanGeometry.Ilmanen1995.MaterialClosedShoreOccurrenceReadout
import Mathlib.Topology.Connected.Clopen

/-! # A constant relabeling of two actual open shore catalogues -/

namespace LeanGeometry.Ilmanen1995

open Function Set Topology

/-- Two finite continuous enumerations of the same points, injective at
each parameter on a connected interval, differ by a single relabeling.
This identifies actual lifts without guessing the signs of their labels
from their common physical projection. -/
public theorem exists_equiv_of_continuous_finite_catalogs
    {B C X Y : Type*} [TopologicalSpace X] [ConnectedSpace X] [TopologicalSpace Y] [T2Space Y]
    [Finite C] (P : B → X → Y) (Q : C → X → Y) (x₀ : X)
    (hP : ∀ b, Continuous (P b)) (hQ : ∀ c, Continuous (Q c))
    (hPinj : ∀ x, Injective (fun b ↦ P b x)) (hQinj : ∀ x, Injective (fun c ↦ Q c x))
    (hSame : ∀ x, range (fun b ↦ P b x) = range (fun c ↦ Q c x)) :
    ∃ e : B ≃ C, ∀ b x, P b x = Q (e b) x := by
  classical
  have hAt (b : B) : ∃ c : C, P b x₀ = Q c x₀ := by
    have hb := hSame x₀ ▸ mem_range_self (f := fun b ↦ P b x₀) b
    obtain ⟨c,hc⟩ := hb
    exact ⟨c,hc.symm⟩
  choose matchLabel hMatch using hAt
  have hInj : Injective matchLabel := by
    intro b b' h
    apply hPinj x₀
    exact (hMatch b).trans (h ▸ (hMatch b').symm)
  have hSurj : Surjective matchLabel := by
    intro c
    obtain ⟨b,hb⟩ := (hSame x₀).symm ▸ mem_range_self (f := fun c ↦ Q c x₀) c
    exact ⟨b,hQinj x₀ ((hMatch b).symm.trans hb)⟩
  refine ⟨Equiv.ofBijective matchLabel ⟨hInj,hSurj⟩,?_⟩
  intro b x
  change P b x = Q (matchLabel b) x
  let S (c : C) := {t : X | P b t = Q c t}
  have hCl (c : C) : IsClosed (S c) := isClosed_eq (hP b) (hQ c)
  have hCover (t : X) : ∃ c, t ∈ S c := by
    obtain ⟨c,hc⟩ := hSame t ▸ mem_range_self (f := fun b ↦ P b t) b
    exact ⟨c,hc.symm⟩
  have hCompl : (S (matchLabel b))ᶜ = ⋃ c : {c : C // c ≠ matchLabel b}, S c.val := by
    ext t
    constructor
    · intro h
      obtain ⟨c,hc⟩ := hCover t
      exact mem_iUnion.mpr ⟨⟨c,fun h' ↦ h (h' ▸ hc)⟩,hc⟩
    · intro h
      obtain ⟨c,hc⟩ := mem_iUnion.mp h
      exact fun he ↦ c.property (hQinj t (hc.symm.trans he))
  have hOpen : IsOpen (S (matchLabel b)) := isClosed_compl_iff.mp
    (hCompl.symm ▸ isClosed_iUnion_of_finite (fun c : {c : C // c ≠ matchLabel b} ↦ hCl c.val))
  have hUniv : S (matchLabel b) = univ :=
    IsClopen.eq_univ ⟨hCl _,hOpen⟩ ⟨x₀,hMatch b⟩
  exact (hUniv.symm ▸ mem_univ x : x ∈ S (matchLabel b))

end LeanGeometry.Ilmanen1995
