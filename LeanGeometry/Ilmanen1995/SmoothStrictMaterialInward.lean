module

public import LeanGeometry.Ilmanen1995.SmoothPhysicalInwardDirectionField
public import LeanGeometry.Ilmanen1995.StrictMaterialInward
import LeanGeometry.Ilmanen1995.PhysicalBoundaryGraphSwitchLocal
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Smooth inward directions on the actual physical boundary visits -/

namespace LeanGeometry.Ilmanen1995

open Set Filter Function Topology
open scoped NNReal ContDiff

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  {p : X → ℂ} {V : Set X}

/-- At any selected boundary visit, a prescribed strict inward vector
remains strictly inward on a whole neighborhood of that same visit.
Regraphing in the direction of the vector identifies the neighborhood. -/
public theorem exists_strictMaterialInward_smooth_field_with_prescribed
    (hp : Continuous p) (hV : IsOpen V)
    (hGraph : ∀ x ∉ V, Nonempty (PhysicalBoundaryGraph p V x))
    (marks : Set ↥Vᶜ) (hFinite : marks.Finite) (direction : ↥Vᶜ → ℂ)
    (hDirection : ∀ x ∈ marks, IsStrictMaterialInward p V x.val (direction x)) :
    ∃ v : ↥Vᶜ → ℂ, Continuous v ∧
      (∀ x, IsStrictMaterialInward p V x.val (v x)) ∧
      (∀ x, ∃ (K : ℝ≥0) (f : ℂ → ℂ), ContDiff ℝ ∞ f ∧ LipschitzWith K f ∧
        v =ᶠ[𝓝 x] f ∘ (p ∘ Subtype.val)) ∧
      ∀ x ∈ marks, v =ᶠ[𝓝 x] fun _ ↦ direction x := by
  let : CompactSpace ↥Vᶜ := isCompact_iff_compactSpace.mp hV.isClosed_compl.isCompact
  apply exists_inwardDirection_with_prescribed_local_physical_smooth
    (p ∘ Subtype.val) (hp.comp continuous_subtype_val)
    (fun x ↦ {v | IsStrictMaterialInward p V x.val v}) marks hFinite direction
  · exact fun _ _ _ hu hv ↦ hu.add hv
  · exact fun _ _ _ ha hv ↦ hv.smul ha
  · intro x
    obtain ⟨G⟩ := hGraph x.val x.property
    classical
    by_cases hx : x ∈ marks
    · obtain ⟨r,η,hr,hrG,hη,hMargin⟩ :=
        G.exists_transverse_secant_of_strictMaterialInward (hDirection x hx)
      obtain ⟨H,_,hVert,_⟩ := G.exists_regraph_at_vertical_on
        (a := (G.linear.symm (direction x)).1) (b := (G.linear.symm (direction x)).2)
        hr hrG hη hMargin
      have he : H.linear (0,1) = direction x := hVert.trans (G.linear.apply_symm_apply _)
      refine ⟨Subtype.val ⁻¹' H.patch,H.patch_open.preimage continuous_subtype_val,
        H.center_mem,?_,direction x,fun _ ↦ rfl,?_⟩
      · intro y hy z hz hzEq
        exact Subtype.ext (H.injOn_patch hy hz hzEq)
      · intro y hy
        exact he ▸ H.strictMaterialInward_vertical hy
    · refine ⟨Subtype.val ⁻¹' G.patch,G.patch_open.preimage continuous_subtype_val,
        G.center_mem,?_,G.linear (0,1),fun hs ↦ (hx hs).elim,?_⟩
      · intro y hy z hz hzEq
        exact Subtype.ext (G.injOn_patch hy hz hzEq)
      · exact fun _ hy ↦ G.strictMaterialInward_vertical hy

/-- There is one smooth-readout strict inward field whose value is
constant on a neighborhood of every finitely selected actual visit. -/
public theorem exists_strictMaterialInward_smooth_field
    (hp : Continuous p) (hV : IsOpen V)
    (hGraph : ∀ x ∉ V, Nonempty (PhysicalBoundaryGraph p V x))
    (marks : Set ↥Vᶜ) (hFinite : marks.Finite) :
    ∃ v : ↥Vᶜ → ℂ, Continuous v ∧
      (∀ x, IsStrictMaterialInward p V x.val (v x)) ∧
      (∀ x, ∃ (K : ℝ≥0) (f : ℂ → ℂ), ContDiff ℝ ∞ f ∧ LipschitzWith K f ∧
        v =ᶠ[𝓝 x] f ∘ (p ∘ Subtype.val)) ∧
      ∀ x ∈ marks, v =ᶠ[𝓝 x] fun _ ↦ v x := by
  classical
  let G (x : ↥Vᶜ) := (hGraph x.val x.property).some
  let direction (x : ↥Vᶜ) : ℂ := (G x).linear (0,1)
  have hDirection (x : ↥Vᶜ) (_ : x ∈ marks) : IsStrictMaterialInward p V x.val (direction x) :=
    (G x).strictMaterialInward_vertical (G x).center_mem
  obtain ⟨v,hv,hStrict,hSmooth,hMarks⟩ :=
    exists_strictMaterialInward_smooth_field_with_prescribed hp hV hGraph marks hFinite
      direction hDirection
  refine ⟨v,hv,hStrict,hSmooth,?_⟩
  intro x hx
  have he : v x = direction x := (hMarks x hx).self_of_nhds
  rw [he]
  exact hMarks x hx

end LeanGeometry.Ilmanen1995
