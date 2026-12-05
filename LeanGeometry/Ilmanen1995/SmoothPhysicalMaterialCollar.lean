module

public import LeanGeometry.Ilmanen1995.PhysicalMaterialCollar
public import LeanGeometry.Ilmanen1995.SmoothStrictMaterialInward
import all LeanGeometry.Ilmanen1995.PhysicalMaterialCollar

/-! # The material collar for a smoothly chosen field of inward directions -/

namespace LeanGeometry.Ilmanen1995

open Set Function Filter Topology
open scoped NNReal unitInterval ContDiff

variable {X : Type*} [TopologicalSpace X] {p : X → ℂ} {V : Set X}

/-- The established local-lift construction applies to any strict
material direction field with a local physical Lipschitz readout. -/
public theorem exists_physical_material_collar_with_field [T2Space X] [CompactSpace X]
    (hp : Continuous p) (hV : IsOpen V) (hInj : InjOn p V)
    (hGraph : ∀ x ∉ V, Nonempty (PhysicalBoundaryGraph p V x))
    (v : ↥Vᶜ → ℂ)
    (hInward : ∀ x, IsStrictMaterialInward p V x.val (v x))
    (hLocal : ∀ x, ∃ (K : ℝ≥0) (f : ℂ → ℂ), LipschitzWith K f ∧
      v =ᶠ[𝓝 x] f ∘ (p ∘ Subtype.val)) :
    ∃ a : I, 0 < a ∧ a < 1 ∧
      ∃ c : ↥Vᶜ × I → X,
        IsClosedEmbedding c ∧ IsOpen (c '' ((univ : Set ↥Vᶜ) ×ˢ Iio (1 : I))) ∧
        (∀ b, c (b,0) = b.val) ∧
        (∀ b t, p (c (b,t)) = p b.val + (inwardDepth a t).val • v b) ∧
        ∀ b t, 0 < t → c (b,t) ∈ V := by
  let : CompactSpace ↥Vᶜ := isCompact_iff_compactSpace.mp hV.isClosed_compl.isCompact
  apply exists_global_inward_collar_of_local_lifts p V hInj Subtype.val Subtype.val_injective
    (fun z ↦ p z.1.val + z.2.val • v z.1)
  intro x
  obtain ⟨G⟩ := hGraph x.val x.property
  obtain ⟨r,η,hr,hrG,hη,hMargin⟩ := G.exists_transverse_secant_of_strictMaterialInward (hInward x)
  obtain ⟨H,_,hVert,_⟩ := G.exists_regraph_at_vertical_on
    (a := (G.linear.symm (v x)).1) (b := (G.linear.symm (v x)).2) hr hrG hη hMargin
  obtain ⟨K,f,hf,hF⟩ := hLocal x
  have he : G.linear ((G.linear.symm (v x)).1,(G.linear.symm (v x)).2) = v x :=
    G.linear.apply_symm_apply _
  exact exists_local_lift_of_vertical_physicalBoundaryGraph hp v x H (hVert.trans he) hf hF

/-- The same actual collar can be constructed with local smooth material
readouts and a direction constant near each of a prescribed finite set
of abstract boundary visits. -/
public theorem exists_smooth_physical_material_collar [T2Space X] [CompactSpace X]
    (hp : Continuous p) (hV : IsOpen V) (hInj : InjOn p V)
    (hGraph : ∀ x ∉ V, Nonempty (PhysicalBoundaryGraph p V x))
    (marks : Set ↥Vᶜ) (hFinite : marks.Finite) :
    ∃ v : ↥Vᶜ → ℂ, Continuous v ∧
      (∀ x, IsStrictMaterialInward p V x.val (v x)) ∧
      (∀ x, ∃ (K : ℝ≥0) (f : ℂ → ℂ), ContDiff ℝ ∞ f ∧ LipschitzWith K f ∧
        v =ᶠ[𝓝 x] f ∘ (p ∘ Subtype.val)) ∧
      (∀ x ∈ marks, v =ᶠ[𝓝 x] fun _ ↦ v x) ∧
      ∃ a : I, 0 < a ∧ a < 1 ∧
        ∃ c : ↥Vᶜ × I → X,
          IsClosedEmbedding c ∧ IsOpen (c '' ((univ : Set ↥Vᶜ) ×ˢ Iio (1 : I))) ∧
          (∀ b, c (b,0) = b.val) ∧
          (∀ b t, p (c (b,t)) = p b.val + (inwardDepth a t).val • v b) ∧
          ∀ b t, 0 < t → c (b,t) ∈ V := by
  obtain ⟨v,hv,hIn,hLocal,hConst⟩ := exists_strictMaterialInward_smooth_field hp hV hGraph marks hFinite
  have hLip (x : ↥Vᶜ) :
      ∃ (K : ℝ≥0) (f : ℂ → ℂ), LipschitzWith K f ∧
        v =ᶠ[𝓝 x] f ∘ (p ∘ Subtype.val) := by
    obtain ⟨K,f,_,hf,hEq⟩ := hLocal x
    exact ⟨K,f,hf,hEq⟩
  exact ⟨v,hv,hIn,hLocal,hConst,
    exists_physical_material_collar_with_field hp hV hInj hGraph v hIn hLip⟩

end LeanGeometry.Ilmanen1995
