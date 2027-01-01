module

public import LeanGeometry.Ilmanen1995.Theorem1LimitCuts
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-! # Restricting an adjusted comparison to the two full excised domains

Ilmanen (1995), §4, pp. 24–25. First apply the level adjustments on the
limit surface, then the comparison with the material surface. Containment
of both full cuts in the comparison domains ensures that restricting the
composition identifies the entire open cuts, including every component.
-/

namespace LeanGeometry.Ilmanen1995

open Function Set TopologicalSpace
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [TopologicalSpace N] [ChartedSpace Plane N] {V : Opens N} {U : Opens M}

private theorem restrict_comparison (d : Diffeomorph IP IP V U ∞)
    (B : Opens N) (C : Opens M) (hB : B ≤ V) (hC : C ≤ U)
    (hm : ∀ y : V, (d y).val ∈ C ↔ y.val ∈ B) :
    OpenPartsDiffeomorphic (C : Set M) (B : Set N) := by
  let i : B → V := fun y ↦ ⟨y.val, hB y.property⟩
  let j : C → U := fun x ↦ ⟨x.val, hC x.property⟩
  have hi : ContMDiff IP IP ∞ i :=
    (ContMDiff.subtypeVal_comp_iff V i).mp contMDiff_subtype_val
  have hj : ContMDiff IP IP ∞ j :=
    (ContMDiff.subtypeVal_comp_iff U j).mp contMDiff_subtype_val
  have hf := contMDiff_subtype_val.comp (d.contMDiff.comp hi)
  have hf' := contMDiff_subtype_val.comp (d.symm.contMDiff.comp hj)
  let g : Diffeomorph IP IP B C ∞ :=
    { toFun := fun y ↦ ⟨(d (i y)).val, (hm _).mpr y.property⟩
      invFun := fun x ↦ ⟨(d.symm (j x)).val, (hm _).mp (by
        rw [d.apply_symm_apply]
        exact x.property)⟩
      left_inv := fun y ↦ Subtype.ext
        (congrArg (Subtype.val : V → N) (d.symm_apply_apply (i y)))
      right_inv := fun x ↦ Subtype.ext
        (congrArg (Subtype.val : U → M) (d.apply_symm_apply (j x)))
      contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff C _).mp hf
      contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff B _).mp hf' }
  exact ⟨C.isOpen, B.isOpen, ⟨g.symm⟩⟩

/-- Compare the entire material and limit preimages when the level adjustment
preserves the comparison domain. The auxiliary map `F` is used only on `V`. -/
public theorem OpenPartsDiffeomorphic.of_adjustment {E : Type*} [TopologicalSpace E]
    {X : M → E} {G F : N → E} {A : Set E}
    (d : Diffeomorph IP IP V U ∞) (e : Diffeomorph IP IP N N ∞)
    (hd : ∀ y : V, F y.val = X (d y).val)
    (hV : G ⁻¹' A ⊆ V) (hU : X ⁻¹' A ⊆ U)
    (hfix : ∀ x ∉ V, e x = x ∧ e.symm x = x)
    (hmatch : ∀ z ∈ V, F (e z) ∈ A ↔ G z ∈ A)
    (hX : Continuous X) (hG : Continuous G) (hA : IsOpen A) :
    OpenPartsDiffeomorphic (X ⁻¹' A) (G ⁻¹' A) := by
  have hiff (z : N) : z ∈ V ↔ e z ∈ V := by
    constructor
    · intro hz
      by_contra hn
      have heq := (e.symm_apply_apply z).symm.trans (hfix _ hn).2
      exact hn (heq ▸ hz)
    · intro hz
      by_contra hn
      exact hn ((hfix _ hn).1 ▸ hz)
  let f : Diffeomorph IP IP V V ∞ := e.subtype hiff
  refine restrict_comparison (f.trans d) ⟨_, hA.preimage hG⟩ ⟨_, hA.preimage hX⟩ hV hU ?_
  intro y
  change X (d (f y)).val ∈ A ↔ G y.val ∈ A
  rw [← hd]
  unfold f
  rw [e.subtype_apply_coe]
  exact hmatch y.val y.property

/-- Pull the whole open preimage back along a change of parametrizing surface.
In particular the two manifolds may live in different universes. -/
public theorem OpenPartsDiffeomorphic.preimage_comp_diffeomorph {E : Type*}
    (e : Diffeomorph IP IP N M ∞) {X : M → E} {A : Set E} (h : IsOpen (X ⁻¹' A)) :
    OpenPartsDiffeomorphic (X ⁻¹' A) ((X ∘ e) ⁻¹' A) := by
  let B : Opens N := ⟨(X ∘ e) ⁻¹' A, h.preimage e.continuous⟩
  let C : Opens M := ⟨X ⁻¹' A, h⟩
  have hiff (z : N) : z ∈ B ↔ e z ∈ C := Iff.rfl
  exact ⟨C.isOpen, B.isOpen, ⟨(e.subtype hiff).symm⟩⟩

end LeanGeometry.Ilmanen1995
