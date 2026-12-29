module

public import LeanGeometry.Geometry.Kahler.RicciShrinker
public import LeanGeometry.LinearAlgebra.DiracExterior
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Smooth polyvector fields in holomorphic coordinates

On a chart the indices are the increasing exterior monomials.
The transition law uses the entire exterior representation of the
holomorphic differential. Zero extension away from each open target
keeps chartwise evaluation faithful.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Exterior Filter
open scoped ContDiff Manifold Topology

noncomputable section

local notation "V(" n ")" => (Fin n → ℂ)
local notation "W(" n ")" => (Finset (Fin n) → ℂ)
variable (n : ℕ) (X : Type*) [TopologicalSpace X] [ChartedSpace V(n) X]

/-- Smooth sections of all exterior powers of the holomorphic tangent bundle. -/
@[expose] def polyvectorFields : Submodule ℂ (Chart n X → V(n) → W(n)) where
  carrier := {u |
    (∀ e z, z ∉ e.val.target → u e z = 0) ∧
    (∀ e z, z ∈ e.val.target → ContDiffAt ℝ ∞ (u e) z) ∧
    ∀ e q z, z ∈ e.val.target → e.val.symm z ∈ q.val.source →
      u q (q.val (e.val.symm z)) =
        lift (LinearMap.toMatrix' (fderiv ℂ (q.val ∘ e.val.symm) z).toLinearMap) *ᵥ u e z}
  zero_mem' := by
    exact ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ contDiffAt_const, fun _ _ _ _ _ ↦ by simp⟩
  add_mem' := by
    intro u v hu hv
    refine ⟨fun e z hz ↦ ?_, fun e z hz ↦ (hu.2.1 e z hz).add (hv.2.1 e z hz),
      fun e q z hz hx ↦ ?_⟩
    · simp only [Pi.add_apply, hu.1 e z hz, hv.1 e z hz, add_zero]
    · simp only [Pi.add_apply, hu.2.2 e q z hz hx, hv.2.2 e q z hz hx, mulVec_add]
  smul_mem' := by
    intro c u hu
    refine ⟨fun e z hz ↦ ?_, fun e z hz ↦ (hu.2.1 e z hz).const_smul c,
      fun e q z hz hx ↦ ?_⟩
    · simp only [Pi.smul_apply, hu.1 e z hz, smul_zero]
    · simp only [Pi.smul_apply, hu.2.2 e q z hz hx, mulVec_smul]

variable {n X} {w : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯

/-- Smooth polyvectors with specified metric and weight data, for the
weighted inner product on a compact manifold. -/
@[expose] def PolySection (_hw : IsPositiveForm w) (_f : FunR) := ↥(polyvectorFields n X)
  deriving AddCommGroup, Module ℂ

namespace PolySection

variable {hw : IsPositiveForm w} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}

/-- Local representative in the increasing exterior basis. -/
@[expose] def coeff (u : PolySection hw f) : Chart n X → V(n) → W(n) :=
  (show ↥(polyvectorFields n X) from u).val

theorem coeff_mem (u : PolySection hw f) : u.coeff ∈ polyvectorFields n X :=
  (show ↥(polyvectorFields n X) from u).property

/-- Assemble compatible local representatives into a section. -/
@[expose] def ofCoeff (hw : IsPositiveForm w) (f : FunR)
    (u : Chart n X → V(n) → W(n)) (hu : u ∈ polyvectorFields n X) : PolySection hw f :=
  (⟨u, hu⟩ : ↥(polyvectorFields n X))

@[simp] theorem coeff_ofCoeff (hw : IsPositiveForm w) (f : FunR)
    (u : Chart n X → V(n) → W(n)) (hu : u ∈ polyvectorFields n X) :
    (ofCoeff hw f u hu).coeff = u := rfl

@[simp] theorem coeff_zero : (0 : PolySection hw f).coeff = 0 := rfl

@[simp] theorem coeff_add (u v : PolySection hw f) : (u + v).coeff = u.coeff + v.coeff := rfl

@[simp] theorem coeff_sub (u v : PolySection hw f) : (u - v).coeff = u.coeff - v.coeff := rfl

@[simp] theorem coeff_smul (c : ℂ) (u : PolySection hw f) : (c • u).coeff = c • u.coeff := rfl

theorem smooth (u : PolySection hw f) (e : Chart n X) {z : V(n)} (hz : z ∈ e.val.target) :
    ContDiffAt ℝ ∞ (u.coeff e) z := u.coeff_mem.2.1 e z hz

theorem change (u : PolySection hw f) (e q : Chart n X) {z : V(n)} (hz : z ∈ e.val.target)
    (hx : e.val.symm z ∈ q.val.source) :
    u.coeff q (q.val (e.val.symm z)) =
      lift (LinearMap.toMatrix' (fderiv ℂ (q.val ∘ e.val.symm) z).toLinearMap) *ᵥ u.coeff e z :=
  u.coeff_mem.2.2 e q z hz hx

theorem change_eventually (u : PolySection hw f) (e q : Chart n X) {z : V(n)}
    (hz : z ∈ e.val.target) (hx : e.val.symm z ∈ q.val.source) :
    ∀ᶠ y in 𝓝 z, u.coeff q (q.val (e.val.symm y)) =
      lift (LinearMap.toMatrix' (fderiv ℂ (q.val ∘ e.val.symm) y).toLinearMap) *ᵥ u.coeff e y := by
  filter_upwards [e.val.open_target.eventually_mem hz, (e.val.continuousAt_symm hz).eventually
    (q.val.open_source.eventually_mem hx)] with y hy hy'
  exact u.change e q hy hy'

@[ext] theorem ext {u v : PolySection hw f}
    (h : ∀ (e : Chart n X) z, z ∈ e.val.target → u.coeff e z = v.coeff e z) : u = v := by
  change (show ↥(polyvectorFields n X) from u) = (show ↥(polyvectorFields n X) from v)
  refine Subtype.ext (funext fun e ↦ funext fun z ↦ ?_)
  by_cases hz : z ∈ e.val.target
  · exact h e z hz
  exact (u.coeff_mem.1 e z hz).trans (v.coeff_mem.1 e z hz).symm

/-- The two parity subspaces are indexed by 0 and 1. -/
@[expose] def grade (hw : IsPositiveForm w) (f : FunR) (b : ℕ) : Submodule ℂ (PolySection hw f) where
  carrier := {u | ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ I : Finset (Fin n),
    I.card % 2 ≠ b → u.coeff e z I = 0}
  zero_mem' := fun _ _ _ _ _ ↦ rfl
  add_mem' := by
    intro u v hu hv e z hz I hI
    simp only [coeff_add, Pi.add_apply, hu e z hz I hI, hv e z hz I hI, add_zero]
  smul_mem' := by
    intro c u hu e z hz I hI
    simp only [coeff_smul, Pi.smul_apply, hu e z hz I hI, smul_zero]

end PolySection
end
end LeanGeometry.Kahler
