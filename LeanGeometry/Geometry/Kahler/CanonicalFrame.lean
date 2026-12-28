module

public import LeanGeometry.Geometry.Kahler.ConeContraction
public import LeanGeometry.Geometry.Complex.ChartJacobian
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Selecting an anticanonical eigensection and passing to its dual

The finite family of weight components of a generating section, its
transformation under the ambient flow and closedness of the zero sets
are inputs. The vertex can be singular. Only the reciprocal and its
infinitesimal character need holomorphic charts on the regular locus.
-/

public section

open Topology

/-- A component nonzero at the vertex is nonzero everywhere by backward
contraction. Each component may have a different character. -/
theorem Flow.exists_nowhere_zero_eigensection {Y : Type*} [TopologicalSpace Y]
    (Ψ : Flow ℝ Y) {d : ℕ} {ι : Y → Fin d → ℂ} {o : Y} {α : Fin d → ℝ}
    (hι : IsInducing ι) (ho : ι o = 0) (hα : ∀ i, 0 < α i)
    (hscale : ∀ y t i, ι (Ψ t y) i = (Real.exp (α i * t) : ℂ) * ι y i)
    {E : Y → Type*} [∀ y, AddCommMonoid (E y)] [∀ y, Module ℂ (E y)]
    {I : Type*} [Fintype I] (σ : I → ∀ y, E y)
    (L : ∀ t y, E y →ₗ[ℂ] E (Ψ t y)) (r : I → ℝ) (hv : ∑ i, σ i o ≠ 0)
    (hc : ∀ i, IsClosed {y | σ i y = 0})
    (he : ∀ i t y, σ i (Ψ t y) = (Real.exp (r i * t) : ℂ) • L t y (σ i y)) :
    ∃ i, ∀ y, σ i y ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, σ i o ≠ 0 := by
    by_contra! h
    exact hv (Finset.sum_eq_zero fun j _ ↦ h j)
  have hinv : IsInvariant Ψ {y | σ i y = 0} := by
    intro t y hy
    change σ i y = 0 at hy
    change σ i (Ψ t y) = 0
    rw [he, hy, _root_.map_zero, smul_zero]
  have h := Ψ.eq_empty_of_invariant_of_vertex_notMem hι ho hα hscale (hc i) hinv hi
  refine ⟨i, fun y hy ↦ ?_⟩
  have hm : y ∈ {y | σ i y = 0} := hy
  rw [h] at hm
  exact hm

namespace LeanGeometry.Kahler

open KAWA
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)

/-- Inverting the coefficients of a nonvanishing holomorphic section of
the m-th anticanonical power gives a frame of the m-th canonical power. -/
theorem canonical_frame_of_anticanonical (m : ℕ) (s : Chart n X → V → ℂ)
    (hs : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (s e) z)
    (hn : ∀ (e : Chart n X) z, z ∈ e.val.target → s e z ≠ 0)
    (hc : ∀ (e g : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ g.val.source →
      s e z * chartJac e g z ^ m = s g (g.val (e.val.symm z))) :
    (∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (s e)⁻¹ z) ∧
    (∀ (e : Chart n X) z, z ∈ e.val.target → (s e)⁻¹ z ≠ 0) ∧
    ∀ (e g : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ g.val.source →
      (s e)⁻¹ z = (s g)⁻¹ (g.val (e.val.symm z)) * chartJac e g z ^ m := by
  refine ⟨fun e z hz ↦ (hs e z hz).inv (hn e z hz),
    fun e z hz ↦ inv_ne_zero (hn e z hz), ?_⟩
  intro e g z hz hx
  have he := hn e z hz
  have hg := hn g _ (g.val.map_source hx)
  simp only [Pi.inv_apply]
  field_simp
  exact (hc e g z hz hx).symm

/-- Inversion changes the signs of both the infinitesimal weight and
the Jacobian term. Here U is the ordinary gradient in the chart. -/
theorem canonical_eigen_of_anticanonical (m : ℕ) (r : ℝ) (s : V → ℂ) (U : V → V)
    {z : V} (hs : DifferentiableAt ℂ s z) (hn : s z ≠ 0)
    (he : fderiv ℂ s z (U z) - (m : ℂ) *
      (LinearMap.toMatrix' (fderiv ℂ U z).toLinearMap).trace * s z = (r : ℂ) * s z) :
    fderiv ℂ s⁻¹ z (U z) + (m : ℂ) *
      (LinearMap.toMatrix' (fderiv ℂ U z).toLinearMap).trace * s⁻¹ z =
        ((-r : ℝ) : ℂ) * s⁻¹ z := by
  have hd := (hasDerivAt_inv hn).comp_hasFDerivAt z hs.hasFDerivAt
  rw [show fderiv ℂ s⁻¹ z = _ from hd.fderiv, _root_.smul_apply,
    smul_eq_mul, Pi.inv_apply, Complex.ofReal_neg, sub_eq_iff_eq_add.mp he]
  field_simp
  ring

end LeanGeometry.Kahler
