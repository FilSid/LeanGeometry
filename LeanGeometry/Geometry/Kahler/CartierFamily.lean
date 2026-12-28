module

public import LeanGeometry.Geometry.Kahler.CanonicalCoefficients
public import LeanGeometry.Geometry.Kahler.CartierFiber
import LeanGeometry.Geometry.Kahler.CartierWeights

/-! # From an equivariant Cartier module to a generating family

The chart coefficient maps describe the restriction of the affine
module to the smooth locus. They do not specify a section, its zero
set, or a weight. The pullback on sections is semilinear over the
pullback of functions. Its inverse induces the forward fibre map.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Topology
open scoped ContDiff

variable {n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X] {G : Type*} [CommGroup G]
    {R M : Type*} [CommRing R] [Algebra ℂ R]
    [AddCommGroup M] [Module ℂ M] [Module R M]

/-- Local coefficients of sections of the anticanonical power on
the smooth locus. The determinant in the pullback identity occurs on
the right since sections are contravariant tensors. -/
structure CartierCharts (m : ℕ) (j : X → Y) (Φ : Flow ℝ X) (Ψ : Flow ℝ Y)
    (χ : Y → R →ₐ[ℂ] ℂ) (δ : ℝ → G) (B : G →* Module.End ℂ M) where
  coeff : Chart n X → Y → M →ₗ[ℂ] ℂ
  linear : ∀ e y (a : R) s, coeff e y (a • s) = χ y a • coeff e y s
  nonzero : ∀ (e : Chart n X) x, x ∈ e.val.source → coeff e (j x) ≠ 0
  holomorphic : ∀ s (e : Chart n X) z, z ∈ e.val.target →
    ContDiffAt ℂ ω (fun w ↦ coeff e (j (e.val.symm w)) s) z
  overlap : ∀ (e g : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ g.val.source →
    ∀ s, coeff e (j (e.val.symm z)) s * chartJac e g z ^ m = coeff g (j (e.val.symm z)) s
  pullback : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ t,
    Φ t (e.val.symm z) ∈ e.val.source →
      let F := e.val ∘ Φ t ∘ e.val.symm
      ∀ s, coeff e (Ψ t (j (e.val.symm z))) s =
        (LinearMap.toMatrix' (fderiv ℂ F z).toLinearMap).det ^ m *
          coeff e (j (e.val.symm z)) (B (δ t) s)

variable [IsScalarTower ℂ R M] [Module.Invertible R M]
    {m : ℕ} {j : X → Y} {Φ : Flow ℝ X} {Ψ : Flow ℝ Y}
    {χ : Y → R →ₐ[ℂ] ℂ} {δ : ℝ → G} {B : G →* Module.End ℂ M}

private theorem exists_transport (A : G →* (R →ₐ[ℂ] R))
    (hact : ∀ y t a, χ (Ψ t y) a = χ y (A (δ t) a))
    (hsemi : ∀ g (a : R) s, B g (a • s) = A g a • B g s) (t : ℝ) (y : Y) :
    ∃ L : CartierFiber M (χ y) →ₗ[ℂ] CartierFiber M (χ (Ψ t y)),
      ∀ s, L (CartierFiber.eval M (χ y) s) =
        CartierFiber.eval M (χ (Ψ t y)) (B ((δ t)⁻¹) s) := by
  let T := (CartierFiber.eval M (χ (Ψ t y))).comp (B ((δ t)⁻¹))
  have hT (a : R) (s : M) : T (a • s) = χ y a • T s := by
    simp only [T, LinearMap.comp_apply, hsemi, CartierFiber.eval_smul, hact]
    rw [← AlgHom.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  obtain ⟨L, hL, _⟩ := CartierFiber.exists_lift (χ y) T hT
  exact ⟨L, hL⟩

/-- Construct a finite family generating at the vertex from an invertible
module with finite character expansions of section orbits under the
complexified torus `G`. The dilation `δ t` is the group element
corresponding to time `t` of the ambient flow. Closed zero sets and fibre
covariance are consequences of the module action. -/
theorem CartierCharts.exists_anticanonicalFamily (C : CartierCharts (n := n) m j Φ Ψ χ δ B)
    (A : G →* (R →ₐ[ℂ] R)) (o : Y)
    (hc : ∀ a, Continuous (fun y ↦ χ y a))
    (hact : ∀ y t a, χ (Ψ t y) a = χ y (A (δ t) a))
    (hsemi : ∀ g (a : R) s, B g (a • s) = A g a • B g s)
    (horbit : ∀ s : M, ∃ (S : Finset (G →* ℂ)) (u : (G →* ℂ) → M),
      (∀ g, B g s = ∑ ξ ∈ S, ξ g • u ξ) ∧
      (∀ ξ ∈ S, ∃ r : ℝ, ∀ t, ξ (δ t) = (Real.exp (r * t) : ℂ))) :
    ∃ (N : ℕ) (r : Fin N → ℝ) (D : AnticanonicalFamily (n := n)
      m j Φ Ψ o (fun y ↦ CartierFiber M (χ y)) r),
      (∀ i, ∃ s : M, ∀ y, D.σ i y = CartierFiber.eval M (χ y) s) ∧
      (∀ e y s, D.T e y (CartierFiber.eval M (χ y) s) = C.coeff e y s) := by
  obtain ⟨s, hs⟩ := CartierFiber.exists_ne_zero M (χ o)
  obtain ⟨S, u, hu, hr⟩ := horbit s
  obtain ⟨N, v, r, hv, he⟩ := exists_eigensections_of_character_expansion B δ s S u hu hr
  choose L hL using exists_transport A hact hsemi
  choose T hT hi using fun e y ↦ CartierFiber.exists_lift (χ y) (C.coeff e y) (C.linear e y)
  refine ⟨N, r, {
    σ := fun i y ↦ CartierFiber.eval M (χ y) (v i)
    L := L
    T := T
    generates := ?_
    closed := fun i ↦ CartierFiber.isClosed_zero χ hc (v i)
    covariance := ?_
    injective := fun e x hx ↦ hi e (j x) (C.nonzero e x hx)
    holomorphic := ?_
    overlap := ?_
    action := ?_ }, fun i ↦ ⟨v i, fun _ ↦ rfl⟩, hT⟩
  · rw [← map_sum, hv]
    exact hs
  · intro i t y
    rw [← map_smul, ← map_smul, ← he, hL, ← mul_apply_eq_comp, ← map_mul,
      inv_mul_cancel, map_one]
    rfl
  · intro i e z hz
    simp only [hT]
    exact C.holomorphic (v i) e z hz
  · intro e g z hz hg u
    obtain ⟨s, rfl⟩ := CartierFiber.eval_surjective M _ u
    rw [hT, hT]
    exact C.overlap e g z hz hg s
  · intro e z hz t ht F u
    obtain ⟨s, rfl⟩ := CartierFiber.eval_surjective M _ u
    rw [hL, hT, hT, C.pullback e z hz t ht, ← mul_apply_eq_comp, ← map_mul,
      mul_inv_cancel, map_one]
    rfl

end LeanGeometry.Kahler
