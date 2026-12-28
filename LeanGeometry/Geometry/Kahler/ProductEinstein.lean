module

public import LeanGeometry.Geometry.Kahler.ConstantScalar
public import LeanGeometry.Geometry.Kahler.ProductShrinker
public import LeanGeometry.Geometry.Kahler.ProductScalar

/-! # Constant scalar curvature in a holomorphic product

Combine the Ricci and scalar calculations with the restricted shrinker.
In particular no sign assumption on the ambient Ricci tensor is needed
once the metric is split.
-/

public section
namespace LeanGeometry.Kahler.IsHolomorphicProduct

open KAWA
open scoped Manifold ContDiff

local notation "V(" n ")" => (Fin n → ℂ)
variable {n m k : ℕ} {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]
  [ChartedSpace V(n) X] [ChartedSpace V(m) N]
  [IsManifold 𝓘(ℂ, V(n)) ω X] [IsManifold 𝓘(ℂ, V(m)) ω N]
  [T3Space X] [T3Space N] [CompactSpace N]
  {w : ↥(closedForms n X)} {b : ↥(closedForms m N)}
  {σ : Fin n ≃ Fin k ⊕ Fin m} {φ : X ≃ₜ V(k) × N}
  {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {c a : ℝ}

/-- The given compact factor is Einstein, and the potential is constant
on each connected component of each slice. -/
theorem einstein_factor (h : IsHolomorphicProduct w b σ φ)
    (hs : IsKahlerRicciShrinker w f a) (hb : IsPositiveForm b)
    (hc : ∀ x, hs.positive.scalar x = c) :
    hb.ricci = a • b ∧ ∀ z y, ∃ d : ℝ, ∀ q ∈ connectedComponent y, f (φ.symm (z,q)) = d := by
  have hsc (y : N) : scalarCurvature b hb y = c := by
    have hh := h.scalar_eq hs.positive hb (φ.symm (0,y))
    rw [hc, φ.apply_symm_apply, hb.scalar_eq] at hh
    exact hh.symm
  have hslice (z : V(k)) : hb.ricci = a • b ∧
      ∀ y, ∃ d : ℝ, ∀ q ∈ connectedComponent y, f (φ.symm (z,q)) = d := by
    obtain ⟨F,hF,hsh⟩ := h.shrinker_slice hs hb z
    have he := hsh.equation
    rw [IsPositiveForm.ricci_eq] at he
    obtain ⟨he',hc'⟩ := einstein_of_constant_scalar hb he hsc
    refine ⟨by rwa [hb.ricci_eq], fun y ↦ ?_⟩
    obtain ⟨d,hd⟩ := hc' y
    exact ⟨d,fun q hq ↦ (hF q).symm.trans (hd q hq)⟩
  exact ⟨(hslice 0).1, fun z ↦ (hslice z).2⟩

end LeanGeometry.Kahler.IsHolomorphicProduct
