module

public import LeanGeometry.Ilmanen1995.AtlasPolarCoordinates
public import LeanGeometry.Ilmanen1995.SliceIndex
public import LeanGeometry.Ilmanen1995.RadialBandIntegral

/-! # Common winding on the actual atlas levels in a material annulus

Ilmanen (1995), Lemma 12. Transport all levels using the same smooth
parametrization, while allowing independent choices of reference planes.
-/

namespace LeanGeometry.Ilmanen1995.EmbeddedShrinkerChartAtlas

open Filter Function Set Topology TopologicalSpace Metric MeasureTheory
open scoped ContDiff Manifold ENNReal

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "J" => Ioc (0 : ℝ) (2 * Real.pi)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : EmbeddedShrinkerChartAtlas E) {q : E} {R a b K s : ℝ} {U : Opens A.manifold}
    {g : Plane → U}

/-- A smooth periodic chart of an open band induces regular traversals
of the exact material preimages of all spherical cuts. -/
public theorem regular_of_polar_coordinates {b₀ : ℝ}
    (hg : ContMDiffOn IP IP ∞ (Subtype.val ∘ g) (Ioo b₀ R ×ˢ univ))
    (hi : ∀ p ∈ Ioo b₀ R ×ˢ univ, Injective (mfderiv IP IP (Subtype.val ∘ g) p))
    (hr : ∀ p ∈ Ioo b₀ R ×ˢ univ, ‖A.immersion (g p) - q‖ = p.1)
    (hp : ∀ s, Periodic (fun t ↦ g (s,t)) (2 * Real.pi))
    (hb : BijOn g (Ioo b₀ R ×ˢ J) univ) (hs : s ∈ Ioo b₀ R) :
    let γ := fun t ↦ (g (s,t) : A.manifold)
    ContMDiff IR IP ∞ γ ∧ Periodic γ (2 * Real.pi) ∧
      (∀ t, Injective (mfderiv IR IP γ t)) ∧ BijOn γ J (U ∩ A.immersion ⁻¹' sphere q s) ∧
      ∀ t, ‖A.immersion (γ t) - q‖ = s := by
  intro γ
  let i : ℝ → Plane := fun t ↦ (s,t)
  have hsm : ContMDiff IR IP ∞ i := (contDiff_const.prodMk contDiff_id).contMDiff
  have hg' (t) : ContMDiffAt IP IP ∞ (Subtype.val ∘ g) (i t) :=
    hg.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hs,trivial⟩)
  have hγ : ContMDiff IR IP ∞ γ := fun t ↦ (hg' t).comp t (hsm t)
  have hγi (t) : Injective (mfderiv IR IP γ t) := by
    change Injective (mfderiv IR IP ((Subtype.val ∘ g) ∘ i) t)
    rw [mfderiv_comp t ((hg' t).mdifferentiableAt (by simp))
      (hsm.mdifferentiableAt (by simp))]
    have hi' : Injective (mfderiv IR IP i t) := by
      have he := mfderiv_comp t (differentiableAt_snd.mdifferentiableAt (𝕜 := ℝ))
        (hsm.mdifferentiableAt (by simp))
      change mfderiv IR IR id t = _ at he
      rw [mfderiv_id] at he
      intro x y hxy
      exact (DFunLike.congr_fun he x).trans
        ((congrArg (mfderiv IP IR Prod.snd (i t)) hxy).trans (DFunLike.congr_fun he y).symm)
    exact (hi _ ⟨hs,trivial⟩).comp hi'
  have hγr (t) : ‖A.immersion (γ t) - q‖ = s := hr (s,t) ⟨hs,trivial⟩
  refine ⟨hγ, (fun t ↦ congrArg Subtype.val (hp s t)), hγi, ?_, hγr⟩
  refine ⟨fun t _ ↦ ⟨(g (s,t)).2, mem_sphere.mpr ((dist_eq_norm _ _).trans (hγr t))⟩, ?_, ?_⟩
  · intro t ht u hu he
    exact congrArg Prod.snd (hb.injOn (x₁ := (s,t)) (x₂ := (s,u))
      ⟨hs,ht⟩ ⟨hs,hu⟩ (Subtype.ext he))
  · intro x hx
    obtain ⟨⟨z,t⟩,hz,he⟩ := hb.surjOn (mem_univ (⟨x,hx.1⟩ : U))
    have he' : (g (z,t) : A.manifold) = x := congrArg Subtype.val he
    have hz' : ‖A.immersion (g (z,t)) - q‖ = z := hr (z,t) ⟨hz.1,trivial⟩
    rw [he', ← dist_eq_norm, mem_sphere.mp hx.2] at hz'
    subst z
    exact ⟨t,hz.2,he'⟩

/-- The uniform traversal estimate applies to each of the polar traversals. -/
public theorem winding_of_polar_coordinates {b₀ : ℝ}
    (hg : ContMDiffOn IP IP ∞ (Subtype.val ∘ g) (Ioo b₀ R ×ˢ univ))
    (hi : ∀ p ∈ Ioo b₀ R ×ˢ univ, Injective (mfderiv IP IP (Subtype.val ∘ g) p))
    (hr : ∀ p ∈ Ioo b₀ R ×ˢ univ, ‖A.immersion (g p) - q‖ = p.1)
    (hp : ∀ s, Periodic (fun t ↦ g (s,t)) (2 * Real.pi))
    (hb : BijOn g (Ioo b₀ R ×ˢ J) univ) (hs : s ∈ Ioo b₀ R)
    (hw : A.HasBoundedTraversalWindings q s K a b U) :
    let γ := fun t ↦ (g (s,t) : A.manifold)
    (∫ t in (0 : ℝ)..(2 * Real.pi), ‖deriv (A.immersion ∘ γ) t‖) ≤ K * s ∧
    ∃ (P : Submodule ℝ E) (e : P ≃ₗᵢ[ℝ] ℂ) (k : ℤ),
      Pᗮ = TauCeti.normalSubspace IP A.immersion (γ 0) ∧
      HasSliceWinding A.immersion (U ∩ A.immersion ⁻¹' sphere q s) q (sliceProjection e)
        s (2 * Real.pi) (2 * ((a + b)^2 + b^2)) γ k := by
  obtain ⟨hγ,hper,hγi,hbij,hγr⟩ :=
    A.regular_of_polar_coordinates hg hi hr hp hb hs
  exact hw.2 _ _ hγ hper hγi hbij (fun t ↦ (g (s,t)).2) hγr

end LeanGeometry.Ilmanen1995.EmbeddedShrinkerChartAtlas
