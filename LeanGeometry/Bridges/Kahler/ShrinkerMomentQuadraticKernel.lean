module

public import LeanGeometry.Bridges.Kahler.ShrinkerMomentQuadraticLinearization
public import LeanGeometry.Bridges.Kahler.ShrinkerTorusIsotropyTangent

/-! # Common kernel of the infinitesimal isotropy representation -/

public section
namespace LeanGeometry.Kahler

open KAWA
open scoped ContDiff Manifold

attribute [local instance] KAWA.real_smooth_manifold

variable {n k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X]
    {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [MulAction G X] [ContinuousSMul G X]
local notation "V" => (Fin n → ℂ)
local notation "J" => 𝓘(ℝ, V)

/-- The common kernel of the linearized generators consists precisely of the
vectors fixed by the tangent action of the compact subgroup they generate. -/
theorem torusLinearization_eq_zero_iff (e : G ≃ₜ* (Fin k → Circle))
    (hh : ∀ g : G, ContMDiff 𝓘(ℂ, V) 𝓘(ℂ, V) ω (fun x : X ↦ g • x))
    (p : X) (H : Submodule ℝ (Fin k → ℝ))
    (hzero : ∀ ξ : H, torusGenerator e (achart V p) (chartAt V p p) ξ.val = 0) (v : V) :
    (∀ ξ : H, torusLinearization e hh p H ξ v = 0) ↔
      ∀ g : torusIsotropy e H, (mfderiv J J (fun x : X ↦ g • x) p v : V) = v := by
  have hfix := torusIsotropy.smul_eq_self e H hh (achart V p) (mem_chart_source _ p) hzero
  have hf := torusIsotropy.torusFlow_eq_self e H hh (achart V p) (mem_chart_source _ p) hzero
  rw [torusIsotropy.mfderiv_eq_self_iff_hasDerivAt_zero e H hh hfix v]
  exact forall_congr' fun ξ ↦ by
    have hd := hasDerivAt_torusLinearization e hh p H hf ξ v
    exact ⟨fun h ↦ h ▸ hd, fun h ↦ hd.unique h⟩

end LeanGeometry.Kahler
