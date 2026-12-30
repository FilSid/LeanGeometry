module

import LeanGeometry.Bridges.Kahler.ShrinkerTorusRegular
import LeanGeometry.Bridges.Kahler.KahlerMomentWeights
import LeanGeometry.Bridges.Kahler.KahlerSymplecticTorus
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA
open scoped Manifold ContDiff

attribute [local instance] KAWA.real_smooth_manifold

variable {n k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X]
    {G : Type*} [TopologicalSpace G] [Group G] [MulAction G X] [ContinuousSMul G X]
    (e : G ≃ₜ* (Fin k → Circle))
local notation "V" => (Fin n → ℂ)
local notation "M" => 𝓘(ℂ, V)
local notation "J" => 𝓘(ℝ, V)
local notation "L" => (Fin k → ℝ)

example (hh : ∀ g : G, ContMDiff M M ω (fun x : X ↦ g • x))
    {p : X} {g : G} (hg : g • p = p) (ξ : L) (b : ℂ) :
    let v := b • torusGenerator e (achart V p) (chartAt V p p) ξ
    (mfderiv J J (fun x : X ↦ g • x) p v : V) = v :=
  mfderiv_smul_torusGenerator e hh hg ξ b

variable [IsTopologicalGroup G] {w : ↥(closedForms n X)}

example (hw : IsPositiveForm w) (hh : ∀ g : G, ContMDiff M M ω (fun x : X ↦ g • x))
    (μ : X → L →L[ℝ] ℝ) (hμ : ContMDiff J 𝓘(ℝ, L →L[ℝ] ℝ) ∞ μ)
    (hm : ∀ ξ : L, ∃ u : C^∞⟮J, X; ℝ⟯, (∀ x, μ x ξ = u x) ∧
      ∀ (q : Chart n X) z, z ∈ q.val.target →
        torusGenerator e q z ξ = Complex.I • hw.chartGradient u q z)
    (p : X) (H : Submodule ℝ L)
    (hH : ∀ ξ, ξ ∈ H ↔ torusGenerator e (achart V p) (chartAt V p p) ξ = 0)
    (ξ : L) (h : ∀ v : V, (∀ g : torusIsotropy e H,
      (mfderiv J J (fun x : X ↦ g • x) p v : V) = v) →
      fderiv ℝ (μ ∘ (chartAt V p).symm) (chartAt V p p) v ξ = 0) :
    ξ ∈ H :=
  hw.torus_moment_mem_of_fixed e hh μ hμ hm p H hH ξ h

example (hw : IsPositiveForm w) (hh : ∀ g : G, ContMDiff M M ω (fun x : X ↦ g • x))
    (μ : X → L →L[ℝ] ℝ) (hμ : ContMDiff J 𝓘(ℝ, L →L[ℝ] ℝ) ∞ μ)
    (hm : ∀ ξ : L, ∃ u : C^∞⟮J, X; ℝ⟯, (∀ x, μ x ξ = u x) ∧
      ∀ (q : Chart n X) z, z ∈ q.val.target →
        torusGenerator e q z ξ = Complex.I • hw.chartGradient u q z)
    (p : X) (H : Submodule ℝ L)
    (hH : ∀ ξ, ξ ∈ H ↔ torusGenerator e (achart V p) (chartAt V p p) ξ = 0)
    (c : PartialDiffeomorph J J X V ∞) (hc : p ∈ c.source) (hc0 : c p = 0)
    (heq : ∀ g : torusIsotropy e H, ∀ x ∈ c.source, g • x ∈ c.source ∧
      c (g • x) = mfderiv J J (fun x : X ↦ g • x) p (c x))
    {a d : ℕ} (T : V ≃L[ℝ] ((Fin a → ℂ) × (Fin d → ℂ)))
    (hT : ∀ v, (T v).2 = 0 ↔ ∀ ξ : H, torusLinearization e hh p H ξ v = 0) :
    ContDiffAt ℝ ∞ (μ ∘ c.symm ∘ T.symm) 0 ∧
      ∀ ξ : L, (∀ y : Fin a → ℂ, fderiv ℝ (μ ∘ c.symm ∘ T.symm) 0 (y, 0) ξ = 0) →
        ξ ∈ H :=
  hw.torus_moment_regular e hh μ hμ hm p H hH c hc hc0 heq T hT

-- Use the actual isotropy, equivariant Darboux chart and zero-weight splitting.
example (hw : IsPositiveForm w) (hh : ∀ g : G, ContMDiff M M ω (fun x : X ↦ g • x))
    (μ : X → L →L[ℝ] ℝ) (hμ : ContMDiff J 𝓘(ℝ, L →L[ℝ] ℝ) ∞ μ)
    (hm : ∀ ξ : L, ∃ u : C^∞⟮J, X; ℝ⟯, (∀ x, μ x ξ = u x) ∧
      ∀ (q : Chart n X) z, z ∈ q.val.target →
        torusGenerator e q z ξ = Complex.I • hw.chartGradient u q z)
    (p : X)
    (hp : ∀ (g : G) (q : Chart n X) z, z ∈ q.val.target →
      ∀ u v, pullbackPairing w (fun x : X ↦ g • x) q z u v = w.val q z ![u,v]) :
    ∃ (c : PartialDiffeomorph J J X V ∞) (a d : ℕ)
      (T : V ≃L[ℝ] ((Fin a → ℂ) × (Fin d → ℂ))),
      p ∈ c.source ∧ c p = 0 ∧ ContDiffAt ℝ ∞ (μ ∘ c.symm ∘ T.symm) 0 ∧
      ∀ ξ : L, (∀ y : Fin a → ℂ, fderiv ℝ (μ ∘ c.symm ∘ T.symm) 0 (y, 0) ξ = 0) →
        torusGenerator e (achart V p) (chartAt V p p) ξ = 0 := by
  let q := achart V p
  have hq : p ∈ q.val.source := mem_chart_source _ _
  let K := (torusGenerator e q (q.val p)).ker
  have hzero (ξ : K) : torusGenerator e q (q.val p) ξ.val = 0 := ξ.property
  have hf := torusIsotropy.smul_eq_self e K hh q hq hzero
  have hr := torusIsotropy.torusFlow_eq_self e K hh q hq hzero
  obtain ⟨c, hc, hc0, heq, -, -⟩ :=
    hw.exists_equivariant_darbouxChart_subgroup e (torusIsotropy e K) hh hp hf
  obtain ⟨a, d, T, -, -, hT⟩ := hw.exists_moment_weights q (q.val.map_source hq)
    (torusLinearization e hh p K) (torusLinearization_commute e hh p K hr)
    (torusLinearization_skew e hh p K hzero hp)
  exact ⟨c, a, d, T, hc, hc0,
    hw.torus_moment_regular e hh μ hμ hm p K (fun _ ↦ Iff.rfl) c hc hc0 heq T hT⟩

assert_no_sorry LeanGeometry.Kahler.mfderiv_smul_torusGenerator
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.torus_moment_mem_of_fixed
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.torus_moment_regular
