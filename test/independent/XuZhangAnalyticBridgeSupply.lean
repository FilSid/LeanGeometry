import LeanGeometry.Bridges.Kahler.ShrinkerAnalyticFibration
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Function Set
open scoped ContDiff Manifold

local notation "V(" j ")" => (Fin j → ℂ)
local notation "I(" j ")" => 𝓘(ℂ, V(j))
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X] [T3Space X] [ConnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}

example (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) :
    ∃ (d r : ℕ) (π : X → V(d)) (Φ : Flow ℝ X), n = r + d ∧
      Surjective π ∧ IsProperMap π ∧ ContMDiff I(n) I(d) ω π ∧
      (∀ x, Surjective (mfderiv I(n) I(d) π x)) ∧
      (∀ y, IsCompact (π ⁻¹' {y}) ∧ IsConnected (π ⁻¹' {y})) ∧
      π ⁻¹' (regularValues n d π id) = univ ∧
      (∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ) ∧
      (∀ (e : Chart n X) z, z ∈ e.val.target → ∀ j,
        fderiv ℂ (π ∘ e.val.symm) z (hs.positive.chartGradient f e z) j =
          (a : ℂ) * π (e.val.symm z) j) ∧
      (∃! Ψ : Flow ℝ V(d), (∀ t x, π (Φ t x) = Ψ t (π x)) ∧
        (∀ t y, HasHolomorphicGerm id (Ψ t) y) ∧ IsInvariant Ψ (regularValues n d π id)) ∧
      ∃ (_ : ChartedSpace V(r) {x // π x = 0}) (_ : IsManifold I(r) ω {x // π x = 0})
        (T : V(d) × {x // π x = 0} ≃ₜ X),
        ContMDiff (I(d).prod I(r)) I(n) ω T ∧ ContMDiff I(n) (I(d).prod I(r)) ω T.symm ∧
        (∀ y x, π (T (y,x)) = y) ∧ (∀ x, T (0,x) = x.val) := by
  obtain ⟨d, Φ, π, hd, hγ, hp, ho, hhol, -, hdπ, hF, hreg, hgrad, heq, _, _, C, hm,
    _, _, _, T, hT, hT₀, hT₁, hTi⟩ := hs.exists_trivialized_homogeneous_submersion hR
  refine ⟨d, n - d, π, Φ, (Nat.sub_add_cancel hd).symm, ho, hp, hhol, hdπ, hF,
    by rw [hreg, preimage_univ], hγ, hgrad, ?_, C, hm, T, hT₁, hTi, hT, hT₀⟩
  refine ⟨diagonalFlow (fun _ ↦ (a : ℂ)), ⟨heq, diagonalFlow_hasHolomorphicGerm _,
    by rw [hreg]; exact fun _ _ _ ↦ mem_univ _⟩, ?_⟩
  intro Ψ hΨ
  ext t y j
  obtain ⟨x, rfl⟩ := ho y
  exact congrFun ((hΨ.1 t x).symm.trans (heq t x)) j

assert_no_sorry IsKahlerRicciShrinker.exists_trivialized_homogeneous_submersion
#print axioms IsKahlerRicciShrinker.exists_trivialized_homogeneous_submersion
