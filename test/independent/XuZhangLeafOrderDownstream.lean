module

import LeanGeometry.Bridges.Kahler.ShrinkerRegularGeometry
import LeanGeometry.Bridges.Kahler.ShrinkerJointProjection
import Mathlib.Util.AssertNoSorry

/-! Independent exercise of the original labels, both Hessians, projection and product. -/

open LeanGeometry.Kahler KAWA Matrix Set
open scoped ContDiff Manifold

universe u
attribute [local instance] realEuclideanModel_manifold
local notation "V(" j ")" => (Fin j → ℂ)
local notation "I(" j ")" => 𝓘(ℂ, V(j))
variable {n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X] [T3Space X] [ConnectedSpace X]
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "T" => euclideanModelEquiv n
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯

example {w : ↥(closedForms n X)} {f : FunR} {a : ℝ}
    (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) :
    ∃ (d : ℕ) (π : X → V(d)) (G p : FunR) (s r : Fin d → FunR),
    d ≤ n ∧ IsProperMap π ∧ Function.Surjective π ∧
    (∀ y, IsConnected (π ⁻¹' {y})) ∧
    (∀ x, p x = G x / a) ∧ (∀ x, 2 * p x = ∑ j, ‖π x j‖ ^ 2) ∧
    (∀ (e : Chart n X) y, S y ∈ e.val.target → ∀ v,
      chartRealCovDeriv w e (hs.positive.chartRealGradient p e) y v =
        T (((metricMatrix w e (S y))⁻¹ * metricMatrix (ddC n X p) e (S y)) *ᵥ S v)) ∧
    (∀ x i, π x i = (s i x : ℂ) + Complex.I * (r i x : ℂ)) ∧
    (∀ i (e : Chart n X) y, S y ∈ e.val.target → ∀ v,
      chartRealCovDeriv w e (hs.positive.chartRealGradient (s i) e) y v = 0) ∧
    (∀ i (e : Chart n X) y, S y ∈ e.val.target → ∀ v,
      chartRealCovDeriv w e (hs.positive.chartRealGradient (r i) e) y v = 0) ∧
    (∀ (e : Chart n X) (y : E), S y ∈ e.val.target → ∀ u v b,
      let P := fun x (s : E) ↦
        T (((metricMatrix w e (S x))⁻¹ * metricMatrix (ddC n X p) e (S x)) *ᵥ S s)
      chartRealCovDeriv w e (fun x ↦ P x v) y u = P y (chartRealConnection w e y u v) ∧
      chartRealCurvature w e y u v (P y b) = 0) ∧
    ∃ (M : Type u) (_ : TopologicalSpace M) (_ : T3Space M)
      (_ : CompactSpace M) (_ : ConnectedSpace M) (_ : ChartedSpace V(n - d) M)
      (_ : IsManifold I(n - d) ω M) (b : ↥(closedForms (n - d) M))
      (F : C^∞⟮𝓘(ℝ, V(n - d)), M; ℝ⟯) (σ : Fin n ≃ Fin d ⊕ Fin (n - d))
      (φ : X ≃ₜ V(d) × M) (hb : IsKahlerRicciShrinker b F a),
      IsHolomorphicProduct w b σ φ ∧
      (∀ (g : Chart (n - d) M) z, z ∈ g.val.target →
        ∀ v, 0 ≤ hb.positive.ricci.val g z ![v, Complex.I • v]) ∧
      (∀ x, f x = (a / 2) * ∑ j, ‖(φ x).1 j‖ ^ 2 + F (φ x).2) ∧
      (∀ x, (φ x).1 = π x) ∧ ∀ y, φ '' (π ⁻¹' {y}) = {y} ×ˢ (univ : Set M) := by
  obtain ⟨d, Φ, π, hd, hγ, hπ, ho, -, hh, -, hC, hr, hRate, -, ⟨c, hRad⟩,
    _, -, -, -, -, -, -, hlog, -⟩ := hs.exists_direct_image_submersion hR
  obtain ⟨G, p, s, r, hZ, hI, hDs, hDr, hss, hrr, hsr, hdZ, hHess,
    hpG, hrad, hnorm, -, hgeom⟩ :=
    hs.regular_geometry_with_frame_of_radial_limit hR Φ hγ hd hπ ho hh hr
      (fun y ↦ (hC y).2.2) (fun _ ↦ a) hRate hRad hlog
  exact ⟨d, π, G, p, s, r, hd, hπ, ho, fun y ↦ (hC y).2, hpG, hnorm, hHess, hZ,
    hDs, hDr, fun e ↦ (hgeom e).2.2,
    hs.exists_product_of_parallel_submersion hR s r π hZ hh hI hDs hDr hss hrr hsr hdZ
      ⟨0, (hC 0).1⟩ G p hrad hnorm (fun e z hz ↦ ((hgeom e).2.1 z hz).2.2.1)⟩

example {w : ↥(closedForms n X)} {f : FunR} {a : ℝ}
    (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) :
    ∃ (d : ℕ) (π : X → V(d)), d ≤ n ∧ IsProperMap π ∧ Function.Surjective π ∧
      (∀ x, Function.Surjective (mfderiv I(n) I(d) π x)) ∧
      (∀ y, IsCompact (π ⁻¹' {y}) ∧ IsConnected (π ⁻¹' {y})) := by
  obtain ⟨d, _, π, hd, -, hπ, ho, -, -, hsub, hc, -⟩ := hs.exists_aligned_joint_projection hR
  exact ⟨d, π, hd, hπ, ho, hsub, hc⟩

assert_no_sorry IsKahlerRicciShrinker.regular_geometry_with_frame_of_radial_limit
assert_no_sorry IsKahlerRicciShrinker.exists_product_of_parallel_submersion
assert_no_sorry IsKahlerRicciShrinker.exists_aligned_joint_projection
#print axioms IsKahlerRicciShrinker.regular_geometry_with_frame_of_radial_limit
#print axioms IsKahlerRicciShrinker.exists_direct_image_submersion
#print axioms IsKahlerRicciShrinker.exists_product_of_parallel_submersion
#print axioms IsKahlerRicciShrinker.exists_aligned_joint_projection
