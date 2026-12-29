import LeanGeometry.Bridges.Kahler.ShrinkerSubmersionProduct
import LeanGeometry.Bridges.Kahler.ShrinkerRegularGeometry
import LeanGeometry.Bridges.Kahler.ShrinkerFibration
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Set
open scoped Manifold ContDiff
universe u
local notation "V(" k ")" => (Fin k → ℂ)
local notation "I(" k ")" => 𝓘(ℂ, V(k))
variable {n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold I(n) ω X] [ConnectedSpace X] [T3Space X] {w : ↥(closedForms n X)}
local notation "R" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)

example {f : R} {a : ℝ} (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v, 0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) :
    ∃ (d : ℕ) (Z : X → V(d)) (s r : Fin d → R), d ≤ n ∧
      IsProperMap Z ∧ Function.Surjective Z ∧
      (∀ i x, s i x = (Z x i).re ∧ r i x = (Z x i).im) ∧
      (∀ i (e : Chart n X) y, S y ∈ e.val.target → ∀ v,
        chartRealCovDeriv w e (hs.positive.chartRealGradient (s i) e) y v = 0 ∧
        chartRealCovDeriv w e (hs.positive.chartRealGradient (r i) e) y v = 0) ∧
      ∃ (M : Type u) (_ : TopologicalSpace M) (_ : T3Space M)
        (_ : CompactSpace M) (_ : ConnectedSpace M) (_ : ChartedSpace V(n - d) M)
        (_ : IsManifold I(n - d) ω M) (b : ↥(closedForms (n - d) M))
        (F : C^∞⟮𝓘(ℝ, V(n - d)), M; ℝ⟯) (σ : Fin n ≃ Fin d ⊕ Fin (n - d))
        (φ : X ≃ₜ V(d) × M) (hb : IsKahlerRicciShrinker b F a),
        (∀ x, (φ x).1 = Z x) ∧
        (∀ y, φ '' (Z ⁻¹' {y}) = {y} ×ˢ (univ : Set M)) ∧
        IsHolomorphicProduct w b σ φ ∧
        (∀ (g : Chart (n - d) M) z, z ∈ g.val.target →
          ∀ v, 0 ≤ hb.positive.ricci.val g z ![v, Complex.I • v]) ∧
        ∀ x, f x = (a / 2) * ∑ j, ‖(φ x).1 j‖ ^ 2 + F (φ x).2 := by
  obtain ⟨d, Φ, Z, hd, hγ, hπ, ho, -, hh, -, hC, hr, hRate, -, ⟨_, hRad⟩,
    _, -, -, -, -, -, -, hlog, -⟩ := hs.exists_direct_image_submersion hR
  obtain ⟨G, p, s, r, hZ, hI, hDs, hDr, hss, hrr, hsr, hdZ, -, -, hG, hn, -, hgeom⟩ :=
    hs.regular_geometry_with_frame_of_radial_limit hR Φ hγ hd hπ ho hh hr
      (fun y ↦ (hC y).2.2) (fun _ ↦ a) hRate hRad hlog
  obtain ⟨M, t, h3, hc, hconn, C, hm, b, F, σ, φ, hb, hprod, hRic, hpot, hfst, hslice⟩ :=
    hs.exists_product_of_parallel_submersion hR s r Z hZ hh hI hDs hDr hss hrr hsr hdZ
      ⟨0, (hC 0).1⟩ G p hG hn (fun e z hz ↦ ((hgeom e).2.1 z hz).2.2.1)
  refine ⟨d, Z, s, r, hd, hπ, ho, fun i x ↦ ?_,
    fun i e y hy v ↦ ⟨hDs i e y hy v, hDr i e y hy v⟩, M, t, h3, hc, hconn, C, hm,
    b, F, σ, φ, hb, hfst, hslice, hprod, hRic, hpot⟩
  rw [hZ x i]
  simp

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.exists_product_of_parallel_submersion
#print axioms LeanGeometry.Kahler.IsKahlerRicciShrinker.exists_product_of_parallel_submersion
