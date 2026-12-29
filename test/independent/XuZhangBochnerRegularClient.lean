import LeanGeometry.Bridges.Kahler.ShrinkerRegularGeometry
import LeanGeometry.Bridges.Kahler.ShrinkerFibration
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Filter Set Matrix
open scoped Manifold ContDiff RealInnerProductSpace Topology
local notation "V(" k ")" => (Fin k → ℂ)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold 𝓘(ℂ, V(n)) ω X] [ConnectedSpace X] [T3Space X] {w : ↥(closedForms n X)}
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "R" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯

example {f : R} {a : ℝ} (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v, 0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) :
    ∃ (d : ℕ) (Z : X → V(d)) (G p : R) (s r : Fin d → R), d ≤ n ∧
      IsProperMap Z ∧ Function.Surjective Z ∧ (∀ x, p x = G x / a) ∧
      (∀ x, G x = (a / 2) * ∑ i, ‖Z x i‖ ^ 2) ∧
      (∀ i x, s i x = (Z x i).re ∧ r i x = (Z x i).im) ∧
      (∀ i j x, hs.positive.gradientPair (s i) (s j) x = if i = j then 1 else 0) ∧
      (∀ i j x, hs.positive.gradientPair (r i) (r j) x = if i = j then 1 else 0) ∧
      (∀ i j x, hs.positive.gradientPair (s i) (r j) x = 0) ∧
      ∀ (e : Chart n X) (y : E), S y ∈ e.val.target →
        let P := fun x (b : E) ↦ T (((metricMatrix w e (S x))⁻¹ * metricMatrix (ddC n X p) e (S x)) *ᵥ S b)
        let D := fderiv ℂ (Z ∘ e.val.symm) (S y)
        let A := (metricMatrix w e (S y))⁻¹ * metricMatrix (ddC n X p) e (S y)
        A ^ 2 = A ∧ A.trace = (d : ℂ) ∧
        (∀ b, A *ᵥ b = 0 ↔ D b = 0) ∧
        (∀ v, chartRealCovDeriv w e (hs.positive.chartRealGradient p e) y v = P y v) ∧
        (∀ i v, chartRealCovDeriv w e (hs.positive.chartRealGradient (s i) e) y v = 0 ∧
                 chartRealCovDeriv w e (hs.positive.chartRealGradient (r i) e) y v = 0) ∧
        (∀ u v b, chartRealCovDeriv w e (fun x ↦ P x v) y u = P y (chartRealConnection w e y u v) ∧
                  chartRealCurvature w e y u v (P y b) = 0) := by
  obtain ⟨d, Φ, Z, hd, hγ, hπ, ho, -, hh, -, hC, hr, hRate, -, ⟨_, hRad⟩,
    _, -, -, -, -, -, -, hlog, -⟩ := hs.exists_direct_image_submersion hR
  obtain ⟨G, p, s, r, hZ, -, hDs, hDr, hss, hrr, hsr, -, hH, hp, hG, -, -, hgeom⟩ :=
    hs.regular_geometry_with_frame_of_radial_limit hR Φ hγ hd hπ ho hh hr
      (fun y ↦ (hC y).2.2) (fun _ ↦ a) hRate hRad hlog
  refine ⟨d, Z, G, p, s, r, hd, hπ, ho, hp, hG, fun i x ↦ ?_, hss, hrr, hsr, fun e y hy ↦ ?_⟩
  · rw [hZ x i]
    simp
  · obtain ⟨hP, ht, -, -, -, -, hk, -⟩ := (hgeom e).2.1 (S y) hy
    exact ⟨hP, ht, hk, hH e y hy, fun i v ↦ ⟨hDs i e y hy v, hDr i e y hy v⟩,
      (hgeom e).2.2 y hy⟩

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.regular_geometry_with_frame_of_radial_limit
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.regular_geometry_of_radial_limit
#print axioms LeanGeometry.Kahler.IsKahlerRicciShrinker.regular_geometry_with_frame_of_radial_limit
#print axioms LeanGeometry.Kahler.IsKahlerRicciShrinker.regular_geometry_of_radial_limit
