module

public import LeanGeometry.Bridges.Kahler.ShrinkerCoverComplete
public import LeanGeometry.Geometry.Kahler.RicciShrinker
public import LeanGeometry.Geometry.Kahler.ShrinkerCoverMaps

/-!
# Complete Kähler–Ricci shrinkers on covering spaces

Lift the Kähler form and potential in the induced analytic atlas. The
Ricci form and the soliton equation are local in these charts, and
completeness passes to the covering by the Riemannian length metric.
-/

public section

namespace LeanGeometry.Kahler

open KAWA Bundle
open scoped ContDiff Manifold

attribute [local instance] realEuclideanModel_manifold

variable {n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [T3Space Y]
    {p : Y → X} (hp : IsCoveringMap p)
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}

local notation "V" => (Fin n → ℂ)
local notation "J" => realEuclideanModel n
local notation "L" => IsCoveringMap.isLocalHomeomorph hp
local notation "CY" => IsLocalHomeomorph.chartedSpaceComap (H := V) L
local notation "MY" => IsLocalHomeomorph.isManifold_chartedSpaceComap (I := 𝓘(ℂ, V)) (n := ω) L

/-- The lifted positive form is complete in its own Riemannian length metric. -/
theorem isCompleteMetric_liftClosed (hw : IsPositiveForm w) (hc : IsCompleteMetric w) :
    letI := CY
    letI := MY
    IsCompleteMetric (liftClosed L w) := by
  let := CY
  let := MY
  obtain ⟨gX, hinner, hcomplete⟩ := hc
  let b := liftClosed L w
  let hb := positive_liftClosed L hw
  let gY := realMetricOfPositive b hb
  refine ⟨gY, realMetricOfPositive_inner b hb, ?_⟩
  have hi (y : Y) (u v : TangentSpace J y) :
      gY.inner y u v = gX.inner (p y) (mfderiv J J p y u) (mfderiv J J p y v) := by
    have hY : gY.inner = realMetricAt b := realMetricOfPositive_inner b hb
    rw [hY, hinner]
    exact realMetricAt_liftClosed L w y u v
  exact completeSpace_of_isometric_cover hp
    (IsLocalHomeomorph.contMDiff_chartedSpaceComap L) hi hcomplete

/-- A complete Kähler–Ricci shrinker lifts to a complete shrinker at the same scale. -/
theorem IsKahlerRicciShrinker.lift_cover (hs : IsKahlerRicciShrinker w f a) :
    letI := CY
    letI := MY
    IsKahlerRicciShrinker (liftClosed L w) (liftPotential L f) a := by
  let := CY
  let := MY
  refine ⟨positive_liftClosed L hs.positive, isCompleteMetric_liftClosed hp hs.positive hs.complete,
    hs.scale_pos, holomorphic_liftPotential L hs.positive f hs.holomorphic, ?_⟩
  rw [ricci_liftClosed L hs.positive, ddC_liftPotential L f, ← map_add, hs.equation, map_smul]

/-- Nonnegative Ricci curvature passes to the lifted complete shrinker. -/
theorem IsKahlerRicciShrinker.ricci_nonneg_lift_cover (hs : IsKahlerRicciShrinker w f a)
    (hRic : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : V,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) :
    letI := CY
    letI := MY
    ∀ (e : Chart n Y) z, z ∈ e.val.target → ∀ v : V,
      0 ≤ (hs.lift_cover hp).positive.ricci.val e z ![v, Complex.I • v] := by
  let := CY
  let := MY
  have hr : (hs.lift_cover hp).positive.ricci = liftClosed L hs.positive.ricci :=
    ricci_liftClosed L hs.positive
  intro e z hz v
  rw [hr, liftClosed_apply L _ e hz]
  exact hRic _ _ (coverBaseChart_target L e hz) v

end LeanGeometry.Kahler
