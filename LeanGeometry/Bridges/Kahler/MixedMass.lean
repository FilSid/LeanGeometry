module

public import LeanGeometry.Bridges.Kahler.MixedStokes
import LeanGeometry.Geometry.Kahler.Pluriharmonic
import LeanGeometry.Geometry.Kahler.CutoffMass
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-! # Finite mass from a mixed Stokes identity

Compactly supported Hessian tests have zero total mass. This controls
the mass of a test supported up to the singular set when its negative
values are confined to a compact subset of the smooth locus and
derivatives of the regularizing cutoffs cancel.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Matrix MeasureTheory Filter Set
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ComplexOrder Topology

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (n + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms (n + 1) X)}
local notation "V" => (Fin (n + 1) → ℂ)
local notation "J" => realEuclideanModel (n + 1)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
local notation "μ(" a "," h ")" =>
  riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive a h)

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- A signed mixed Hessian test has finite mass if its negative part
is confined to a regular compact and the localization is exact. -/
theorem integrable_mixedDensity_of_cutoff (hw : IsPositiveForm w)
    (B : Fin n → ↥(closedForms (n + 1) X))
    (hB : ∀ i (e : Chart (n + 1) X) z, z ∈ e.val.target → (metricMatrix (B i) e z).PosSemidef)
    (t : FunR) {C : Set X} (hC : IsCompact C)
    (hp : ∀ x, x ∉ C → 0 ≤ mixedDensity w (Fin.cons (ddC _ X t) B) x)
    (q : ℕ → FunR) (hq : ∀ k x, q k x ∈ Icc (0 : ℝ) 1)
    (hc : ∀ k, HasCompactSupport (q k * t))
    (hd : ∀ k x, mixedDensity w (Fin.cons (ddC _ X (q k * t)) B) x =
      q k x * mixedDensity w (Fin.cons (ddC _ X t) B) x)
    (hl : ∀ᵐ x ∂μ(w,hw), mixedDensity w (Fin.cons (ddC _ X t) B) x ≠ 0 →
      Tendsto (fun k ↦ q k x) atTop (𝓝 1)) :
    Integrable (mixedDensity w (Fin.cons (ddC _ X t) B)) μ(w,hw) := by
  have : IsFiniteMeasureOnCompacts μ(w,hw) := riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  let p : FunR := ContMDiffMap.const 1
  have hp' : ddC _ X p = 0 :=
    ddC_zero_of_locally_constant p fun _ ↦ Filter.Eventually.of_forall fun _ ↦ rfl
  have hone (x : X) : p x = 1 := rfl
  refine integrable_of_compact_negative_part (hw.mixedDensity_continuous _) hC hp
    (fun k ↦ q k) hq ?_ ?_ hl
  · intro k
    have hi := hw.integrable_mul_mixedDensity_ddC (μ := μ(w,hw)) B p (q k * t) (.inr (hc k))
    simpa only [hone,one_mul,hd] using hi
  intro k
  have h := hw.integral_mixedDensity_ddC_comm B hB (q k * t) p (hc k)
  rw [hp',(mixedDensity w).map_coord_zero 0 (Fin.cons_zero _ _)] at h
  simpa only [hone,one_mul,hd,Pi.zero_apply,mul_zero,integral_zero] using h.symm

end LeanGeometry.Kahler.IsPositiveForm
