module

public import LeanGeometry.Bridges.Kahler.MixedProjectionNull
import LeanGeometry.Bridges.Kahler.MixedRemoval
import LeanGeometry.Geometry.Kahler.AmbientIntegrable
import LeanGeometry.Geometry.Kahler.ProjectedSupport

/-! # Passing a potential identity through a singular set

For bounded potentials no derivatives near the singular set are
needed. Test with a compact regular cutoff and remove it from both
sides at once. A rank-deficient projection is allowed.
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

/-- The regular weak equation suffices for tests with ambient compact
support once local mass of their Hessians is known. -/
theorem integral_eq_of_ambient_support (hw : IsPositiveForm w)
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] {j : X → Y} (hj : Topology.IsInducing j)
    (u : Y → Fin n → ℂ) (hu : Continuous u)
    (ha : ∀ (e : Chart (n + 1) X) z, z ∈ e.val.target →
      ContDiffAt ℂ ω ((u ∘ j) ∘ e.val.symm) z)
    (P : MvPolynomial (Fin n) ℂ) (hP : P ≠ 0)
    (hz : ∀ z, z ∉ range j → MvPolynomial.eval (u z) P = 0)
    (f : FunR) (hf : ddC _ X f = w) {F : Y → ℝ} (hF : Continuous F)
    (he : ∀ x, F (j x) = f x) {U : Set Y} (hU : IsOpen U)
    (ψ : X → ℝ) (hm : letI : MeasurableSpace X := borel X
      AEStronglyMeasurable ψ (μ(w,hw).restrict (j ⁻¹' U)))
    {M : ℝ} (hb : ∀ x, j x ∈ U → |ψ x| ≤ M)
    (t : FunR) {K : Set Y} (hK : IsCompact K) (hKU : K ⊆ U) (ht : tsupport t ⊆ j ⁻¹' K) :
    let B := fun i ↦ ddC _ X (smoothProjectionSq (u ∘ j) ha i)
    let D := mixedDensity w (Fin.cons (ddC _ X t) B)
    (∀ y ∈ K, IntegrableAtFilter D (comap j (𝓝 y)) μ(w,hw)) →
    (∀ p : FunR, HasCompactSupport p → tsupport p ⊆ j ⁻¹' U →
      (∫ x, ψ x * mixedDensity w (Fin.cons (ddC _ X p) B) x ∂μ(w,hw)) =
        ∫ x, p x * mixedDensity w (Fin.cons w B) x ∂μ(w,hw)) →
    Integrable (fun x ↦ f x * D x) μ(w,hw) ∧
    Integrable (fun x ↦ ψ x * D x) μ(w,hw) ∧
    (∫ x, f x * D x ∂μ(w,hw)) = ∫ x, ψ x * D x ∂μ(w,hw) := by
  intro B D hi hψ
  have hB (i) (e : Chart (n + 1) X) z (hz' : z ∈ e.val.target) :
      (metricMatrix (B i) e z).PosSemidef :=
    posSemidef_metricMatrix_ddC_sq (u ∘ j) i _ (smoothProjectionSq_apply _ ha i)
      e hz' ((ha e z hz').of_le (by simp))
  have hs (x : X) (hx : D x ≠ 0) : j x ∈ K := ht (by
    by_contra h
    exact hx (mixedDensity_ddC_eq_zero B w t h))
  have hD := integrable_of_ambient_support hK hs hi
  have hi₁ : Integrable (fun x ↦ f x * D x) μ(w,hw) := by
    obtain ⟨b,hh⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
    apply integrable_mul_of_support hD hs (hK.isClosed.preimage hj.continuous).measurableSet
      f.contMDiff.continuous.aestronglyMeasurable (B := b)
    intro x hx
    rw [← Real.norm_eq_abs,← he]
    exact hh _ hx
  have hi₂ : Integrable (fun x ↦ ψ x * D x) μ(w,hw) :=
    integrable_mul_of_support hD (fun x hx ↦ hKU (hs x hx))
      (hU.preimage hj.continuous).measurableSet hm hb
  refine ⟨hi₁,hi₂,hw.integral_eq_of_mixed_cutoff B hB f hf ψ hψ t (ht.trans (preimage_mono hKU))
    hi₁ hi₂ (projectionCutoff _ ha P) (projectionCutoff_bounds _ ha P)
    ?_ (mixedDensity_projectionCutoff _ _ ha P t) (hw.ae_tendsto_projectionCutoff _ _ ha P hP)⟩
  intro k
  exact hasCompactSupport_projection hj hK (t := t)
    (fun _ hx ↦ ht (subset_tsupport _ hx)) hu P hz k

end LeanGeometry.Kahler.IsPositiveForm
