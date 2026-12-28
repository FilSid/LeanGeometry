module

public import LeanGeometry.Bridges.Kahler.MixedStokes
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Removing projection cutoffs in a weak potential identity

A mixed test with factors from one projection loses all derivatives of
a cutoff through that projection. On suitable tests one may then remove
the cutoff even when the original potential is only measurable.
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

/-- Equality of two potential tests over the whole regular locus,
given their integrability and equality with the original current on
compactly supported tests. The cutoff limit matters only where the
test density is nonzero. -/
theorem integral_eq_of_mixed_cutoff (hw : IsPositiveForm w)
    (B : Fin n → ↥(closedForms (n + 1) X))
    (hB : ∀ i (e : Chart (n + 1) X) z, z ∈ e.val.target → (metricMatrix (B i) e z).PosSemidef)
    (f : FunR) (hf : ddC _ X f = w) (ψ : X → ℝ) {U : Set X}
    (hψ : ∀ p : FunR, HasCompactSupport p → tsupport p ⊆ U →
      (∫ x, ψ x * mixedDensity w (Fin.cons (ddC _ X p) B) x ∂μ(w,hw)) =
        ∫ x, p x * mixedDensity w (Fin.cons w B) x ∂μ(w,hw))
    (t : FunR) (ht : tsupport t ⊆ U)
    (hi : Integrable (fun x ↦ f x * mixedDensity w (Fin.cons (ddC _ X t) B) x) μ(w,hw))
    (hi' : Integrable (fun x ↦ ψ x * mixedDensity w (Fin.cons (ddC _ X t) B) x) μ(w,hw))
    (q : ℕ → FunR) (hq : ∀ k x, q k x ∈ Icc (0 : ℝ) 1)
    (hc : ∀ k, HasCompactSupport (q k * t))
    (hd : ∀ k x, mixedDensity w (Fin.cons (ddC _ X (q k * t)) B) x =
      q k x * mixedDensity w (Fin.cons (ddC _ X t) B) x)
    (hl : ∀ᵐ x ∂μ(w,hw), mixedDensity w (Fin.cons (ddC _ X t) B) x ≠ 0 →
      Tendsto (fun k ↦ q k x) atTop (𝓝 1)) :
    (∫ x, f x * mixedDensity w (Fin.cons (ddC _ X t) B) x ∂μ(w,hw)) =
      ∫ x, ψ x * mixedDensity w (Fin.cons (ddC _ X t) B) x ∂μ(w,hw) := by
  let D (p : FunR) := mixedDensity w (Fin.cons (ddC _ X p) B)
  have hlim (u : X → ℝ) (hu : Integrable (fun x ↦ u x * D t x) μ(w,hw)) :
      Tendsto (fun k ↦ ∫ x, u x * D (q k * t) x ∂μ(w,hw)) atTop
        (𝓝 (∫ x, u x * D t x ∂μ(w,hw))) := by
    have he (k : ℕ) (x : X) : u x * D (q k * t) x = q k x * (u x * D t x) := by
      unfold D
      rw [hd,mul_left_comm]
    simp_rw [he]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖u x * D t x‖)
      (fun k ↦ (q k).contMDiff.continuous.aestronglyMeasurable.mul hu.aestronglyMeasurable)
      hu.norm ?_ ?_
    · intro k
      filter_upwards with x
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (hq k x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hq k x).2
    filter_upwards [hl] with x hx
    by_cases hx' : D t x = 0
    · simp only [hx',mul_zero]
      exact tendsto_const_nhds
    simpa only [one_mul] using (hx hx').mul_const (u x * D t x)
  apply tendsto_nhds_unique (hlim f hi)
  refine (hlim ψ hi').congr fun k ↦ ?_
  have hs : tsupport (q k * t) ⊆ U :=
    (tsupport_mul_subset_right (f := (q k : X → ℝ)) (g := (t : X → ℝ))).trans ht
  have hst := hw.integral_mixedDensity_ddC_comm B hB (q k * t) f (hc k)
  rw [hf] at hst
  exact (hψ _ (hc k) hs).trans hst

end LeanGeometry.Kahler.IsPositiveForm
