module

public import LeanGeometry.Bridges.Kahler.MixedMass
public import LeanGeometry.Bridges.Kahler.MixedProjectionNull
import LeanGeometry.Geometry.Kahler.ProjectedSupport

/-! # Mass of a semipositive Hessian near an exceptional fibre

A compact ambient cutoff is locally constant away from a shell.
A second cutoff factors through the projection and excludes the
singular part of that shell. The remaining negative terms therefore
stay in a compact subset of the regular part.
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

/-- Local mass over the ambient point y for a single projection.
The conclusion includes neighbourhoods meeting the singular locus. -/
theorem integrableAtFilter_projection (hw : IsPositiveForm w)
    {Y : Type*} [TopologicalSpace Y] {j : X → Y} (hj : Topology.IsInducing j) {y : Y}
    (u : Y → Fin n → ℂ) (hu : Continuous u)
    (ha : ∀ (e : Chart (n + 1) X) z, z ∈ e.val.target →
      ContDiffAt ℂ ω ((u ∘ j) ∘ e.val.symm) z)
    (P : MvPolynomial (Fin n) ℂ) (hP : P ≠ 0)
    (hz : ∀ z, z ∉ range j → MvPolynomial.eval (u z) P = 0)
    (ζ : Y → ℝ) (hζ : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ (ζ ∘ j))
    (hk : IsCompact (tsupport ζ)) (hζ₁ : ∀ᶠ z in 𝓝 y, ζ z = 1)
    (ρ : (Fin n → ℂ) → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ z, 0 ≤ ρ z)
    (hρ₁ : ∀ᶠ z in 𝓝 y, ρ (u z) = 1) {C : Set X} (hC : IsCompact C)
    (hs : ∀ x, x ∉ C → ρ (u (j x)) ≠ 0 →
      (∀ᶠ z in 𝓝 (j x), ζ z = 1) ∨ (∀ᶠ z in 𝓝 (j x), ζ z = 0))
    (t : FunR) (ht : ∀ (e : Chart (n + 1) X) z, z ∈ e.val.target →
      (metricMatrix (ddC _ X t) e z).PosSemidef) :
    IntegrableAtFilter (mixedDensity w
      (Fin.cons (ddC _ X t) (fun i ↦ ddC _ X (smoothProjectionSq (u ∘ j) ha i))))
      (comap j (𝓝 y)) μ(w,hw) := by
  let B := fun i ↦ ddC _ X (smoothProjectionSq (u ∘ j) ha i)
  have hB (i) (e : Chart (n + 1) X) z (hz' : z ∈ e.val.target) :
      (metricMatrix (B i) e z).PosSemidef :=
    posSemidef_metricMatrix_ddC_sq (u ∘ j) i _ (smoothProjectionSq_apply _ ha i)
      e hz' ((ha e z hz').of_le (by simp))
  have hn : ∀ x, 0 ≤ mixedDensity w (Fin.cons (ddC _ X t) B) x := by
    apply hw.mixedDensity_nonneg
    intro i
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · rw [Fin.cons_zero]
      exact ht
    rw [Fin.cons_succ]
    exact hB k
  let Z : FunR := ⟨ζ ∘ j,hζ⟩
  let R : FunR := ⟨ρ ∘ (u ∘ j),contMDiff_comp_projection (u ∘ j) ρ hρ ha⟩
  let T := R * (Z * t)
  have hp (x : X) (hx : x ∉ C) : 0 ≤ mixedDensity w (Fin.cons (ddC _ X T) B) x := by
    have he := mixedDensity_cutoff w (u ∘ j) (fun e z h ↦ (ha e z h).of_le (by simp))
      (smoothProjectionSq _ ha) (smoothProjectionSq_apply _ ha)
      (Z * t) R ρ (hρ.of_le (by simp)) (fun _ ↦ rfl) x
    unfold T
    rw [he]
    change 0 ≤ ρ (u (j x)) * _
    by_cases hx' : ρ (u (j x)) = 0
    · rw [hx',zero_mul]
    apply mul_nonneg (hρ₀ _)
    rcases hs x hx hx' with h | h
    · have he' : (⇑(Z * t) : X → ℝ) =ᶠ[𝓝 x] t := by
        filter_upwards [hj.continuous.continuousAt.eventually h] with z h'
        exact show ζ (j z) * t z = t z by rw [h',one_mul]
      rw [mixedDensity_ddC_congr B w he']
      exact hn _
    have he' : x ∉ tsupport (Z * t) := by
      apply notMem_tsupport_iff_eventuallyEq.mpr
      filter_upwards [hj.continuous.continuousAt.eventually h] with z h'
      exact show ζ (j z) * t z = 0 by rw [h',zero_mul]
    rw [mixedDensity_ddC_eq_zero B w _ he']
  have hc (k : ℕ) : HasCompactSupport (projectionCutoff (u ∘ j) ha P k * T) := by
    apply hasCompactSupport_projection hj hk (t := T) _ hu P hz k
    intro x hx
    exact subset_tsupport ζ (left_ne_zero_of_mul (right_ne_zero_of_mul
      (show ρ (u (j x)) * (ζ (j x) * t x) ≠ 0 from hx)))
  have hi := hw.integrable_mixedDensity_of_cutoff B hB T hC hp (projectionCutoff _ ha P)
    (projectionCutoff_bounds _ ha P) hc (mixedDensity_projectionCutoff _ _ ha P T)
    (hw.ae_tendsto_projectionCutoff _ _ ha P hP)
  obtain ⟨U,hU,ho,hy⟩ := mem_nhds_iff.mp (hζ₁.and hρ₁)
  refine ⟨j ⁻¹' U,preimage_mem_comap (ho.mem_nhds hy),
    hi.integrableOn.congr_fun ?_ (ho.preimage hj.continuous).measurableSet⟩
  intro x hx
  refine mixedDensity_ddC_congr B w (p := T) (q := t) ?_
  filter_upwards [(ho.preimage hj.continuous).eventually_mem hx] with z hz'
  change ρ (u (j z)) * (ζ (j z) * t z) = t z
  rw [(hU hz').1,(hU hz').2,one_mul,one_mul]

end LeanGeometry.Kahler.IsPositiveForm
