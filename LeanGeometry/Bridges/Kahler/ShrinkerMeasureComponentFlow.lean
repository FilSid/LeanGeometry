module

public import LeanGeometry.Bridges.Kahler.ShrinkerMeasureProposition
public import LeanGeometry.Bridges.Kahler.ShrinkerMeasureComponents
import LeanGeometry.Bridges.Kahler.ShrinkerMeasureFlow
import LeanGeometry.Bridges.Kahler.GradientFlow

/-! # The common projected measure on the component quotient

The quotient action exists without injectivity of the ambient coordinates.
Its homothety law on the common measure extends to all real times.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Set Function Topology MeasureTheory
open Real (exp)
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ENNReal
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
attribute [local instance] realEuclideanModel_manifold
variable {Y : Type*} [TopologicalSpace Y]

/-- A measure scaling law for the forward pullbacks of a flow also
holds for its backward pullbacks, without any finiteness assumption. -/
theorem measure_scaling_of_nonnegative_time [MeasurableSpace Y] [BorelSpace Y]
    (Ψ : Flow ℝ Y) (μ : Measure Y) (c : ℝ)
    (h : ∀ t ≥ 0, μ = ENNReal.ofReal (exp (c * t)) • μ.map (Ψ (-t))) (s : ℝ) :
    μ = ENNReal.ofReal (exp (c * s)) • μ.map (Ψ (-s)) := by
  rcases le_total 0 s with hs | hs
  · exact h s hs
  have he := h (-s) (neg_nonneg.mpr hs)
  rw [neg_neg, mul_neg] at he
  have hinv : Ψ (-s) ∘ Ψ s = id := by
    funext x
    rw [Function.comp_apply, ← Ψ.map_add, neg_add_cancel, Ψ.map_zero_apply, id_eq]
  have hs' := congrArg (Measure.map (Ψ (-s))) he
  have hm (t : ℝ) : Measurable (Ψ t) := (Ψ.continuous_toFun t).measurable
  rw [Measure.map_smul _ (hm _).aemeasurable, Measure.map_map (hm _) (hm _),
    hinv, Measure.map_id] at hs'
  rw [hs', smul_smul, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, one_smul]

/-- For the quotient by components of the homogeneous map, the descended
action exists uniquely. The scalar-transport projection coincides with
the common base measure at every real time, and the base flow scales this
measure by the base-dimensional exponential. -/
theorem IsKahlerRicciShrinker.existsUnique_component_measure_flow
    {n m d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X] [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}
    {π : X → Y} {i : Y → V(m)}
    (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (σ : Fin n ≃ Fin d ⊕ Fin r)
    (hπ : IsProperMap π) (honto : Surjective π) (hi : Continuous i)
    (hcomp : ∀ x, π ⁻¹' {π x} = connectedComponentIn ((i ∘ π) ⁻¹' {i (π x)}) x)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((i ∘ π) ∘ e.val.symm) z)
    (rate : Fin m → ℝ)
    (hRate : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ j,
      fderiv ℂ ((i ∘ π) ∘ e.val.symm) z (hs.positive.chartGradient f e z) j =
        (rate j : ℂ) * i (π (e.val.symm z)) j) :
    letI : MeasurableSpace X := borel X
    letI : MeasurableSpace Y := borel Y
    letI := hs.complete.sigmaCompactSpace
    let S := regularValues n d π i
    let M := riemannianVolumeMeasure (I := realEuclideanModel n) (M := X)
      (realMetricOfPositive w hs.positive)
    let μ := (M.map π).restrict S
    ∃! Ψ : Flow ℝ Y, (∀ t x, π (Φ t x) = Ψ t (π x)) ∧
      (∀ t y, i (Ψ t y) = diagonalFlow (fun j ↦ rate j) t (i y)) ∧
      (∀ t y, HasHolomorphicGerm i (Ψ t) y) ∧ IsInvariant Ψ S ∧
      ∀ s : ℝ, let ρ := fun x ↦ ENNReal.ofReal (hs.positive.scalarTransport Φ (a * r) s x)
        ((M.withDensity ρ).map π).restrict S = μ ∧
        μ = ENNReal.ofReal (exp (-2 * a * d * s)) • μ.map (Ψ (-s)) := by
  intro S M μ
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let := hs.complete.sigmaCompactSpace
  obtain ⟨Φ',_,hΦ',hreg⟩ := hs.exists_gradient_flow hR
  have he := hs.positive.gradient_flow_eq f Φ Φ' hγ hΦ'
  subst Φ'
  have hq := hπ.isClosedMap.isQuotientMap hπ.continuous honto
  obtain ⟨Ψ, ⟨heq,hdiag,hhol,hinv⟩, -⟩ :=
    hs.positive.existsUnique_homogeneous_component_flow Φ hγ
      (fun t e j z hz hj ↦ (hreg t e j z hz hj).1.differentiableAt (by simp))
      hq hcomp hh (fun j ↦ rate j) hRate
  refine ⟨Ψ, ⟨heq,hdiag,hhol,hinv d,?_⟩,?_⟩
  · have hC (y : Y) (_ : y ∈ S) : IsPreconnected (π ⁻¹' {y}) := by
      obtain ⟨x,rfl⟩ := honto y
      rw [hcomp]
      exact isPreconnected_connectedComponentIn
    obtain ⟨_,_,_,_,_,ν,_,_,_,_,_,_,_,hν,_,hflow,_⟩ :=
      hs.exists_common_measure_with_fiber_volume hR Φ hγ σ hπ honto hi hh hC rate hRate
    have hscale := (hflow Ψ heq).2
    rw [hν] at hscale
    intro s ρ
    have hμ := measure_scaling_of_nonnegative_time Ψ μ (-2 * a * d) hscale s
    have hn : n = d + r := by
      simpa only [Fintype.card_sum,Fintype.card_fin] using Fintype.card_congr σ
    have hS : MeasurableSet S := (isOpen_regularValues hπ hi hh d).measurableSet
    have ht := hs.positive.map_scalarTransport_eq_of_equivariant hs.equation Φ hγ hreg
      hπ.continuous Ψ heq hS (hinv d) hn s
    exact ⟨ht.trans hμ.symm, hμ⟩
  · intro Ξ hΞ
    apply Flow.ext
    intro t y
    obtain ⟨x,rfl⟩ := honto y
    exact (hΞ.1 t x).symm.trans (heq t x)

end LeanGeometry.Kahler
