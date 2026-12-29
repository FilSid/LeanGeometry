module

public import LeanGeometry.Bridges.Kahler.GlobalVarianceKernel
import LeanGeometry.Geometry.Kahler.FiberVarianceBound

/-! # A weighted complex variance inequality on a noncompact manifold

The curvature may be degenerate. The centered observable must be
orthogonal to square-integrable holomorphic functions. A proper potential
controls the cutoff errors without any decay assumption on derivatives
of the observable or on weak solutions.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Matrix Filter MeasureTheory Set
open scoped ContDiff Manifold ComplexOrder ComplexConjugate

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

private theorem compact_dual_bound (hw : IsPositiveForm w)
    (Ω : PositiveVolume n X) [IsFiniteMeasure (hw.measureOfVolume Ω)]
    (S : FunC) (R : X → ℝ)
    (hR : Integrable R (hw.measureOfVolume Ω)) (hr : ∀ x, 0 ≤ R x)
    (hpos : ∀ x, let e := achart V x
      (metricMatrix (ricciVolume Ω) e (e.val x)).PosSemidef)
    (h : ∀ x, let e := achart V x
      ∀ v : V, ‖star (barCoeffs (S ∘ e.val.symm) (e.val x)) ⬝ᵥ v‖ ^ 2 ≤
        R x * (star v ⬝ᵥ (metricMatrix (ricciVolume Ω) e (e.val x) *ᵥ v)).re)
    (u : FunC) (hu : HasCompactSupport (u : X → ℂ)) :
    let μ := hw.measureOfVolume Ω
    ‖∫ x, conj (S x) * hw.fiberLaplacian Ω u x ∂μ‖ ^ 2 ≤
      (∫ x, R x ∂μ) * ∫ x, ‖hw.fiberLaplacian Ω u x‖ ^ 2 ∂μ := by
  intro μ
  let B (x : X) := ‖hw.fiberLaplacian Ω u x‖ ^ 2 +
    (fiberDivergenceOn Ω (hw.fiberBochnerField Ω u) x).re
  have hb (x : X) :
      let e := achart V x
      let v := hw.chartBarGradient u e (e.val x)
      (star v ⬝ᵥ (metricMatrix (ricciVolume Ω) e (e.val x) *ᵥ v)).re ≤ B x := by
    let e := achart V x
    have hx : x ∈ e.val.source := mem_chart_source V x
    have ht := hw.fiberBochner_bound Ω u e (e.val.map_source hx)
    dsimp only at ht
    rw [e.val.left_inv hx] at ht
    exact ht
  obtain ⟨hi, he⟩ := hw.integral_fiberBochner_energy_of_hasCompactSupport Ω u hu
  rw [(hw.integral_fiberLaplacian_mul_of_hasCompactSupport Ω S u hu).2, ← he]
  refine norm_integral_sq_le_mul_of_ae hR hi (ae_of_all _ hr) ?_ ?_
  · exact ae_of_all _ fun x ↦ le_trans
      (Complex.nonneg_iff.mp ((hpos x).dotProduct_mulVec_nonneg _)).1 (hb x)
  · exact ae_of_all _ fun x ↦
      (h x _).trans (mul_le_mul_of_nonneg_left (hb x) (hr x))

/-- The integral of a pointwise curvature cost bounds the unnormalized
variance when centering removes the full holomorphic component. -/
theorem variance_le_of_curvature_slope_smooth_orthogonal (hw : IsPositiveForm w)
    (Ω : PositiveVolume n X) [IsFiniteMeasure (hw.measureOfVolume Ω)]
    (F : FunR) (hF : ∀ c, IsCompact {x | F x ≤ c}) {a : ℝ} (ha : 0 ≤ a)
    (hg : ∀ x, hw.gradientSq F x ≤ 2 * a * F x)
    (S : FunC) (hS : MemLp (S : X → ℂ) 2 (hw.measureOfVolume Ω))
    (ho : ∀ u : FunC, MDifferentiable 𝓘(ℂ, V) 𝓘(ℂ, ℂ) u →
      MemLp (u : X → ℂ) 2 (hw.measureOfVolume Ω) → let μ := hw.measureOfVolume Ω
        (∫ x, conj (u x) * (S x - (∫ y, S y ∂μ) / (μ.real univ : ℂ)) ∂μ) = 0)
    (R : X → ℝ) (hR : Integrable R (hw.measureOfVolume Ω)) (hr : ∀ x, 0 ≤ R x)
    (hpos : ∀ x, let e := achart V x
      (metricMatrix (ricciVolume Ω) e (e.val x)).PosSemidef)
    (h : ∀ x, let e := achart V x
      ∀ v : V, ‖star (barCoeffs (S ∘ e.val.symm) (e.val x)) ⬝ᵥ v‖ ^ 2 ≤
        R x * (star v ⬝ᵥ (metricMatrix (ricciVolume Ω) e (e.val x) *ᵥ v)).re) :
    let μ := hw.measureOfVolume Ω
    (∫ x, ‖S x - (∫ y, S y ∂μ) / (μ.real univ : ℂ)‖ ^ 2 ∂μ) ≤ ∫ x, R x ∂μ := by
  intro μ
  let K : Submodule ℂ FunC :=
    { carrier := {u | HasCompactSupport (u : X → ℂ)}
      zero_mem' := HasCompactSupport.zero
      add_mem' := fun {_ _} hu hv ↦ HasCompactSupport.add hu hv
      smul_mem' := fun c _ hu ↦ HasCompactSupport.mul_left (f := fun _ ↦ c) hu }
  let T := (hw.fiberLaplacian Ω).comp K.subtype
  have hT (u : K) : MemLp (T u) 2 μ :=
    (hw.smooth_fiberLaplacian Ω u).continuous.memLp_of_hasCompactSupport
      (hw.hasCompactSupport_fiberLaplacian Ω u.property)
  refine complex_variance_le_of_orthogonal hS T hT ?_ (integral_nonneg hr) ?_
  · intro g hl ht
    obtain ⟨u, hu, hd⟩ := hw.exists_holomorphic_ae_of_compact_fiberLaplacian_tests
      Ω F hF ha hg g hl fun t hc ↦ ht ⟨t, hc⟩
    refine Eq.trans (integral_congr_ae ?_) (ho u hd (hl.ae_eq hu))
    exact hu.mono fun x hx ↦ by simp only [hx]
  · intro u
    exact hw.compact_dual_bound Ω S R hR hr hpos h u u.property

/-- Version testing orthogonality against all square-integrable holomorphic functions. -/
theorem variance_le_of_curvature_slope_orthogonal (hw : IsPositiveForm w)
    (Ω : PositiveVolume n X) [IsFiniteMeasure (hw.measureOfVolume Ω)]
    (F : FunR) (hF : ∀ c, IsCompact {x | F x ≤ c}) {a : ℝ} (ha : 0 ≤ a)
    (hg : ∀ x, hw.gradientSq F x ≤ 2 * a * F x)
    (S : FunC) (hS : MemLp (S : X → ℂ) 2 (hw.measureOfVolume Ω))
    (ho : ∀ u : X → ℂ, MDifferentiable 𝓘(ℂ, V) 𝓘(ℂ, ℂ) u →
      MemLp u 2 (hw.measureOfVolume Ω) → let μ := hw.measureOfVolume Ω
        (∫ x, conj (u x) * (S x - (∫ y, S y ∂μ) / (μ.real univ : ℂ)) ∂μ) = 0)
    (R : X → ℝ) (hR : Integrable R (hw.measureOfVolume Ω)) (hr : ∀ x, 0 ≤ R x)
    (hpos : ∀ x, let e := achart V x
      (metricMatrix (ricciVolume Ω) e (e.val x)).PosSemidef)
    (h : ∀ x, let e := achart V x
      ∀ v : V, ‖star (barCoeffs (S ∘ e.val.symm) (e.val x)) ⬝ᵥ v‖ ^ 2 ≤
        R x * (star v ⬝ᵥ (metricMatrix (ricciVolume Ω) e (e.val x) *ᵥ v)).re) :
    let μ := hw.measureOfVolume Ω
    (∫ x, ‖S x - (∫ y, S y ∂μ) / (μ.real univ : ℂ)‖ ^ 2 ∂μ) ≤ ∫ x, R x ∂μ :=
  hw.variance_le_of_curvature_slope_smooth_orthogonal Ω F hF ha hg S hS
    (fun u ↦ ho u) R hR hr hpos h

end LeanGeometry.Kahler.IsPositiveForm
