module

public import LeanGeometry.Bridges.Kahler.FiberVarianceOpenConcavity
import LeanGeometry.Bridges.Kahler.FiberVarianceStokes

/-! # The real transported mass of an adapted fiber

The normalization of the base volume contributes a constant factor. The
real integral of the positive transport agrees pointwise with the scaled
nonnegative integral used in disintegration, including on empty fibers.
-/

public section
namespace LeanGeometry.Kahler.IsKahlerRicciShrinker

open KAWA Complex Set MeasureTheory TopologicalSpace
open scoped ContDiff Manifold ENNReal

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))

variable {n m d : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace V(n) X] [ChartedSpace V(m) Y] [IsManifold I(n) ω X]
    [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {φ : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}

private local instance {U : Opens X} {q : U → Y} {y : Y} :
    MeasurableSpace {p : U // q p = y} := borel _

private local instance {U : Opens X} {q : U → Y} {y : Y} :
    BorelSpace {p : U // q p = y} := ⟨rfl⟩

/-- The scaled mass has concave logarithm, is positive on a nonempty
fiber, and is zero on the empty fiber. Its real and nonnegative integral
formulas agree for every time. -/
theorem scalarTransport_open_fiber_mass (hs : IsKahlerRicciShrinker w φ a)
    (U : Opens X) [Nonempty U] {q : U → Y} {y : Y} {P : V(n) ≃L[ℂ] (V(m) × V(d))}
    [ChartedSpace V(d) {p // q p = y}] [IsManifold I(d) ω {p // q p = y}]
    [CompactSpace {p // q p = y}] [PreconnectedSpace {p // q p = y}]
    (A : Chart d {p // q p = y} → OpenPartialHomeomorph U V(n))
    (hA : ∀ e, IsFiberSlice q y P (A e) e.val)
    {wF : ↥(closedForms d {p // q p = y})} (hw : IsPositiveForm wF)
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn φ (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    (hR : ∀ (g : Chart n X) z, z ∈ g.val.target →
      ∀ v, 0 ≤ hs.positive.ricci.val g z ![v, I • v]) (C : ℝ) (hC : 0 < C) :
    let Ω := inducedFiberVolume (positive_restrictClosed hs.positive U).volume A hA
    let μ := hw.measureOfVolume Ω
    let ρ (t : ℝ) (x : {p // q p = y}) := hs.positive.scalarTransport Φ (a * d) t x.val.val
    let M (t : ℝ) := C * ∫ x, ρ t x ∂μ
    ConcaveOn ℝ (Ici 0) (fun t ↦ Real.log (M t)) ∧ ∀ t,
      Integrable (ρ t) μ ∧ 0 ≤ M t ∧
        (Nonempty {p // q p = y} → 0 < M t) ∧ (IsEmpty {p // q p = y} → M t = 0) ∧
        ENNReal.ofReal C * (∫⁻ x, ENNReal.ofReal (ρ t x) ∂μ) = ENNReal.ofReal (M t) := by
  intro Ω μ ρ M
  let : IsFiniteMeasure μ := hw.measureOfVolume_finite Ω
  let : μ.IsOpenPosMeasure := hw.measureOfVolume_isOpenPosMeasure Ω
  obtain ⟨hc, hp, _, _, _, _⟩ := hs.positive.scalarTransport_spec hs.equation Φ hγ hreg d
  have hi : Continuous (fun x : {p // q p = y} ↦ x.val.val) :=
    (continuous_subtype_val : Continuous (Subtype.val : U → X)).comp continuous_subtype_val
  have hInt (t : ℝ) : Integrable (ρ t) μ := by
    let k (x : {p // q p = y}) : ℝ × X := (t, x.val.val)
    have hk : Continuous k := continuous_const.prodMk hi
    have hcont : Continuous (Function.uncurry (hs.positive.scalarTransport Φ (a * d)) ∘ k) :=
      hc.comp hk
    exact hcont.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hnonneg (t : ℝ) (x : {p // q p = y}) : 0 ≤ ρ t x := (hp t x.val.val).le
  have hpos (t : ℝ) (hn : Nonempty {p // q p = y}) : 0 < ∫ x, ρ t x ∂μ := by
    let := hn
    rw [integral_pos_iff_support_of_nonneg (hnonneg t) (hInt t),
      show Function.support (ρ t) = univ from Set.eq_univ_of_forall fun x ↦ (hp t x.val.val).ne']
    exact Measure.measure_univ_pos.mpr (NeZero.ne μ)
  have hzero (t : ℝ) (he : IsEmpty {p // q p = y}) : M t = 0 := by
    let := he
    simp only [M, integral_of_isEmpty, mul_zero]
  refine ⟨?_, fun t ↦ ⟨hInt t, mul_nonneg hC.le (integral_nonneg (hnonneg t)),
    fun hn ↦ mul_pos hC (hpos t hn), hzero t, ?_⟩⟩
  · cases isEmpty_or_nonempty {p // q p = y} with
    | inl he =>
      simp only [fun t ↦ hzero t he, Real.log_zero]
      exact concaveOn_const (0 : ℝ) (convex_Ici (0 : ℝ))
    | inr hn =>
      have hlog : ∀ t, Real.log (M t) = Real.log C + Real.log (∫ x, ρ t x ∂μ) :=
        fun t ↦ Real.log_mul hC.ne' (hpos t hn).ne'
      simp only [hlog]
      have hconc := hs.concaveOn_log_scalarTransport_open_fiber U A hA Φ hγ hreg hR
      dsimp only at hconc
      rw [hw.measureOfVolume_independent (hs.openFiberMetric_positive U A hA) Ω] at hconc
      exact (concaveOn_const (Real.log C) (convex_Ici (0 : ℝ))).add hconc
  · rw [← ofReal_integral_eq_lintegral_ofReal (hInt t) (Filter.Eventually.of_forall (hnonneg t)),
      ← ENNReal.ofReal_mul hC.le]

end LeanGeometry.Kahler.IsKahlerRicciShrinker
