module

import LeanGeometry.Geometry.Kahler.ConeContraction
import LeanGeometry.Geometry.Kahler.ConeRigidity
import Mathlib.Util.AssertNoSorry

/-! The normalized radius is positive precisely away from the ambient vertex. -/

open LeanGeometry.Kahler KAWA Filter MeasureTheory Set Real Topology
open scoped Manifold ContDiff

variable {d : ℕ} {Y : Type*} [TopologicalSpace Y] {ι : Y → Fin d → ℂ}
    {o : Y} {α : Fin d → ℝ}

example (Ψ : Flow ℝ Y) (hι : IsInducing ι) (ho : ι o = 0) (hα : ∀ i, 0 < α i)
    (hscale : ∀ y t i, ι (Ψ t y) i = (Real.exp (α i * t) : ℂ) * ι y i)
    (s : Y → ℂ) (hs : Continuous s) (hzero : IsInvariant Ψ {y | s y = 0})
    (hne : s o ≠ 0) (y : Y) : s y ≠ 0 := by
  have h := Ψ.eq_empty_of_invariant_of_vertex_notMem hι ho hα hscale
    (isClosed_eq hs continuous_const) hzero hne
  exact fun hy ↦ Set.notMem_empty y (h ▸ (show y ∈ {y | s y = 0} from hy))

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example [MeasurableSpace X] [OpensMeasurableSpace X]
    [PreconnectedSpace X] {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] [NeZero μ]
    (hw : IsPositiveForm w) {f φ : FunR} {κ L C : ℝ}
    (hs : hw.ricci + ddC n X f = w) (hp : ddC n X φ = w)
    (ha : ∀ (e : Chart n X) z, z ∈ e.val.target → DifferentiableAt ℂ (hw.chartGradient f e) z)
    (hi : ∀ (e : Chart n X) z, z ∈ e.val.target →
      fderiv ℝ (φ ∘ e.val.symm) z (Complex.I • hw.chartGradient f e z) = 0)
    (Φ : Flow ℝ X) (hflow : ∀ x t (e : Chart n X), Φ t x ∈ e.val.source →
      HasDerivAt (fun s ↦ e.val (Φ s x)) (hw.chartGradient f e (e.val (Φ t x))) t)
    {j : X → Y} (hj : Function.Injective j) (hι : IsEmbedding ι)
    (ho : ι o = 0) (hα : ∀ i, 0 < α i)
    (hscale : ∀ x t i, ι (j (Φ t x)) i = (Real.exp (α i * t) : ℂ) * ι (j x) i)
    (hb : ∀ᶠ y in 𝓝 o, ∀ x, j x = y → φ x ∈ Icc L C) (hG : Integrable (hw.gradientSq f) μ)
    (htest : ∀ η ψ : ℝ → ℝ, ContDiff ℝ 1 η → ContDiff ℝ 1 ψ →
      (∃ b, ∀ t, b ≤ t → η t = 0) →
      let H := fun x ↦ η (f x) * ψ (φ x - f x) * (2 * n - κ) +
        deriv η (f x) * ψ (φ x - f x) *
          (deriv (fun s ↦ φ (Φ s x)) 0 - hw.gradientSq f x) +
        η (f x) * deriv ψ (φ x - f x) * hw.gradientSq (φ - f) x
      Integrable H μ ∧ (∫ x, H x ∂μ) = 0) :
    κ = 2 * n ∧ hw.ricci = 0 ∧
    (∀ x, Tendsto (fun t ↦ j (Φ t x)) atBot (𝓝 o)) ∧
    (∀ K : Set Y, IsCompact K → ∀ᶠ t in atBot, ∀ x, j x ∈ K → φ (Φ t x) ∈ Icc L C) ∧
    ∃ c : ℝ,
      let g : FunR := ContMDiffMap.const c + f
      (∀ x, 0 < g x ↔ j x ≠ o) ∧
      let P := {x : X | j x ≠ o}
      ∃ A : (Ioi (0 : ℝ) × {x : P // √(2 * g x.val) = 1}) ≃ₜ P,
        ∀ r p, (A (r,p)).val = Φ (log r.val) p.val.val := by
  have hbound := Φ.bounds_of_homogeneous hι.isInducing ho hα hscale hb
  obtain ⟨hk, _, hr, _, c, _, _, hn, hfix, _, _, A, hA, _⟩ :=
    hw.rigidity_of_invariant_potential hs hp ha hi Φ hflow hbound hG htest
  let g : FunR := ContMDiffMap.const c + f
  have he (x : X) : 0 < g x ↔ j x ≠ o := by
    have hz : g x = 0 ↔ j x = o := (hfix x).trans
      (Φ.stationary_iff_vertex hι.isInducing ho hα hscale hι.injective hj x)
    exact ⟨fun h ↦ mt hz.mpr h.ne', fun h ↦ (hn x).lt_of_ne (Ne.symm (mt hz.mp h))⟩
  refine ⟨hk, hr, Φ.tendsto_vertex hι.isInducing ho hα hscale,
    fun _ hK ↦ Φ.bounds_on_compact_of_homogeneous hι.isInducing ho hα hscale hb hK,
    c, he, ?_⟩
  have hset : {x : X | j x ≠ o} = {x | 0 < g x} := Set.ext fun x ↦ (he x).symm
  rw [hset]
  exact ⟨A, hA⟩

assert_no_sorry Flow.tendsto_vertex
assert_no_sorry Flow.stationary_iff_vertex
assert_no_sorry Flow.bounds_of_homogeneous
assert_no_sorry Flow.bounds_on_compact_of_homogeneous
assert_no_sorry Flow.eq_empty_of_invariant_of_vertex_notMem
