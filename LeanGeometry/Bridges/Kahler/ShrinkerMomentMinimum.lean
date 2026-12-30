module

public import LeanGeometry.Bridges.Kahler.ShrinkerMoment
import LeanGeometry.Bridges.Kahler.ShrinkerScalarNonneg
import LeanGeometry.Bridges.Kahler.ShrinkerCountable
import LeanGeometry.Bridges.Kahler.ShrinkerProper
import LeanGeometry.Bridges.Kahler.DriftMoment
import LeanGeometry.Geometry.Kahler.GradientComposition
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-! # The minimum of the normalized shrinker potential

For Sun–Zhang (3.1) the weighted drift of f is −2af. The linear drift
estimate forces the weighted first moment to be nonpositive. A nonnegative
potential would therefore vanish everywhere, contradicting compact
sublevels in the noncompact case.
-/

public section
namespace LeanGeometry.Kahler.IsKahlerRicciShrinker

open KAWA Filter MeasureTheory Set
open scoped Manifold ContDiff Topology

attribute [local instance] realEuclideanModel_manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] {w : ↥(closedForms n X)}
    {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- The value of the normalized potential at any minimum is the
complex scalar curvature divided by the scale, minus the complex dimension. -/
theorem scalar_eq_of_isLocalMin_moment (hs : IsKahlerRicciShrinker w f a)
    (hf : ∀ x, hs.positive.momentOperator f a f x = 0) {x : X} (hx : IsLocalMin f x) :
    hs.positive.scalar x = a * (f x + n) := by
  let e := achart V x
  have he : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source he
  have h : IsLocalMin (f ∘ e.val.symm) (e.val x) := by
    apply IsLocalMin.comp_continuous _ (e.val.continuousAt_symm hz)
    rwa [e.val.left_inv he]
  have hg := (hs.positive.gradientSq_eq_zero_iff f e hz).mpr h.fderiv_eq_zero
  rw [e.val.left_inv he] at hg
  have hd := hs.positive.two_mul_momentOperator f a f x
  rw [hf, hs.positive.driftLaplacian_self_of_soliton hs.equation, hg] at hd
  linarith only [hd]

variable [ConnectedSpace X]

/-- Attainment for the given potential, without choosing a normalization. -/
theorem exists_isMin_potential (hs : IsKahlerRicciShrinker w f a) :
    ∃ x : X, ∀ y, f x ≤ f y := by
  obtain ⟨p⟩ := ‹ConnectedSpace X›.toNonempty
  obtain ⟨x, hx, hm⟩ := (hs.isCompact_sublevel hs.scalar_nonneg (f p)).exists_isMinOn
    ⟨p, show f p ≤ f p from le_rfl⟩ f.contMDiff.continuous.continuousOn
  refine ⟨x, fun y ↦ ?_⟩
  rcases le_total (f y) (f p) with hy | hy
  · exact hm hy
  · exact le_trans hx hy

/-- A normalized potential which is everywhere nonnegative vanishes.
The argument works on compact shrinkers as well. -/
theorem eq_zero_of_nonneg_moment (hs : IsKahlerRicciShrinker w f a)
    (hf : ∀ x, hs.positive.momentOperator f a f x = 0) (hn : ∀ x, 0 ≤ f x) : f = 0 := by
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  let _ := hs.complete.sigmaCompactSpace
  let _ := hs.positive.weightedVolume_isOpenPosMeasure f
  have ha := mul_pos zero_lt_two hs.scale_pos
  have hL (x : X) : (1 : FunR) x * hs.positive.driftLaplacian f f x +
      hs.positive.gradientPair 1 f x ≤ (0 - 2 * a * f x) * (1 : FunR) x := by
    have hg := hs.positive.gradientPair_comp_left f f 1 (EventuallyEq.refl _ _)
      (hasDerivAt_const (f x) (1 : ℝ))
    have hd := hs.positive.two_mul_momentOperator f a f x
    rw [hf] at hd
    rw [show (1 : FunR) x = 1 from rfl, hg, zero_mul, add_zero, one_mul, mul_one]
    linarith only [hd]
  obtain ⟨-, hi, hm⟩ := hs.positive.integrable_of_linear_drift f f 1
    (hs.isCompact_sublevel hs.scalar_nonneg) (fun _ ↦ zero_le_one) ha hL
  simp only [show ∀ x : X, (1 : FunR) x = 1 from fun _ ↦ rfl, mul_one, zero_mul] at hi hm
  ext x
  change f x = 0
  by_contra hx
  have hp := integral_pos_of_integrable_nonneg_ne_zero f.contMDiff.continuous hi hn hx
  exact (mul_pos ha hp).not_ge hm

/-- For a noncompact shrinker the minimum in Sun–Zhang (3.1) is
strictly negative. The range includes every level above this minimum. -/
theorem range_moment [NoncompactSpace X] (hs : IsKahlerRicciShrinker w f a)
    (hf : ∀ x, hs.positive.momentOperator f a f x = 0) :
    ∃ x : X, f x < 0 ∧ range f = Ici (f x) := by
  obtain ⟨x, hx⟩ := hs.exists_isMin_potential
  refine ⟨x, ?_, Subset.antisymm (by rintro _ ⟨y, rfl⟩; exact hx y) ?_⟩
  · by_contra! hn
    have he := hs.eq_zero_of_nonneg_moment hf (fun y ↦ hn.trans (hx y))
    apply (hs.isCompact_sublevel hs.scalar_nonneg 0).ne_univ
    exact eq_univ_of_forall fun y ↦ by
      change f y ≤ 0
      rw [he]
      exact le_rfl
  · intro t ht
    obtain ⟨y, hy⟩ := (ne_univ_iff_exists_notMem _).mp
      (hs.isCompact_sublevel hs.scalar_nonneg t).ne_univ
    exact intermediate_value_univ x y f.contMDiff.continuous ⟨ht, le_of_not_ge hy⟩

/-- In particular the normalized potential has negative infimum
as used before Lemma 3.3 of Sun–Zhang. -/
theorem iInf_moment_lt_zero [NoncompactSpace X] (hs : IsKahlerRicciShrinker w f a)
    (hf : ∀ x, hs.positive.momentOperator f a f x = 0) :
    (⨅ x, f x) < 0 := by
  obtain ⟨x, hx, he⟩ := hs.range_moment hf
  change sInf (range f) < 0
  rw [he, csInf_Ici]
  exact hx

end LeanGeometry.Kahler.IsKahlerRicciShrinker
