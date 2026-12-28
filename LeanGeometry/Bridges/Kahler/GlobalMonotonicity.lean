module

public import LeanGeometry.Bridges.Kahler.GradientFlow
public import LeanGeometry.Geometry.Kahler.FlowPairing
public import LeanGeometry.Geometry.Kahler.GradientMonotonicity
import LeanGeometry.Geometry.Kahler.ConePositivity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Global rescaling along a complete Kähler shrinker

Xu–Zhang §3, with the positive shrinker scale restored. The estimates
hold on the entire real line with the same potential shift and one
holomorphic flow. In particular they give actual pointwise decreasing
families of nonnegative functions and Hermitian quadratic forms.
-/

public section
namespace LeanGeometry.Kahler
open KAWA Set Real
open scoped Manifold ContDiff

private theorem rescale_antitone {a : ℝ} {F R : ℝ → ℝ}
    (hF : ∀ t, 0 ≤ F t) (hR : ∀ t, 0 ≤ R t)
    (hd : ∀ t, HasDerivAt F (2 * (a * F t - R t)) t) :
    let H := fun t ↦ exp (-2 * a * t) * F t
    Antitone H ∧ ∀ t, 0 ≤ H t ∧ HasDerivAt H (-2 * exp (-2 * a * t) * R t) t := by
  intro H
  have hh (t : ℝ) : HasDerivAt H (-2 * exp (-2 * a * t) * R t) t := by
    convert ((hasDerivAt_id' t).const_mul (-2 * a)).exp.mul (hd t) using 1
    ring
  exact ⟨antitone_of_hasDerivAt_nonpos hh fun t ↦ mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (exp_pos _).le) (hR t),
    fun t ↦ ⟨mul_nonneg (exp_pos _).le (hF t),hh t⟩⟩

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)

/-- Along a given smooth holomorphic gradient flow, the rescaled metric
decreases on each complex line at a rate determined by the Ricci form. -/
theorem IsKahlerRicciShrinker.antitone_rescaled_pullbackPairing
    (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hd : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (v : V) :
    let H (t : ℝ) := exp (-2 * a * t) * pullbackPairing w (Φ t) e z v (Complex.I • v)
    Antitone H ∧ ∀ t, 0 ≤ H t ∧ HasDerivAt H (-2 * exp (-2 * a * t) *
      pullbackPairing hs.positive.ricci (Φ t) e z v (Complex.I • v)) t := by
  let G (c : ↥(closedForms n X)) (t : ℝ) := pullbackPairing c (Φ t) e z v (Complex.I • v)
  have hpos (c : ↥(closedForms n X))
      (hc : ∀ (q : Chart n X) y, y ∈ q.val.target → ∀ u, 0 ≤ c.val q y ![u, Complex.I • u])
      (t : ℝ) : 0 ≤ G c t := by
    let q := achart V (Φ t (e.val.symm z))
    have hq : Φ t (e.val.symm z) ∈ q.val.source := mem_chart_source _ _
    unfold G pullbackPairing
    dsimp only
    rw [map_smul]
    exact hc q _ (q.val.map_source hq) _
  refine rescale_antitone (a := a) (F := G w) (R := G hs.positive.ricci)
    (hpos w ?_) (hpos _ hR) ?_
  · intro q y hy u
    by_cases hu : u = 0
    · rw [hu,(w.val q y).map_coord_zero (0 : Fin 2) rfl]
    exact (hs.positive q y hy u hu).le
  intro t
  have he : G hs.positive.ricci t + G (ddC n X f) t = a * G w t :=
    congrArg (fun c : ↥(closedForms n X) ↦ G c t) hs.equation
  rw [← he,add_sub_cancel_left]
  exact hs.positive.hasDerivAt_pullbackPairing f Φ hγ hd e hz v (Complex.I • v) t

variable [PreconnectedSpace X]

/-- Nonnegative Ricci implies monotonicity both for the potential and
for each complex line of the rescaled pullback metric. -/
theorem IsKahlerRicciShrinker.exists_global_monotonicity (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) :
    ∃ (b : ℝ) (Φ : Flow ℝ X),
      (∀ x, 2 * a * (f x + b) = hs.positive.gradientSq f x + 2 * hs.positive.scalar x) ∧
      (∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ) ∧
      (∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target → Φ t (e.val.symm z) ∈ q.val.source →
        let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
        ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z)) ∧
      (∀ x, let F (t : ℝ) := exp (-2 * a * t) * (f (Φ t x) + b)
            Antitone F ∧ ∀ t, 0 ≤ F t ∧
              HasDerivAt F (-2 * exp (-2 * a * t) * hs.positive.scalar (Φ t x)) t) ∧
      ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : V,
        let G (t : ℝ) := exp (-2 * a * t) * pullbackPairing w (Φ t) e z v (Complex.I • v)
        Antitone G ∧ ∀ t, 0 ≤ G t ∧ HasDerivAt G (-2 * exp (-2 * a * t) *
          pullbackPairing hs.positive.ricci (Φ t) e z v (Complex.I • v)) t := by
  obtain ⟨b,hb,hn,_⟩ := hs.exists_local_monotonicity hR
  obtain ⟨Φ,_,hγ,hd⟩ := hs.exists_gradient_flow hR
  have hS := hs.positive.scalar_nonneg_of_ricci_nonneg hR
  refine ⟨b,Φ,hb,hγ,hd,?_,?_⟩
  · intro x
    refine rescale_antitone (a := a) (F := fun t ↦ f (Φ t x) + b)
      (R := fun t ↦ hs.positive.scalar (Φ t x)) (fun _ ↦ hn _) (fun _ ↦ hS _) ?_
    intro t
    have h := hs.positive.hasDerivAt_gradient_flow Φ (fun y s ↦ (hγ y s trivial).2)
      f (hs.positive.gradientSq f) (by
        intro e z hz
        rw [← hs.positive.chartGradient_pairing f e hz, hs.positive.gradientSq_apply f e hz]) x t
    convert h.add_const b using 1
    linarith only [hb (Φ t x)]
  exact fun e _ hz ↦ hs.antitone_rescaled_pullbackPairing hR Φ hγ hd e hz

end LeanGeometry.Kahler
