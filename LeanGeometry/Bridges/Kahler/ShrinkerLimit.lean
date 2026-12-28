module

public import LeanGeometry.Bridges.Kahler.GlobalMonotonicity
public import LeanGeometry.Geometry.Kahler.GradientLimit
import LeanGeometry.Geometry.Kahler.RescaledPotential

/-! # The locally uniform blowdown potential of a shrinker

Xu–Zhang §3. The same global gradient flow and Hamilton shift that
give the metric variation also give the locally Lipschitz limit. Its
dilation law follows by translation in the time parameter.
-/

public section
namespace LeanGeometry.Kahler.IsKahlerRicciShrinker
open KAWA Set Real Filter Metric Topology
open scoped Manifold ContDiff NNReal

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)

/-- Existence of the nonnegative homogeneous limit from the shrinker
alone, with a locally uniform Lipschitz estimate on the approximants. -/
theorem exists_rescaled_limit (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) :
    ∃ (b : ℝ) (Φ : Flow ℝ X) (G : X → ℝ),
      let F (t : ℝ) (x : X) := exp (-2 * a * t) * (f (Φ t x) + b)
      (∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ) ∧
      (∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target → Φ t (e.val.symm z) ∈ q.val.source →
        let P := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
        ContDiffAt ℂ 2 (P t) z ∧ ContDiffAt ℝ 2 (Function.uncurry P) (t,z)) ∧
      Continuous G ∧ TendstoLocallyUniformly F G atTop ∧
      (∀ x, Antitone (fun t ↦ F t x)) ∧
      (∀ x, 0 ≤ G x ∧ ∀ t, G x ≤ F t x) ∧
      (∀ t x, G (Φ t x) = exp (2 * a * t) * G x) ∧
      (∀ (e : Chart n X) z, z ∈ e.val.target →
        ∃ (r : ℝ) (K : ℝ≥0), 0 < r ∧ ball z r ⊆ e.val.target ∧
          LipschitzOnWith K (G ∘ e.val.symm) (ball z r) ∧
          ∀ t : ℝ, 0 ≤ t → LipschitzOnWith K (F t ∘ e.val.symm) (ball z r)) ∧
      ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : V,
        let H (t : ℝ) := exp (-2 * a * t) * pullbackPairing w (Φ t) e z v (Complex.I • v)
        Antitone H ∧ ∀ t, 0 ≤ H t ∧ HasDerivAt H (-2 * exp (-2 * a * t) *
          pullbackPairing hs.positive.ricci (Φ t) e z v (Complex.I • v)) t := by
  obtain ⟨b,Φ,hb,hγ,hreg,hf,hg⟩ := hs.exists_global_monotonicity hR
  let F (t : ℝ) (x : X) := exp (-2 * a * t) * (f (Φ t x) + b)
  let c (x : X) := 2 * a * (f x + b)
  have hc : Continuous c := continuous_const.mul (f.contMDiff.continuous.add continuous_const)
  have he (x : X) : hs.positive.gradientSq f x ≤ 2 * a * (f x + b) := by
    rw [hb]
    exact le_add_of_nonneg_right (mul_nonneg zero_le_two
      (hs.positive.scalar_nonneg_of_ricci_nonneg hR x))
  have hn (x : X) : 0 ≤ c x := (hs.positive.gradientSq_nonneg f x).trans (he x)
  have hΦ (t : ℝ) : Continuous (Φ t) := Φ.continuous continuous_const continuous_id
  have hF (t : ℝ) : Continuous (F t) :=
    continuous_const.mul ((f.contMDiff.continuous.comp (hΦ t)).add continuous_const)
  have hd (t : ℝ) (ht : 0 ≤ t) (e : Chart n X) (z : V) (hz : z ∈ e.val.target) :
      DifferentiableAt ℝ (F t ∘ e.val.symm) z ∧ ∀ v : V,
        fderiv ℝ (F t ∘ e.val.symm) z v ^ 2 ≤ c (e.val.symm z) * w.val e z ![v,Complex.I • v] := by
    let q := achart V (Φ t (e.val.symm z))
    have hq : Φ t (e.val.symm z) ∈ q.val.source := mem_chart_source _ _
    refine hs.positive.rescaled_differential_le f hs.scale_pos.le (exp_pos (-2 * a * t)).le he
      (hΦ t) e q hz hq ((hreg t e q z hz hq).1.differentiableAt two_ne_zero) ?_ ?_
    · simpa only [mul_zero,exp_zero,one_mul,Φ.map_zero_apply] using (hf (e.val.symm z)).1 ht
    intro v
    simpa only [mul_zero,exp_zero,one_mul,pullbackPairing_zero w Φ e hz] using (hg e z hz v).1 ht
  obtain ⟨G,hG,hlim,hlo,hlip⟩ := exists_limit_of_chart_estimate w hc hn hF
    (fun x ↦ (hf x).1) (fun t x ↦ ((hf x).2 t).1) hd
  refine ⟨b,Φ,G,hγ,hreg,hG,hlim,fun x ↦ (hf x).1,hlo,?_,hlip,hg⟩
  intro t x
  have hl (y : X) : Tendsto (fun s ↦ F s y) atTop (𝓝 (G y)) :=
    (hlim.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ y)
  have h := (hl x).comp (tendsto_atTop_add_const_right atTop t tendsto_id)
  apply tendsto_nhds_unique (hl (Φ t x))
  refine ((tendsto_const_nhds (x := exp (2 * a * t))).mul h).congr ?_
  intro s
  change exp (2 * a * t) * F (s + t) x = F s (Φ t x)
  unfold F
  rw [Φ.map_add,← mul_assoc, ← exp_add,show 2 * a * t + -2 * a * (s + t) = -2 * a * s by ring]

end LeanGeometry.Kahler.IsKahlerRicciShrinker
