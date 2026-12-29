module

public import LeanGeometry.Bridges.Kahler.ShrinkerGrowthDerivative
public import LeanGeometry.Analysis.RescaledPotentialGrowth
import LeanGeometry.Bridges.Kahler.ShrinkerProper
import LeanGeometry.Bridges.Kahler.ShrinkerRealGrowthDistance
import LeanGeometry.Bridges.Kahler.ShrinkerCountable
import LeanGeometry.Bridges.Kahler.ShrinkerRealSoliton
import LeanGeometry.Bridges.Kahler.RealModel
import LeanGeometry.Geometry.Kahler.GradientMonotonicity
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Separation.Connected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Growth at infinity of the homogeneous limit

Combine the minimizing-geodesic estimate for the complete metric with
the moving-time inequality. The limit is proper and asymptotic to a
positive shift of the original potential. No map to a base is required.
-/

public section
namespace LeanGeometry.Kahler.IsKahlerRicciShrinker

open KAWA Bundle Manifold Filter Set Real DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff Topology

attribute [local instance] realEuclideanModel_manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a b : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "J" => realEuclideanModel n

omit [ChartedSpace V X] [IsManifold 𝓘(ℂ, V) ω X] [T3Space X] [PreconnectedSpace X] in
private theorem shift_limit {g G : X → ℝ} {Φ : Flow ℝ X} (ha : 0 < a)
    (h : TendstoLocallyUniformly (fun t x ↦ exp (-2 * a * t) * (g (Φ t x) + b)) G atTop)
    (c : ℝ) :
    TendstoLocallyUniformly (fun t x ↦ exp (-2 * a * t) * (g (Φ t x) + c)) G atTop := by
  have he : Tendsto (fun t : ℝ ↦ exp (-2 * a * t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, neg_mul] using tendsto_exp_neg_atTop_nhds_zero.comp
      (Tendsto.const_mul_atTop (mul_pos zero_lt_two ha) tendsto_id)
  rw [Metric.tendstoLocallyUniformly_iff] at h ⊢
  intro ε hε x
  obtain ⟨U, hx, hU⟩ := h (ε / 2) (half_pos hε) x
  refine ⟨U, hx, ?_⟩
  have hd := (he.mul_const (b - c))
  rw [zero_mul] at hd
  filter_upwards [hU, (Metric.tendsto_nhds.mp hd _ (half_pos hε))] with t ht ht'
  intro y hy
  refine (dist_triangle _ (exp (-2 * a * t) * (g (Φ t y) + b)) _).trans_lt ?_
  rw [Real.dist_eq, sub_zero] at ht'
  refine (add_lt_add (ht y hy) ?_).trans_eq (add_halves ε)
  rwa [Real.dist_eq, ← mul_sub, add_sub_add_left_eq_sub]

/-- On any smooth holomorphic gradient flow with locally uniform limit,
the latter is proper and has ratio one with the positive shifted potential.
The initial shift used to obtain convergence is arbitrary. -/
theorem growth_of_rescaled_limit (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hΦ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let P := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (P t) z ∧ ContDiffAt ℝ 2 (Function.uncurry P) (t,z))
    {G : X → ℝ} (hG : Continuous G)
    (hlim : TendstoLocallyUniformly (fun t x ↦ exp (-2 * a * t) * (f (Φ t x) + b)) G atTop) :
    ∃ c : ℝ, (∀ x, 1 ≤ f x + c) ∧ (∀ x, hs.positive.gradientSq f x ≤ 2 * a * (f x + c)) ∧
      TendstoLocallyUniformly (fun t x ↦ exp (-2 * a * t) * (f (Φ t x) + c)) G atTop ∧
      (∀ ε : ℝ, 0 < ε → ∃ A, ∀ x, A ≤ f x + c → |G x / (f x + c) - 1| ≤ ε) ∧ IsProperMap G := by
  have ha := hs.scale_pos
  have hS := hs.positive.scalar_nonneg_of_ricci_nonneg hR
  obtain ⟨b₀, hb₀, hn, -⟩ := hs.exists_local_monotonicity hR
  let c := b₀ + 1
  have hp (x : X) : 1 ≤ f x + c := by
    dsimp only [c]
    linarith only [hn x]
  have he (x : X) : hs.positive.gradientSq f x ≤ 2 * a * (f x + c) := by
    dsimp only [c]
    rw [← add_assoc, mul_add, hb₀]
    linarith only [hS x, ha]
  have hl := shift_limit ha hlim c
  refine ⟨c, hp, he, hl, ?_⟩
  by_cases hc : CompactSpace X
  · obtain ⟨A, hA⟩ := isCompact_range f.contMDiff.continuous |>.bddAbove
    refine ⟨fun ε _ ↦ ⟨A + c + 1, fun x hx ↦ ?_⟩, hG.isProperMap⟩
    have hu : f x ≤ A := hA (mem_range_self x)
    linarith only [hu, hx]
  have : Nonempty X := by
    by_contra! h
    exact hc inferInstance
  let : ConnectedSpace X := ⟨inferInstance⟩
  have : NeZero n := by
    constructor
    rintro rfl
    let : DiscreteTopology X := ChartedSpace.discreteTopology (Fin 0 → ℂ) X
    let : Subsingleton X := PreconnectedSpace.trivial_of_discrete
    exact hc inferInstance
  let : NeZero (Module.finrank ℝ E) := realEuclideanModel_finrank_ne_zero n
  let := hs.complete.sigmaCompactSpace
  obtain ⟨g, hg, hgc⟩ := hs.complete
  have hcomp : RiemannianMetricComplete g := ⟨hgc⟩
  have hp' (x : X) : 0 < f x + c := zero_lt_one.trans_le (hp x)
  obtain ⟨B, C, hC, hseg⟩ := exists_long_minimizing_geodesics_of_real_shrinker
    hcomp (smoothRealModelEquiv f).contMDiff ha hp' (fun x v ↦ hs.real_equation hg x v v)
      (by
        rw [hg]
        intro γ t hγ hu
        have hd := hs.positive.deriv_comp_sq_le f hγ
        erw [hu, mul_one] at hd
        exact hd.trans (he _)) (Classical.arbitrary X)
  refine rescaled_potential_growth (P := fun x ↦ f x + c) (B := B) ha hC hp'
    (fun A ↦ ?_) hG hl (fun x ↦ ?_) ?_
  · simp only [← le_sub_iff_add_le]
    exact hs.isCompact_sublevel hS _
  · simp only [mul_zero, exp_zero, one_mul, Φ.map_zero_apply]
  intro x hx
  obtain ⟨γ, R, -, hr, hR₁, hγ, hu, hd⟩ := hseg x hx
  refine ⟨γ, R, hr, hR₁, hd, ?_⟩
  intro T hT t ht
  have ht₀ : 0 < t := zero_lt_one.trans_le ht.1
  have hu' := hu t ⟨ht₀.le, ht.2⟩
  rw [hg] at hu'
  exact hs.rescaled_potential_radial_bound hR he Φ hΦ hreg ht₀ ht.2 hT
    (hγ.mdifferentiable (by simp) t) hu'

end LeanGeometry.Kahler.IsKahlerRicciShrinker
