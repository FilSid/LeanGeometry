import LeanGeometry.Bridges.Kahler.ShrinkerProper
import LeanGeometry.Bridges.Kahler.ShrinkerCountable
import LeanGeometry.Bridges.Kahler.ShrinkerRealSoliton
import LeanGeometry.Bridges.Kahler.ShrinkerRealGrowthDistance
import LeanGeometry.Bridges.Kahler.ShrinkerLaplace
import LeanGeometry.Bridges.Kahler.RealModel
import LeanGeometry.Bridges.Kahler.ShrinkerLimit
import LeanGeometry.Bridges.Kahler.ShrinkerGrowthLimit
import DifferentialGeometry.Geometry.Metric.Distance.Finiteness
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Util.AssertNoSorry

/- Independent local client for the growth stage. The input potential has no
   normalization. Every occurrence of the real metric below uses ω(·,J·). -/
namespace GrowthReview

open LeanGeometry.Kahler KAWA MeasureTheory Filter Set Bundle Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Comparison.Variation
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff Topology NNReal ENNReal

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "J" => realEuclideanModel n
local notation "E" => EuclideanSpace ℂ (Fin n)
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

theorem real_geometry (hs : IsKahlerRicciShrinker w f a)
    (hRic : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) :
    letI : SigmaCompactSpace X := hs.complete.sigmaCompactSpace
    let g : SmoothRiemannianMetric J X := realMetricOfPositive w hs.positive
    RiemannianMetricComplete g ∧
    (∀ (x : X) (u v : TangentSpace J x),
      ricciTensor g x u v + hessFun g f x u v = a * g.inner x u v) ∧
    IsProperMap f ∧ (∀ s : ℝ, IsCompact {x | f x ≤ s}) ∧
    (∀ u : ℝ, 0 < u →
      Integrable (fun x ↦ Real.exp (-u * f x)) (riemannianVolumeMeasure (I := J) (M := X) g) ∧
      Integrable (fun x ↦ f x * Real.exp (-u * f x)) (riemannianVolumeMeasure (I := J) (M := X) g)) ∧
    ∃ b : ℝ, (∀ x, 0 < f x + b) ∧ ∀ p : X, ∃ C : ℝ, 0 < C ∧ ∀ x : X,
      riemannianEDistOf g p x ≠ ⊤ ∧
      |√(2 * (f x + b) / a) - (riemannianEDistOf g p x).toReal| ≤ C := by
  intro g
  let : SigmaCompactSpace X := hs.complete.sigmaCompactSpace
  have hR := hs.positive.scalar_nonneg_of_ricci_nonneg hRic
  have hg : g.inner = realMetricAt w := realMetricOfPositive_inner w hs.positive
  have hc : RiemannianMetricComplete g := by
    obtain ⟨g',hg',hc'⟩ := hs.complete
    have hu (g₁ g₂ : SmoothRiemannianMetric J X) (h : g₁.inner = g₂.inner) : g₁ = g₂ := by
      cases g₁
      cases g₂
      cases h
      rfl
    rw [hu g g' (hg.trans hg'.symm)]
    exact ⟨hc'⟩
  obtain ⟨b, hp, hb⟩ := hs.exists_positive_shift hR
  refine ⟨hc, hs.real_equation hg, hs.isProperMap hR, hs.isCompact_sublevel hR, ?_,
    b, hp, ?_⟩
  · intro u hu
    simpa only [add_zero] using hs.integrable_exp_neg_mul_add hR 0 hu
  intro p
  have hfin : ∀ x, riemannianEDistOf g p x ≠ ⊤ := riemannianEDistOf_ne_top g p
  by_cases hn : n = 0
  · subst n
    let : DiscreteTopology X := ChartedSpace.discreteTopology (Fin 0 → ℂ) X
    let : Subsingleton X := PreconnectedSpace.trivial_of_discrete
    refine ⟨√(2 * (f p + b) / a) + 1, add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) one_pos,
      fun x ↦ ⟨hfin x, ?_⟩⟩
    rw [Subsingleton.elim x p, riemannianEDistOf_self, ENNReal.toReal_zero, sub_zero,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact le_add_of_nonneg_right zero_le_one
  let : ConnectedSpace X := ⟨⟨p⟩⟩
  let : NeZero n := ⟨hn⟩
  let : NeZero (Module.finrank ℝ E) := realEuclideanModel_finrank_ne_zero n
  rw [← hg] at hb
  obtain ⟨C,hC,h⟩ := exists_sqrt_growth_of_real_shrinker hc
    (smoothRealModelEquiv f).contMDiff hs.scale_pos hp (fun x v ↦ hs.real_equation hg x v v) hb p
  exact ⟨C,hC,fun x ↦ ⟨hfin x,h x⟩⟩

theorem along_every_segment (hs : IsKahlerRicciShrinker w f a)
    (hRic : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) :
    let g : SmoothRiemannianMetric J X := realMetricOfPositive w hs.positive
    ∃ b : ℝ, (∀ x, 0 < f x + b) ∧ ∀ p : X, ∃ C : ℝ, 0 < C ∧
    ∀ (γ : ℝ → X) (L : ℝ), γ 0 = p → 0 ≤ L →
      ContMDiff 𝓘(ℝ) J ∞ γ → IsGeodesicOn g γ (Icc 0 L) →
      (∀ η : ℝ → X, ContMDiffOn 𝓘(ℝ) J 1 η (Icc 0 L) →
        η 0 = p → η L = γ L → Curve.arcLength g γ 0 L ≤ Curve.arcLength g η 0 L) →
      (∀ t ∈ Icc 0 L,
        g.inner (γ t) (mfderiv 𝓘(ℝ) J γ t (1 : ℝ)) (mfderiv 𝓘(ℝ) J γ t (1 : ℝ)) = 1) →
      ∀ t ∈ Icc 0 L, |√(2 * (f (γ t) + b) / a) - t| ≤ C := by
  intro g
  have hg : g.inner = realMetricAt w := realMetricOfPositive_inner w hs.positive
  obtain ⟨b,hp,hb⟩ := hs.exists_positive_shift (hs.positive.scalar_nonneg_of_ricci_nonneg hRic)
  refine ⟨b,hp,fun p ↦ ?_⟩
  by_cases hn : n = 0
  · subst n
    refine ⟨1,one_pos,?_⟩
    intro γ L _ hL _ _ _ hu
    let : Subsingleton (TangentSpace (realEuclideanModel 0) (γ 0)) :=
      (euclideanModelEquiv 0).symm.injective.subsingleton
    have he := hu 0 (left_mem_Icc.mpr hL)
    have hv (v : TangentSpace (realEuclideanModel 0) (γ 0)) : g.inner (γ 0) v v = 0 := by
      rw [Subsingleton.elim v 0, map_zero]
    exact (zero_ne_one ((hv _).symm.trans he)).elim
  let : NeZero n := ⟨hn⟩
  let : NeZero (Module.finrank ℝ E) := realEuclideanModel_finrank_ne_zero n
  rw [← hg] at hb
  obtain ⟨C,hC,h⟩ := exists_growth_on_minimizing_geodesics g
    (smoothRealModelEquiv f).contMDiff hs.scale_pos hp (fun x v ↦ hs.real_equation hg x v v) hb p
  refine ⟨C,hC,fun γ L h0 hL hγ hgeo hmin hu ↦ ?_⟩
  subst p
  exact (h γ L rfl hL hγ hgeo hmin hu).1

theorem actual_limit (hs : IsKahlerRicciShrinker w f a)
    (hRic : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) :
    letI : SigmaCompactSpace X := hs.complete.sigmaCompactSpace
    ∃ (Φ : Flow ℝ X) (G : X → ℝ) (c : ℝ),
      (∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ) ∧
      (∀ x, 0 ≤ G x) ∧
      (∀ (e : Chart n X) z, z ∈ e.val.target →
        ∃ (r : ℝ) (K : ℝ≥0), 0 < r ∧ Metric.ball z r ⊆ e.val.target ∧
          LipschitzOnWith K (G ∘ e.val.symm) (Metric.ball z r)) ∧
      TendstoLocallyUniformly (fun t x ↦ Real.exp (-2 * a * t) * f (Φ t x)) G atTop ∧
      (∀ t x, G (Φ t x) = Real.exp (2 * a * t) * G x) ∧ IsProperMap G ∧
      Tendsto f (cocompact X) atTop ∧
      Tendsto (fun x ↦ G x / f x) (cocompact X) (𝓝 1) ∧
      (∀ x, 1 ≤ f x + c) ∧
      (∀ u : ℝ, 0 < u →
        Integrable (fun x ↦ Real.exp (-u * (f x + c))) (hs.positive.measureOfVolume hs.positive.volume) ∧
        Integrable (fun x ↦ (f x + c) * Real.exp (-u * (f x + c)))
          (hs.positive.measureOfVolume hs.positive.volume)) := by
  let : SigmaCompactSpace X := hs.complete.sigmaCompactSpace
  obtain ⟨b,Φ,G,hΦ,hreg,hG,hl,_,h0,hscale,hlip,_⟩ := hs.exists_rescaled_limit hRic
  obtain ⟨c,hc,_,_,hrel,hprop⟩ := hs.growth_of_rescaled_limit hRic Φ hΦ hreg hG hl
  have hR := hs.positive.scalar_nonneg_of_ricci_nonneg hRic
  have hf : Tendsto f (cocompact X) atTop := by
    refine tendsto_atTop.2 fun A ↦ ?_
    filter_upwards [(hs.isCompact_sublevel hR A).compl_mem_cocompact] with x hx
    exact le_of_not_ge hx
  refine ⟨Φ,G,c,hΦ,fun x ↦ (h0 x).1,?_,?_,hscale,hprop,hf,?_,hc,
    fun _ hu ↦ hs.integrable_exp_neg_mul_add_measureOfVolume hR c hu⟩
  · intro e z hz
    obtain ⟨r,K,hr,hsu,hK,_⟩ := hlip e z hz
    exact ⟨r,K,hr,hsu,hK⟩
  · have hb : Tendsto (fun t : ℝ ↦ Real.exp (-2 * a * t) * b) atTop (𝓝 0) := by
      simpa only [Function.comp_def, id_eq, neg_mul, zero_mul] using
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (Tendsto.const_mul_atTop (mul_pos zero_lt_two hs.scale_pos) tendsto_id)).mul_const b
    have h := hl.sub (hb.tendstoUniformly_const (α := X)).tendstoLocallyUniformly
    change TendstoLocallyUniformly (fun t x ↦ Real.exp (-2 * a * t) * (f (Φ t x) + b) -
      Real.exp (-2 * a * t) * b) (fun x ↦ G x - 0) atTop at h
    simpa only [mul_add,add_sub_cancel_right,sub_zero] using h
  · have hratio : Tendsto (fun x ↦ G x / (f x + c)) (cocompact X) (𝓝 1) := by
      refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      obtain ⟨A,hA⟩ := hrel _ (half_pos hε)
      filter_upwards [hf.eventually (eventually_ge_atTop (A - c))] with x hx
      rw [Real.dist_eq]
      exact (hA x (sub_le_iff_le_add.mp hx)).trans_lt (half_lt_self hε)
    have hscl : Tendsto (fun x ↦ 1 + c / f x) (cocompact X) (𝓝 1) := by
      simpa only [add_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := c)).div_atTop hf))
    have h := hratio.mul hscl
    rw [one_mul] at h
    apply h.congr'
    filter_upwards [hf.eventually (eventually_gt_atTop 0)] with x hx
    have hp : 0 < f x + c := zero_lt_one.trans_le (hc x)
    change G x / (f x + c) * (1 + c / f x) = G x / f x
    rw [show (1 : ℝ) + c / f x = (f x + c) / f x by rw [add_div,div_self hx.ne']]
    field_simp

assert_no_sorry real_geometry
#print axioms real_geometry
assert_no_sorry along_every_segment
#print axioms along_every_segment
assert_no_sorry actual_limit
#print axioms actual_limit
assert_no_sorry IsKahlerRicciShrinker.real_equation
#print axioms IsKahlerRicciShrinker.real_equation
assert_no_sorry IsKahlerRicciShrinker.isProperMap
#print axioms IsKahlerRicciShrinker.isProperMap
assert_no_sorry IsKahlerRicciShrinker.isCompact_sublevel
#print axioms IsKahlerRicciShrinker.isCompact_sublevel
assert_no_sorry exists_growth_on_minimizing_geodesics
#print axioms exists_growth_on_minimizing_geodesics
assert_no_sorry exists_sqrt_growth_of_real_shrinker
#print axioms exists_sqrt_growth_of_real_shrinker
assert_no_sorry exists_long_minimizing_geodesics_of_real_shrinker
#print axioms exists_long_minimizing_geodesics_of_real_shrinker
assert_no_sorry IsKahlerRicciShrinker.integrable_exp_neg_mul_add
#print axioms IsKahlerRicciShrinker.integrable_exp_neg_mul_add
assert_no_sorry IsKahlerRicciShrinker.integrable_exp_neg_mul_add_measureOfVolume
#print axioms IsKahlerRicciShrinker.integrable_exp_neg_mul_add_measureOfVolume
assert_no_sorry IsPositiveForm.hasDerivAt_rescaled_potential_curve
#print axioms IsPositiveForm.hasDerivAt_rescaled_potential_curve
assert_no_sorry IsKahlerRicciShrinker.rescaled_potential_radial_bound
#print axioms IsKahlerRicciShrinker.rescaled_potential_radial_bound
assert_no_sorry LeanGeometry.rescaled_potential_segment_le
#print axioms LeanGeometry.rescaled_potential_segment_le
assert_no_sorry LeanGeometry.rescaled_potential_growth
#print axioms LeanGeometry.rescaled_potential_growth
assert_no_sorry IsKahlerRicciShrinker.exists_rescaled_limit
#print axioms IsKahlerRicciShrinker.exists_rescaled_limit
assert_no_sorry IsKahlerRicciShrinker.growth_of_rescaled_limit
#print axioms IsKahlerRicciShrinker.growth_of_rescaled_limit
end GrowthReview
