module

public import LeanGeometry.Bridges.Kahler.HorizontalBackwardCoordinates
public import LeanGeometry.Geometry.Kahler.HorizontalZeroFiber
import LeanGeometry.Bridges.Kahler.ShrinkerGrowthLimit
import LeanGeometry.Bridges.Kahler.PrimitiveFibers

/-! # Proper radial potential and compact central fiber

On a simply connected shrinker the smooth rescaled limit and its projection
yield holomorphic coordinates. Growth of the very same limit makes the zero
fiber compact, while the normalized backward gradient flow supplies a point
in it. Neither a regular-fiber map nor any choice of minor is assumed.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Filter Set
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- The smooth limit equations on the given shrinker yield one proper
potential, a submersion with parallel coordinate gradients, and a nonempty
compact fiber over the origin. -/
theorem IsKahlerRicciShrinker.exists_proper_coordinates_of_limit [SimplyConnectedSpace X]
    {f : FunR} {a : ℝ} (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (G p : FunR) {b : ℝ}
    (hlim : TendstoLocallyUniformly
      (fun t x ↦ Real.exp (-2 * a * t) * (f (Φ t x) + b)) G atTop)
    (hp : ∀ x, p x = G x / a)
    (hG : ∀ x, hs.positive.gradientSq G x = 2 * a * G x)
    {d : ℕ} (hP : ∀ (e : Chart n X) z, z ∈ e.val.target →
      let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
      P ^ 2 = P ∧ P.trace = (d : ℂ) ∧
      hs.positive.chartGradient G e z = P *ᵥ hs.positive.chartGradient f e z) :
    d ≤ n ∧ IsProperMap G ∧
    ∃ (s r : Fin d → FunR) (Z : X → (Fin d → ℂ)),
      (∀ x i, Z x i = (s i x : ℂ) + Complex.I * (r i x : ℂ)) ∧
      (∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z) ∧
      (∀ i (e : Chart n X) z, z ∈ e.val.target →
        hs.positive.chartGradient (r i) e z = Complex.I • hs.positive.chartGradient (s i) e z) ∧
      (∀ i (e : Chart n X) y, S y ∈ e.val.target → ∀ v,
        chartRealCovDeriv w e (hs.positive.chartRealGradient (s i) e) y v = 0) ∧
      (∀ i (e : Chart n X) y, S y ∈ e.val.target → ∀ v,
        chartRealCovDeriv w e (hs.positive.chartRealGradient (r i) e) y v = 0) ∧
      (∀ i j x, hs.positive.gradientPair (s i) (s j) x = if i = j then 1 else 0) ∧
      (∀ i j x, hs.positive.gradientPair (r i) (r j) x = if i = j then 1 else 0) ∧
      (∀ i j x, hs.positive.gradientPair (s i) (r j) x = 0) ∧
      (∀ i (e : Chart n X) z, z ∈ e.val.target →
        fderiv ℂ (Z ∘ e.val.symm) z (hs.positive.chartGradient (s i) e z) = Pi.single i 1) ∧
      (∀ x, 2 * G x = a * ∑ i, ‖Z x i‖ ^ 2) ∧
      ContMDiff 𝓘(ℂ, V) 𝓘(ℂ, Fin d → ℂ) ω Z ∧
      (∀ x, Function.Surjective (mfderiv 𝓘(ℂ, V) 𝓘(ℂ, Fin d → ℂ) Z x)) ∧
      0 ∈ Set.range Z ∧ CompactSpace {x // Z x = 0} := by
  obtain ⟨Ψ,_,hΨ,hd⟩ := hs.exists_gradient_flow hR
  have he := hs.positive.gradient_flow_eq f Φ Ψ hγ hΨ
  subst Ψ
  obtain ⟨_,_,_,_,_,hproper⟩ :=
    hs.growth_of_rescaled_limit hR Φ hγ hd G.2.continuous hlim
  obtain ⟨s,r,Z,hZ,hhol,hrot,hDs,hDr,hss,hrr,hsr,hdZ,hn⟩ :=
    hs.exists_holomorphic_coordinates_of_limit G p hp hG hP
  obtain ⟨hm,hsub⟩ := holomorphic_submersion_of_coordinate_gradients hs.positive s Z hhol hdZ
  let x : X := Classical.choice inferInstance
  have hdim : d ≤ n := by
    let D : V →L[ℂ] (Fin d → ℂ) := mfderiv 𝓘(ℂ, V) 𝓘(ℂ, Fin d → ℂ) Z x
    have h := LinearMap.finrank_le_finrank_of_surjective (f := D.toLinearMap) (hsub x)
    simpa only [Module.finrank_pi, Fintype.card_fin] using h
  refine ⟨hdim,hproper,s,r,Z,hZ,hhol,hrot,hDs,hDr,hss,hrr,hsr,hdZ,hn,hm,hsub,?_,
    compactSpace_zero_fiber_of_proper_norm_sq hproper hs.scale_pos.ne' hn⟩
  obtain ⟨_,_,_,_,_,hb,_⟩ := hs.exists_gradient_flow_of_limit G p hp hG hP
  obtain ⟨y,_,hy⟩ := hb x
  rw [hp] at hy
  have hg := (div_eq_zero_iff.mp hy).resolve_right hs.scale_pos.ne'
  have hz := hn y
  rw [hg, mul_zero] at hz
  have hsum := (mul_eq_zero.mp hz.symm).resolve_left hs.scale_pos.ne'
  refine ⟨y,funext fun i ↦ ?_⟩
  exact norm_eq_zero.mp (((Finset.sum_sq_eq_zero_iff Finset.univ _).mp hsum) i
    (Finset.mem_univ i))

end LeanGeometry.Kahler
