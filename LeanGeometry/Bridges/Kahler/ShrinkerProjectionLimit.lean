module

public import LeanGeometry.Bridges.Kahler.SmoothVolumeLimit
import LeanGeometry.Bridges.Kahler.RescaledPotentialGrowthCompact
import LeanGeometry.Bridges.Kahler.RescaledPotentialGrowthProjection
import LeanGeometry.Bridges.Kahler.RescaledPotentialGrowthVariance
import LeanGeometry.Bridges.Kahler.ShrinkerGrowthLimit
import LeanGeometry.Bridges.Kahler.ShrinkerCountable

/-! # Projection of the rescaled metric and compactness

An alternative argument for Xu–Zhang §3. The scale-normalized Laplace
transform, the mixed determinant identity and the variance inequality
select one rank on all charts of the original shrinker. No fibration is
part of the hypotheses. At a positive Ricci point this already suffices
for Corollary 1.3.
-/

public section
namespace LeanGeometry.Kahler.IsKahlerRicciShrinker

open KAWA Matrix Filter Set MeasureTheory Real
open scoped Topology Manifold ContDiff ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- The normalized limit is proper and its associated rescaled metric
is a projection of constant trace almost everywhere, for one common flow. -/
theorem exists_ae_projection (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) :
    ∃ (b : ℝ) (Φ : Flow ℝ X) (G : X → ℝ) (d : ℕ), d ≤ n ∧
      (∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ) ∧
      (∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target → Φ t (e.val.symm z) ∈ q.val.source →
        let P := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
        ContDiffAt ℂ 2 (P t) z ∧ ContDiffAt ℝ 2 (Function.uncurry P) (t,z)) ∧
      IsProperMap G ∧
      TendstoLocallyUniformly (fun t x ↦ exp (-2 * a * t) * (f (Φ t x) + b)) G atTop ∧
      ∀ e : Chart n X, ∀ᵐ y ∂volume.restrict (potentialDomain e ⊤),
        let z := (euclideanModelEquiv n).symm y
        let P := (metricMatrix w e z)⁻¹ * limUnder atTop (rescaledMetricMatrix w Φ a e z)
        P ^ 2 = P ∧ P.trace = (d : ℂ) := by
  let := hs.complete.sigmaCompactSpace
  obtain ⟨_, Φ, G, hγ, hreg, hG, hl, -, hlo, hscale, -, -⟩ := hs.exists_rescaled_limit hR
  obtain ⟨b, -, hen, hlim, hr, hproper⟩ := hs.growth_of_rescaled_limit hR Φ hγ hreg hG hl
  have ht (x : X) : Tendsto (fun t ↦ exp (-2 * a * t) * (f (Φ t x) + b)) atTop (𝓝 (G x)) :=
    (hlim.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ x)
  have hn (x : X) := (hlo x).1
  have hb (x : X) : G x ≤ f x + b := by
    have hm := antitone_rescaled_of_speed hs.positive Φ hγ b hen x
    simpa only [mul_zero, exp_zero, one_mul, Φ.map_zero_apply] using hm.le_of_tendsto (ht x) 0
  have hv := hs.variance_rescaled_limit_le hR b hen Φ hγ hreg G hproper ht hn hscale hr
  obtain ⟨d, hd, hp⟩ :=
    hs.exists_ae_projection_of_variance hR b hen Φ hγ hreg G hG ht hn hb hr hv
  exact ⟨b, Φ, G, d, hd, hγ, hreg, hproper, hlim, hp⟩

/-- Xu–Zhang, Corollary 1.3. Positivity of the Ricci tensor at one
point of a complete shrinker with nonnegative Ricci implies compactness. -/
theorem compactSpace_of_ricci_pos (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (hp : ∃ (e : Chart n X) (z : V), z ∈ e.val.target ∧
      ∀ v : V, v ≠ 0 → 0 < hs.positive.ricci.val e z ![v, Complex.I • v]) :
    CompactSpace X := by
  obtain ⟨b, Φ, G, d, -, hγ, hreg, hproper, hlim, hae⟩ := hs.exists_ae_projection hR
  exact hs.compactSpace_of_ae_projection hR Φ hγ hreg hp b G hproper
    (fun x ↦ (hlim.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ x)) hae

/-- The projection and gradient identities now hold in every chart.
The proper function is the smooth limit on the very same gradient flow. -/
theorem exists_smooth_projection (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) :
    ∃ (b : ℝ) (Φ : Flow ℝ X) (G p : FunR) (d : ℕ), d ≤ n ∧
      (∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ) ∧
      (∀ x, p x = G x / a) ∧ IsProperMap G ∧
      TendstoLocallyUniformly (fun t x ↦ exp (-2 * a * t) * (f (Φ t x) + b)) G atTop ∧
      (∀ x, 0 ≤ G x) ∧ (∀ t x, G (Φ t x) = exp (2 * a * t) * G x) ∧
      (∀ x, hs.positive.gradientSq G x = 2 * a * G x) ∧
      ∀ (e : Chart n X) z, z ∈ e.val.target →
        let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
        P ^ 2 = P ∧ P.trace = (d : ℂ) ∧
        hs.positive.chartGradient G e z = P *ᵥ hs.positive.chartGradient f e z := by
  obtain ⟨_, Φ, _, d, hd, hγ, hreg, -, -, hae⟩ := hs.exists_ae_projection hR
  obtain ⟨b, G, p, hp, hl, hn, hsc, hsq, he⟩ := hs.smooth_limit_of_ae_projection hR Φ hγ hae
  obtain ⟨_, -, -, -, -, hproper⟩ := hs.growth_of_rescaled_limit hR Φ hγ hreg G.contMDiff.continuous hl
  exact ⟨b, Φ, G, p, d, hd, hγ, hp, hproper, hl, hn, hsc, hsq, fun e ↦ (he e).2⟩

end LeanGeometry.Kahler.IsKahlerRicciShrinker
