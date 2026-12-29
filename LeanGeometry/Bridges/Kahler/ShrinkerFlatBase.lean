module

public import LeanGeometry.Bridges.Kahler.HorizontalFlatPotential
public import LeanGeometry.Bridges.Kahler.HorizontalLimitKernel
public import LeanGeometry.Bridges.Kahler.SmoothLimitDescent
public import LeanGeometry.Geometry.Kahler.HorizontalLeviSubmersion
import LeanGeometry.Bridges.Kahler.HorizontalBackwardFlow
public import LeanGeometry.Geometry.Kahler.HorizontalEulerRate
import LeanGeometry.Geometry.Kahler.ConstantScalarGradient
import Mathlib.Tactic.Ring

/-! # The flat base in Xu–Zhang §3, before the second Bochner formula

Start at the smooth limit obtained by volume saturation on the original
homogeneous submersion. The differential bound identifies the vertical
kernel. Smooth descent gives a possibly varying Levi form on the base.
The first Bochner formula gives the Hessian and a complete holomorphic
gradient flow. Linearizing at a backward endpoint forces all the rates
to equal the soliton scale. The entire horizontal leaves transfer their
constant metric to the base. The base potential is a conclusion.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Filter Set MeasureTheory
open Complex (I)
open Real (exp)
open scoped ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Elementwise

local notation "V(" j ")" => (Fin j → ℂ)
variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold 𝓘(ℂ, V(n)) ω X] [T3Space X] [PreconnectedSpace X]
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "B" => euclideanModelEquiv d
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "T" => euclideanModelEquiv n
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯

variable {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}

/-- The original submersion admits a single flat coordinate system.
Its Levi form is positive, the differential is a horizontal isometry
and the horizontal distribution is involutive and totally geodesic.
No radial hypothesis or prior parallelism of the projection is used. -/
theorem IsKahlerRicciShrinker.exists_flat_base_of_smooth_limit
    (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, I • v])
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    {Z : X → V(d)} (hZ : IsProperMap Z) (ho : Function.Surjective Z)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (hsub : ∀ (e : Chart n X) z, z ∈ e.val.target →
      Function.Surjective (fderiv ℂ (Z ∘ e.val.symm) z))
    (hC : ∀ y, IsPreconnected (Z ⁻¹' {y}))
    (rate : Fin d → ℝ)
    (hRate : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ j,
      fderiv ℂ (Z ∘ e.val.symm) z (hs.positive.chartGradient f e z) j =
        (rate j : ℂ) * Z (e.val.symm z) j)
    {p G : FunR} {b : ℝ} (hp : ∀ x, p x = G x / a)
    (hl : TendstoLocallyUniformly (fun t x ↦ exp (-2 * a * t) * (f (Φ t x) + b)) G atTop)
    (hG : ∀ x, hs.positive.gradientSq G x = 2 * a * G x)
    (hlim : ∀ e : Chart n X, ∀ᵐ y ∂volume.restrict (potentialDomain e ⊤),
      limUnder atTop (rescaledMetricMatrix w Φ a e (S y)) = metricMatrix (ddC n X p) e (S y))
    (hP : ∀ (e : Chart n X) z, z ∈ e.val.target →
      let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
      P ^ 2 = P ∧ P.trace = (d : ℂ) ∧
      hs.positive.chartGradient G e z = P *ᵥ hs.positive.chartGradient f e z) :
    ∃ H : V(d) → ℝ, ContDiff ℝ ∞ H ∧ (∀ x, p x = H (Z x)) ∧
    (∀ q v, v ≠ 0 → 0 < localDDC H q ![v, I • v]) ∧
    (∀ (e : Chart n X) z, z ∈ e.val.target →
      let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
      let D := fderiv ℂ (Z ∘ e.val.symm) z
      (∀ v, P *ᵥ v = 0 ↔ D v = 0) ∧ BijOn D (range P.mulVec) univ ∧
      ∀ u v, P *ᵥ u = u →
        w.val e z ![u, I • v] = localDDC H (Z (e.val.symm z)) ![D u, I • D v]) ∧
    (∀ (e : Chart n X) (y : E), S y ∈ e.val.target →
      ∀ {U W : E → E}, DifferentiableAt ℝ U y → DifferentiableAt ℝ W y →
      (∀ᶠ x in 𝓝 y, ((metricMatrix w e (S x))⁻¹ * metricMatrix (ddC n X p) e (S x)) *ᵥ
        S (U x) = S (U x)) →
      (∀ᶠ x in 𝓝 y, ((metricMatrix w e (S x))⁻¹ * metricMatrix (ddC n X p) e (S x)) *ᵥ
        S (W x) = S (W x)) →
      let P := (metricMatrix w e (S y))⁻¹ * metricMatrix (ddC n X p) e (S y)
      let L := fderiv ℝ W y (U y) - fderiv ℝ U y (W y)
      let D := chartRealCovDeriv w e W y (U y)
      P *ᵥ S L = S L ∧ P *ᵥ S D = S D) ∧
    (∀ (e : Chart n X) (y : E), S y ∈ e.val.target → ∀ v,
      chartRealCovDeriv w e (hs.positive.chartRealGradient p e) y v =
        T (((metricMatrix w e (S y))⁻¹ * metricMatrix (ddC n X p) e (S y)) *ᵥ S v)) ∧
    (∀ i, rate i = a) ∧
    ∃ A : V(d) ≃L[ℂ] V(d),
      (∀ z u v, localDDC H z ![u, I • v] = ⟪B (A u), B (A v)⟫) ∧
      ∀ z, 2 * H z = ∑ i, ‖A z i‖ ^ 2 := by
  obtain ⟨H, hH, hf⟩ := hs.exists_smooth_descended_limit hR Φ hγ hZ ho hh hsub hC hp hl
  have hproj := fun e z hz ↦ (hP e z hz).1
  have hD := hs.homogeneous_differential_mul_projection hR Φ hγ hh rate hRate p hlim hproj
  obtain ⟨hpos, hiso, hgeo⟩ :=
    hs.positive.levi_submersion_of_projection Z ho hh hsub p H hH hf hproj hD
  have hHess (e : Chart n X) (y : E) (hy : S y ∈ e.val.target) :=
    hs.chartRealCovDeriv_eq_projection_of_limit G p hp hG hP e hy
  obtain ⟨-, Ψ, -, hγΨ, hscl, hend, hdFlow⟩ := hs.exists_gradient_flow_of_limit G p hp hG hP
  obtain ⟨x, -⟩ := ho 0
  obtain ⟨x₀, -, hx₀⟩ := hend x
  have hsq := hs.positive.gradientSq_of_scaled_limit G p hs.scale_pos hp hG
  have hrate (e : Chart n X) z (hz : z ∈ e.val.target) (i : Fin d) :
      fderiv ℂ (Z ∘ e.val.symm) z (hs.positive.chartGradient p e z) i =
        ((rate i / a : ℝ) : ℂ) * Z (e.val.symm z) i := by
    have hd := (hasDerivAt_id' (G (e.val.symm z))).div_const a
    rw [hs.positive.chartGradient_comp_of_eventuallyEq G p (g := fun x ↦ x / a)
      e hz (Eventually.of_forall hp) hd, ← Complex.coe_smul, map_smul, (hP e z hz).2.2,
      hD e z hz, Pi.smul_apply, hRate e z hz i, smul_eq_mul, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_div]
    ring
  have hunit := hs.positive.rate_eq_of_projected_gradient p Z hh hsub (fun i ↦ rate i / a)
    hrate hD hHess ⟨x₀, hx₀⟩ hsq
  have heq (i) : rate i = a := (div_eq_one_iff_eq hs.scale_pos.ne').mp (hunit i)
  have hdil := hs.positive.dilation_of_projected_gradient f G p hs.scale_pos.ne' hp Ψ hγΨ
    (contMDiff_of_contDiffAt_comp_chart_symm hh)
    (fun e z hz i ↦ by rw [hRate e z hz i, heq i])
    (fun e z hz ↦ by rw [(hP e z hz).2.2, hD e z hz])
  obtain ⟨A, hA, hquad, -⟩ := hs.positive.exists_flat_base_of_gradient_dilations hs.complete p hsq
    Ψ hγΨ hscl hdFlow hZ.continuous (hZ.isCompact_preimage isCompact_singleton) hh hsub hdil
    (fun e z hz ↦ (hiso e z hz).1) (by
      intro e z hz Q
      constructor
      · have hd := (hasDerivAt_id' (G (e.val.symm z))).div_const a
        dsimp only [Q]
        rw [hs.positive.chartGradient_comp_of_eventuallyEq G p (g := fun x ↦ x / a)
          e hz (Eventually.of_forall hp) hd, (hP e z hz).2.2, mulVec_smul,
          mulVec_mulVec, ← sq, hproj e z hz]
      · funext i
        simpa only [hunit i, Complex.ofReal_one, one_mul] using hrate e z hz i) H hH hf x
  exact ⟨H, hH, hf, hpos, hiso, hgeo, hHess, heq, A, hA, hquad⟩

end LeanGeometry.Kahler
