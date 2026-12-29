module

import LeanGeometry.Bridges.Kahler.ShrinkerFlatBase
import LeanGeometry.Bridges.Kahler.ShrinkerProjectionDensity
import LeanGeometry.Bridges.Kahler.ShrinkerHomogeneousBound
import LeanGeometry.Bridges.Kahler.SmoothVolumeTrace
import LeanGeometry.Bridges.Kahler.HorizontalBackwardFlow
import LeanGeometry.Bridges.Kahler.GradientFlow
import Mathlib.Util.AssertNoSorry

/-! Independent client of XZ L689–765 on a given homogeneous holomorphic submersion. -/

open LeanGeometry.Kahler KAWA Matrix Filter Set
open Complex (I)
open Real (exp)
open scoped ContDiff Manifold Topology RealInnerProductSpace

local notation "V(" j ")" => (Fin j → ℂ)
variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold 𝓘(ℂ, V(n)) ω X] [T3Space X] [PreconnectedSpace X]
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "B" => euclideanModelEquiv d
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "T" => euclideanModelEquiv n
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯

example {w : ↥(closedForms n X)} {f : FunR} {a : ℝ}
    (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, I • v])
    {Z : X → V(d)} (hZ : IsProperMap Z) (ho : Function.Surjective Z)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (hsub : ∀ (e : Chart n X) z, z ∈ e.val.target →
      Function.Surjective (fderiv ℂ (Z ∘ e.val.symm) z))
    (hC : ∀ y, IsPreconnected (Z ⁻¹' {y}))
    (rate : Fin d → ℝ)
    (hRate : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ j,
      fderiv ℂ (Z ∘ e.val.symm) z (hs.positive.chartGradient f e z) j =
        (rate j : ℂ) * Z (e.val.symm z) j) :
    ∃ (b : ℝ) (Φ : Flow ℝ X) (G p : FunR) (H : V(d) → ℝ) (A : V(d) ≃L[ℂ] V(d)),
      (∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ) ∧
      TendstoLocallyUniformly (fun t x ↦ exp (-2 * a * t) * (f (Φ t x) + b)) G atTop ∧
      (∀ x, p x = G x / a) ∧ ContDiff ℝ ∞ H ∧ (∀ x, p x = H (Z x)) ∧
      (∀ q v, v ≠ 0 → 0 < localDDC H q ![v, I • v]) ∧
      (∀ (e : Chart n X) z, z ∈ e.val.target →
        let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
        let D := fderiv ℂ (Z ∘ e.val.symm) z
        (∀ v, P *ᵥ v = 0 ↔ D v = 0) ∧ BijOn D (range P.mulVec) univ ∧
        ∀ u v, P *ᵥ u = u →
          w.val e z ![u, I • v] = localDDC H (Z (e.val.symm z)) ![D u, I • D v]) ∧
      (∀ (e : Chart n X) (y : E), S y ∈ e.val.target → ∀ v,
        chartRealCovDeriv w e (hs.positive.chartRealGradient p e) y v =
          T (((metricMatrix w e (S y))⁻¹ * metricMatrix (ddC n X p) e (S y)) *ᵥ S v)) ∧
      (∀ (e : Chart n X) (y : E), S y ∈ e.val.target →
        ∀ {U W : E → E}, DifferentiableAt ℝ U y → DifferentiableAt ℝ W y →
        (∀ᶠ x in 𝓝 y, ((metricMatrix w e (S x))⁻¹ * metricMatrix (ddC n X p) e (S x)) *ᵥ
          S (U x) = S (U x)) →
        (∀ᶠ x in 𝓝 y, ((metricMatrix w e (S x))⁻¹ * metricMatrix (ddC n X p) e (S x)) *ᵥ
          S (W x) = S (W x)) →
        let P := (metricMatrix w e (S y))⁻¹ * metricMatrix (ddC n X p) e (S y)
        let C := fderiv ℝ W y (U y) - fderiv ℝ U y (W y)
        let D := chartRealCovDeriv w e W y (U y)
        P *ᵥ S C = S C ∧ P *ᵥ S D = S D) ∧
      (∀ i, rate i = a) ∧
      (∀ z u v, localDDC H z ![u, I • v] = ⟪B (A u), B (A v)⟫) ∧
      (∀ z, 2 * H z = ∑ i, ‖A z i‖ ^ 2) ∧
      ∀ x, ∃ L : V(d) → X, Continuous L ∧ IsClosed (range L) ∧ L (Z x) = x ∧
        (∀ z, Z (L z) = z) ∧ (∀ z, 2 * p (L z) = ∑ i, ‖A z i‖ ^ 2) ∧
        (∀ (e : Chart n X) t, L t ∈ e.val.source →
          let z := e.val (L t)
          let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
          let D := fderiv ℂ (Z ∘ e.val.symm) z
          let J := fderiv ℂ (e.val ∘ L) t
          ContDiffAt ℂ ω (e.val ∘ L) t ∧ (∀ v, D (J v) = v) ∧
          (∀ v, J (D v) = P *ᵥ v) ∧ (∀ u, P *ᵥ J u = J u) ∧
          ∀ u v, w.val e z ![J u, I • J v] = ⟪B (A u), B (A v)⟫) ∧
        ∀ (Ω : Set ℝ), IsOpen Ω → IsPreconnected Ω → ∀ γ : ℝ → X, ContinuousOn γ Ω →
          (∀ t ∈ Ω, ∀ e : Chart n X, γ t ∈ e.val.source →
            let z := e.val (γ t)
            let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
            DifferentiableAt ℝ (e.val ∘ γ) t ∧
            ∀ v, P *ᵥ fderiv ℝ (e.val ∘ γ) t v = fderiv ℝ (e.val ∘ γ) t v) →
          ∀ t ∈ Ω, γ t ∈ range L → ∀ j ∈ Ω, γ j ∈ range L := by
  obtain ⟨Φ, -, hγ, -⟩ := hs.exists_gradient_flow hR
  have hhol := contMDiff_of_contDiffAt_comp_chart_symm hh
  have hr : regularValues n d Z id = univ := by
    apply regularValues_id_eq_univ hhol
    intro x
    rw [((hhol x).mdifferentiableAt (by simp)).mfderiv_abuse,
      ModelWithCorners.range_eq_univ, fderivWithin_univ]
    exact hsub (achart V(n) x) _ ((achart V(n) x).val.map_source (mem_chart_source _ _))
  obtain ⟨x₀, -⟩ := ho 0
  let e₀ := achart V(n) x₀
  have hd : d ≤ n := by
    have h := LinearMap.finrank_le_finrank_of_surjective
      (f := (fderiv ℂ (Z ∘ e₀.val.symm) (e₀.val x₀)).toLinearMap)
      (hsub e₀ _ (e₀.val.map_source (mem_chart_source _ _)))
    simpa only [Module.finrank_pi, Fintype.card_fin] using h
  let σ : Fin n ≃ Fin d ⊕ Fin (n - d) := Fintype.equivOfCardEq (by
    simp only [Fintype.card_fin, Fintype.card_sum, Nat.add_sub_of_le hd])
  obtain ⟨b, G, p, hp, hl, -, -, hG, hlim⟩ :=
    hs.smooth_limit_of_regular_fibers hR Φ hγ σ hZ ho (continuous_id (X := V(d))) hh
      (fun _ ↦ Eventually.of_forall fun _ ↦ by rw [hr]; exact mem_univ _) (fun y _ ↦ hC y)
      (by
        intro _ e z hz _
        obtain ⟨C, hC₀, h⟩ := hs.homogeneous_differential_bound hR Φ hγ hh rate hRate
          (isCompact_singleton (x := e.val.symm z))
        exact ⟨C, hC₀, h e z hz (mem_singleton _)⟩)
      (fun _ ↦ hs.hasConcaveProjectionDensities_of_regular_fibers hR Φ hγ hZ ho hh
        (fun y _ ↦ hC y))
  have hP (e : Chart n X) z (hz : z ∈ e.val.target) :
      let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
      P ^ 2 = P ∧ P.trace = (d : ℂ) ∧
        hs.positive.chartGradient G e z = P *ᵥ hs.positive.chartGradient f e z := by
    obtain ⟨hpj, ht, hg, -⟩ := (hlim e).2 z hz
    exact ⟨hpj, ht, hg⟩
  obtain ⟨H, hH, hf, hpos, hiso, hgeo, hHess, heq, A, hA, hquad⟩ :=
    hs.exists_flat_base_of_smooth_limit hR Φ hγ hZ ho hh hsub hC rate hRate hp hl hG
      (fun e ↦ (hlim e).1) hP
  refine ⟨b, Φ, G, p, H, A, hγ, hl, hp, hH, hf, hpos, hiso, hHess, hgeo, heq, hA, hquad, ?_⟩
  obtain ⟨-, Ψ, -, hγΨ, hscl, -, hdFlow⟩ := hs.exists_gradient_flow_of_limit G p hp hG hP
  have hD := hs.homogeneous_differential_mul_projection hR Φ hγ hh rate hRate p
    (fun e ↦ (hlim e).1) (fun e z hz ↦ (hP e z hz).1)
  have hdil := hs.positive.dilation_of_projected_gradient f G p hs.scale_pos.ne' hp Ψ hγΨ
    hhol (fun e z hz i ↦ by rw [hRate e z hz i, heq i])
    (fun e z hz ↦ by rw [(hP e z hz).2.2, hD e z hz])
  intro x
  obtain ⟨L, hLc, hcl, hx, hL, -, hJ, hmax⟩ :=
    hs.positive.exists_flat_leaf_of_gradient_dilations hs.complete p
      (hs.positive.gradientSq_of_scaled_limit G p hs.scale_pos hp hG)
      Ψ hγΨ hscl hdFlow hZ.continuous (hZ.isCompact_preimage isCompact_singleton) hh hsub hdil
      (fun e z hz ↦ (hiso e z hz).1) x
  refine ⟨L, hLc, hcl, hx, hL, fun z ↦ by rw [hf, hL, hquad], ?_, hmax ℝ⟩
  intro e t he z P D J
  obtain ⟨ha, hd', hj, ht', -⟩ := hJ e t he
  refine ⟨ha, hd', hj, ht', fun u v ↦ ?_⟩
  have h := (hiso e z (e.val.map_source he)).2.2 (J u) (J v) (ht' u)
  rw [h, hA, hd', hd']

assert_no_sorry IsKahlerRicciShrinker.exists_flat_base_of_smooth_limit
assert_no_sorry IsPositiveForm.exists_flat_base_of_gradient_dilations
assert_no_sorry IsPositiveForm.levi_submersion_of_projection
assert_no_sorry IsPositiveForm.rate_eq_of_projected_gradient
#print axioms IsKahlerRicciShrinker.exists_flat_base_of_smooth_limit
#print axioms IsPositiveForm.exists_flat_base_of_gradient_dilations
#print axioms IsPositiveForm.levi_submersion_of_projection
#print axioms IsPositiveForm.rate_eq_of_projected_gradient
#print axioms IsKahlerRicciShrinker.hasConcaveProjectionDensities_of_regular_fibers
#print axioms IsKahlerRicciShrinker.homogeneous_differential_bound
