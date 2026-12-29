import LeanGeometry.Bridges.Kahler.ShrinkerFamilyProduct
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler Set Filter MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff

attribute [local instance] realEuclideanModel_manifold

universe u
local notation "V(" j ")" => (Fin j → ℂ)
local notation "I(" j ")" => 𝓘(ℂ, V(j))
local notation "E(" j ")" => EuclideanSpace ℂ (Fin j)

variable {n d : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X] [T3Space X] [ConnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}

local notation "μ(" w "," h ")" =>
  riemannianVolumeMeasure (I := realEuclideanModel n) (M := X) (realMetricOfPositive w h)

-- Work with the caller's family Z, with no norm, saturation or parallelism supplied.
example (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hΦ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (Z : X → V(d)) (hZ : IsProperMap Z)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (hr : regularValues n d Z id = univ)
    (hq : ∀ (e : Chart n X) z, z ∈ e.val.target →
      fderiv ℂ (Z ∘ e.val.symm) z (hs.positive.chartGradient f e z) =
        (a : ℂ) • Z (e.val.symm z))
    [CompactSpace {x // Z x = 0}] [ConnectedSpace {x // Z x = 0}]
    [ChartedSpace V(n - d) {x // Z x = 0}]
    [IsManifold I(n - d) ω {x // Z x = 0}]
    (b : ↥(closedForms (n - d) {x // Z x = 0})) (hb : IsPositiveForm b)
    (P : V(n) ≃L[ℂ] (V(d) × V(n - d))) (τ : V(d) × {x // Z x = 0} ≃ₜ X)
    (hτ : ∀ y x, Z (τ (y,x)) = y) (h₀ : ∀ x, τ (0,x) = x.val)
    (hT : ContMDiff (I(d).prod I(n - d)) I(n) ω τ)
    (hTi : ContMDiff I(n) (I(d).prod I(n - d)) ω τ.symm) :
    d ≤ n ∧ ∃ (A : V(d) ≃L[ℂ] V(d)) (m : V(d) → ℝ) (G : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯)
      (N : Type u) (_ : TopologicalSpace N) (_ : T3Space N)
      (_ : CompactSpace N) (_ : ConnectedSpace N) (_ : ChartedSpace V(n - d) N)
      (_ : IsManifold I(n - d) ω N) (β : ↥(closedForms (n - d) N))
      (F : C^∞⟮𝓘(ℝ, V(n - d)), N; ℝ⟯) (h : IsKahlerRicciShrinker β F a)
      (σ : Fin n ≃ Fin d ⊕ Fin (n - d)) (φ : X ≃ₜ V(d) × N),
      (∀ (g : Chart (n - d) N) z, z ∈ g.val.target →
          ∀ v, 0 ≤ h.positive.ricci.val g z ![v, Complex.I • v]) ∧
      IsHolomorphicProduct w β σ φ ∧ (∀ x, (φ x).1 = A (Z x)) ∧
      (∀ y, φ '' (Z ⁻¹' {y}) = {A y} ×ˢ (univ : Set N)) ∧
      (∀ x, f x = G x + F (φ x).2) ∧
      (∀ x, G x = a / 2 * ∑ j, ‖A (Z x) j‖ ^ 2) ∧
      (∃ c : ℝ, TendstoLocallyUniformly
        (fun t x ↦ Real.exp (-2 * a * t) * (f (Φ t x) + c)) G atTop) ∧
      (∀ y, 0 < m y ∧ m y = m 0) ∧
      (∀ y v, 0 ≤ -localDDC (Real.log ∘ m) y ![v, Complex.I • v]) ∧
      (letI : MeasurableSpace X := borel X
       letI := hs.complete.sigmaCompactSpace
       (hs.positive.measureOfVolume hs.positive.volume).map (euclideanModelEquiv d ∘ A ∘ Z) =
          ENNReal.ofReal (m 0) • (volume : Measure E(d))) ∧
      (letI : MeasurableSpace X := borel X
       letI := hs.complete.sigmaCompactSpace
       ∀ t ≥ 0, ∃ (B : ↥(closedForms n X)) (hB : IsPositiveForm B),
          (∀ (e : Chart n X) z, z ∈ e.val.target →
            metricMatrix B e z = rescaledMetricMatrix w Φ a e z t) ∧
          ENNReal.ofReal (Real.exp (2 * a * (n - d : ℕ) * t)) • (μ(B,hB).map (A ∘ Z)) =
            μ(w,hs.positive).map (A ∘ Z)) := by
  obtain ⟨A,hd,_,_,_,_,_,_,_,_,_,⟨c,hc⟩,m,_,hm,_,hcurv,_,_,_,_,hvol,G,_,_,hG,_,_,_,
    N,t,h3,hK,hC,C,hmN,β,F,σ,φ,h,prod,sign,pot,first,slices,hconst,hμ,_,hGP⟩ :=
    hs.exists_aligned_product_of_trivialized_submersion hR Φ hΦ Z hZ hh hr
      (fun e z hz j ↦ congrFun (hq e z hz) j)
      ⟨inferInstance, inferInstance, inferInstance, inferInstance, b, hb, P, τ, hτ, h₀, hT, hTi⟩
  refine ⟨hd,A,m,G,N,t,h3,hK,hC,C,hmN,β,F,h,σ,φ,sign,prod,first,?_,?_,hG,⟨c,?_⟩,
    fun y ↦ ⟨hm y,hconst y⟩,hcurv,hμ,hvol.2⟩
  · intro y
    have hpre : Z ⁻¹' {y} = (A ∘ Z) ⁻¹' {A y} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, Function.comp_apply, A.injective.eq_iff]
    rw [hpre]
    exact slices (A y)
  · intro x
    rw [hGP,pot]
  · exact (show (fun x ↦ a / 2 * ∑ j, ‖(A ∘ Z) x j‖ ^ 2) = ⇑G from (funext hG).symm) ▸ hc

open LeanGeometry.Kahler.IsKahlerRicciShrinker
assert_no_sorry exists_aligned_product_of_trivialized_submersion
assert_no_sorry exists_aligned_product_of_radial_density
assert_no_sorry exists_direct_image_of_trivialized_submersion
assert_no_sorry exists_density_of_trivialization
#print axioms exists_aligned_product_of_trivialized_submersion
#print axioms exists_aligned_product_of_radial_density
#print axioms exists_direct_image_of_trivialized_submersion
#print axioms exists_density_of_trivialization
