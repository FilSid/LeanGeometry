import LeanGeometry.Bridges.Kahler.ShrinkerRegularSplitting
import LeanGeometry.Bridges.Kahler.ShrinkerJointProjection
import LeanGeometry.Bridges.Kahler.ShrinkerKahlerRigidity
import LeanGeometry.Bridges.Kahler.ShrinkerFanoRigidity

open LeanGeometry.Kahler KAWA Filter Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff

attribute [local instance] realEuclideanModel_manifold

universe u
local notation "V(" j ")" => (Fin j → ℂ)
local notation "I(" j ")" => 𝓘(ℂ, V(j))
local notation "R(" j ")" => EuclideanSpace ℝ (Fin (2 * j))
variable {n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold I(n) ω X] [T3Space X] [ConnectedSpace X]
  {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a c : ℝ}
  (hs : IsKahlerRicciShrinker w f a)
  (hr : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
    0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])

local notation "𝔪(" w "," h ")" =>
  riemannianVolumeMeasure (I := realEuclideanModel n) (M := X) (realMetricOfPositive w h)

include hs hr in
example :
    ∃ k : ℕ, k ≤ n ∧ ∃ (N : Type u) (_ : TopologicalSpace N) (_ : T3Space N)
      (_ : CompactSpace N) (_ : ConnectedSpace N) (_ : ChartedSpace V(n - k) N)
      (_ : IsManifold I(n - k) ω N) (b : ↥(closedForms (n - k) N))
      (F : C^∞⟮𝓘(ℝ, V(n - k)), N; ℝ⟯) (σ : Fin n ≃ Fin k ⊕ Fin (n - k))
      (φ : X ≃ₜ V(k) × N) (h : IsKahlerRicciShrinker b F a),
      IsHolomorphicProduct w b σ φ ∧
      (∀ (e : Chart (n - k) N) z, z ∈ e.val.target →
         ∀ v, 0 ≤ h.positive.ricci.val e z ![v, Complex.I • v]) ∧
      ∀ x, f x = a / 2 * ∑ j, ‖(φ x).1 j‖ ^ 2 + F (φ x).2 :=
  hs.exists_product_via_regular_fibers hr

include hs hr in
example (hp : ∃ (e : Chart n X) (z : V(n)), z ∈ e.val.target ∧
    ∀ v : V(n), v ≠ 0 → 0 < hs.positive.ricci.val e z ![v, Complex.I • v]) :
    CompactSpace X := hs.compactSpace_via_regular_fibers hr hp

include hs hr in
example :
    ∃ k : ℕ, k ≤ n ∧ ∃ (π : X → V(k)) (Φ : Flow ℝ X)
      (m : V(k) → ℝ) (G : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯)
      (N : Type u) (_ : TopologicalSpace N) (_ : T3Space N)
      (_ : CompactSpace N) (_ : ConnectedSpace N) (_ : ChartedSpace V(n - k) N)
      (_ : IsManifold I(n - k) ω N) (b : ↥(closedForms (n - k) N))
      (F : C^∞⟮𝓘(ℝ, V(n - k)), N; ℝ⟯) (σ : Fin n ≃ Fin k ⊕ Fin (n - k))
      (φ : X ≃ₜ V(k) × N) (h : IsKahlerRicciShrinker b F a),
      IsProperMap π ∧ Function.Surjective π ∧ ContMDiff I(n) I(k) ω π ∧
      (∀ x, Function.Surjective (mfderiv I(n) I(k) π x)) ∧
      (∀ y, IsCompact (π ⁻¹' {y}) ∧ IsConnected (π ⁻¹' {y})) ∧
      (∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ) ∧
      (∀ t x, π (Φ t x) = diagonalFlow (fun _ ↦ (a : ℂ)) t (π x)) ∧
      (∀ y, 0 < m y) ∧ (∀ y v, 0 ≤ -localDDC (Real.log ∘ m) y ![v, Complex.I • v]) ∧
      (∀ y, m y = m 0) ∧
      (letI : MeasurableSpace X := borel X
       letI := hs.complete.sigmaCompactSpace
       (hs.positive.measureOfVolume hs.positive.volume).map (euclideanModelEquiv k ∘ π) =
         ENNReal.ofReal (m 0) • (volume : Measure (EuclideanSpace ℂ (Fin k)))) ∧
      (letI : MeasurableSpace X := borel X
       letI := hs.complete.sigmaCompactSpace
       ∀ s ≥ 0, ∃ (A : ↥(closedForms n X)) (hA : IsPositiveForm A),
         (∀ (e : Chart n X) z, z ∈ e.val.target →
           metricMatrix A e z = rescaledMetricMatrix w Φ a e z s) ∧
         ENNReal.ofReal (Real.exp (2 * a * (n - k : ℕ) * s)) • (𝔪(A,hA).map π) =
           𝔪(w,hs.positive).map π) ∧
      (∃ c₀ : ℝ, TendstoLocallyUniformly
        (fun t x ↦ Real.exp (-2 * a * t) * (f (Φ t x) + c₀)) G atTop) ∧
      (∀ x, G x = a / 2 * ∑ i, ‖π x i‖ ^ 2) ∧
      (∀ x, hs.positive.gradientSq G x = 2 * a * G x) ∧
      IsHolomorphicProduct w b σ φ ∧
      (∀ (e : Chart (n - k) N) z, z ∈ e.val.target →
        ∀ v, 0 ≤ h.positive.ricci.val e z ![v, Complex.I • v]) ∧
      (∀ x, (φ x).1 = π x) ∧
      (∀ y, φ '' (π ⁻¹' {y}) = {y} ×ˢ (univ : Set N)) ∧
      ∀ x, f x = G x + F (φ x).2 := by
  obtain ⟨k, Φ, π, hk, hΦ, hπ, hsur, hhol, _, hD, hK, _, _, heq, ⟨B,hB⟩, m, _, hpos,
    _, hcurv, _, _, _, _, hvol, G, _, _, hG, _, hsq, _, N, t, h3, hc, hconn, A, hm,
    b, F, σ, φ, h, prod, sign, pot, first, slices, const, density, _, hGP⟩ :=
    hs.exists_aligned_joint_projection hr
  refine ⟨k, hk, π, Φ, m, G, N, t, h3, hc, hconn, A, hm, b, F, σ, φ, h, hπ, hsur,
    hhol, hD, hK, hΦ, heq, hpos, hcurv, const, density, hvol.2, ⟨B, ?_⟩, hG, hsq,
    prod, sign, first, slices, ?_⟩
  · exact (show (fun x ↦ a / 2 * ∑ i, ‖π x i‖ ^ 2) = ⇑G from (funext hG).symm) ▸ hB
  intro x
  rw [hGP, pot]

include hs in
example (hc : ∀ x, metricScalarAt (realMetricOfPositive w hs.positive) x = c) :
    IsRigid (realMetricOfPositive w hs.positive) ∧
    ∃ k : ℕ, k ≤ n ∧ ∃ (N : Type u) (_ : TopologicalSpace N) (_ : T3Space N)
      (_ : CompactSpace N) (_ : ConnectedSpace N) (_ : ChartedSpace V(n - k) N)
      (_ : IsManifold I(n - k) ω N) (b : ↥(closedForms (n - k) N))
      (F : C^∞⟮𝓘(ℝ, V(n - k)), N; ℝ⟯) (σ : Fin n ≃ Fin k ⊕ Fin (n - k))
      (φ : X ≃ₜ V(k) × N) (h : IsKahlerRicciShrinker b F a)
      (ψ : X ≃ₜ N × R(k)) (η : X ≃ₜ TrivialProductQuotient N k),
      IsHolomorphicProduct w b σ φ ∧ h.positive.ricci = a • b ∧
      firstChernClass b h.positive ∈ kahlerCone (n - k) N ∧
      (∀ y (u v : TangentSpace (realEuclideanModel (n - k)) y),
        ricciTensor (realMetricOfPositive b h.positive) y u v =
          a * (realMetricOfPositive b h.positive).inner y u v) ∧
      (∀ x, (ψ x).1 = (φ x).2) ∧ (∀ x, η x = Quotient.mk'' (ψ x)) ∧
      IsRealProduct w b ψ ∧ IsTrivialQuotientIsometry w b η ∧
      ∃ C : ℝ, (∀ y, F y = C) ∧ ∀ x, f x = a / 2 * ‖(ψ x).2‖ ^ 2 + C := by
  have hsc (x : X) : hs.positive.scalar x = c / 2 := by
    have ht := hs.positive.metricScalarAt_eq_two_mul_scalar
      (realMetricOfPositive_inner w hs.positive) x
    rw [hc] at ht
    exact (eq_div_iff_mul_eq two_ne_zero).mpr ((mul_comm _ _).trans ht.symm)
  obtain ⟨k,hk,N,t,h3,hK,hC,A,hm,b,F,σ,φ,h,prod,ein,realEin,_,_,_,ψ,η,hsnd,hq,iso,quot,C,hF,hf⟩ :=
    hs.exists_rigid_product_with_potential hc
  exact ⟨hs.isRigid_of_constant_scalar hsc, k,hk,N,t,h3,hK,hC,A,hm,b,F,σ,φ,h,ψ,η,prod,ein,
    h.firstChernClass_mem_kahlerCone,realEin,hsnd,hq,iso,quot,C,hF,hf⟩

include hs in
example (hc : ∀ x, hs.positive.scalar x = c) :
    ∃ k : ℕ, k ≤ n ∧ c = a * (n - k : ℕ) ∧
      ∃ (N : Type u) (_ : TopologicalSpace N) (_ : T3Space N)
        (_ : CompactSpace N) (_ : ConnectedSpace N) (_ : ChartedSpace V(n - k) N)
        (_ : IsManifold I(n - k) ω N) (b : ↥(closedForms (n - k) N))
        (F : C^∞⟮𝓘(ℝ, V(n - k)), N; ℝ⟯) (σ : Fin n ≃ Fin k ⊕ Fin (n - k))
        (φ : X ≃ₜ V(k) × N) (h : IsKahlerRicciShrinker b F a),
        IsHolomorphicProduct w b σ φ ∧ h.positive.ricci = a • b ∧
        firstChernClass b h.positive ∈ kahlerCone (n - k) N ∧
        ∃ C : ℝ, ∀ x, f x = a / 2 * ∑ i, ‖(φ x).1 i‖ ^ 2 + C := by
  obtain ⟨k,hk,N,t,h3,hK,hC,A,hm,b,F,σ,φ,h,prod,_,_,_,ht,he,⟨C,hF⟩,hpot⟩ :=
    hs.exists_kahler_einstein_product hc
  refine ⟨k,hk,ht,N,t,h3,hK,hC,A,hm,b,F,σ,φ,h,prod,he,h.firstChernClass_mem_kahlerCone,C,?_⟩
  intro x
  rw [hpot,hF]

include hs in
example :
    IsRigid (realMetricOfPositive w hs.positive) ↔
      ∃ k : ℕ, k ≤ n ∧ ∃ (N : Type u) (_ : TopologicalSpace N) (_ : T3Space N)
        (_ : CompactSpace N) (_ : ConnectedSpace N) (_ : ChartedSpace V(n - k) N)
        (_ : IsManifold I(n - k) ω N) (b : ↥(closedForms (n - k) N))
        (h : IsPositiveForm b) (σ : Fin n ≃ Fin k ⊕ Fin (n - k)) (φ : X ≃ₜ V(k) × N),
        IsHolomorphicProduct w b σ φ ∧ h.ricci = a • b ∧
        firstChernClass b h ∈ kahlerCone (n - k) N ∧
        ∃ C : ℝ, ∀ x, f x = a / 2 * ∑ i, ‖(φ x).1 i‖ ^ 2 + C :=
  hs.isRigid_iff_exists_fano_kahler_einstein_product

open LeanGeometry.Kahler.IsKahlerRicciShrinker
#print axioms exists_product_via_regular_fibers
#print axioms compactSpace_via_regular_fibers
#print axioms exists_aligned_joint_projection
#print axioms exists_joint_projection
#print axioms exists_kahler_einstein_product
#print axioms isRigid_of_constant_scalar
#print axioms isRigid_iff_exists_fano_kahler_einstein_product
#print axioms exists_rigid_product_with_potential
