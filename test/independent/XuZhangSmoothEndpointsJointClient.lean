import LeanGeometry.Bridges.Kahler.ShrinkerJointProjection
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler Filter Set Function MeasureTheory Matrix TopologicalSpace
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff RealInnerProductSpace Distributions ComplexOrder TensorProduct

namespace SmoothEndpointsJointClientLocal
attribute [local instance] realEuclideanModel_manifold
universe u
local notation "V(" n ")" => (Fin n → ℂ)
local notation "E(" n ")" => EuclideanSpace ℂ (Fin n)
local notation "I(" n ")" => 𝓘(ℂ, V(n))
local notation "Z(" π ")" => {x // π x = 0}
variable {n d : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold I(n) ω X] [T3Space X] [ConnectedSpace X]
  {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}
local notation "M(" w "," h ")" => riemannianVolumeMeasure (I := realEuclideanModel n)
  (M := X) (realMetricOfPositive w h)

-- Require a section ball around every base point, with the same ν and an induced
-- fibre metric over every value of the ball. No assumption of a section is made.
omit [ConnectedSpace X] in
def LocalVolumes (w : ↥(closedForms n X)) (a : ℝ) (Φ : Flow ℝ X)
    (π : X → V(d)) (ν : Measure V(d)) : Prop :=
  let q := euclideanModelEquiv d
  ∀ y₀, ∃ (g : OpenPartialHomeomorph V(d) V(d)) (B : Opens E(d)) (e : Chart n X)
      (R : V(d) → V(n)) (δ : ℝ), y₀ ∈ g.source ∧ 0 < δ ∧
      (B : Set E(d)) = Metric.ball (q (g y₀)) δ ∧
      (∀ y ∈ B, let z := q.symm y
        z ∈ g.target ∧ g.symm z ∈ regularValues n d π id ∧ IsEmbeddedChartAt id g (g.symm z) ∧
        R z ∈ e.val.target ∧ ContDiffAt ℂ ω R z ∧ π (e.val.symm (R z)) = g.symm z) ∧
      let β := fun y : E(d) ↦
        let z := q.symm y
        let J := LinearMap.toMatrix' (fderiv ℂ R z).toLinearMap
        Jᴴ * limUnder atTop (rescaledMetricMatrix w Φ a e (R z)) * J
      let h := fun y : E(d) ↦ ((a / 2) * ∑ i, ‖g.symm (q.symm y) i‖ ^ 2) / a
      (∀ y ∈ B, (β y).PosDef) ∧
      (∀ v : V(d), let L := fun y ↦ 2 * (star v ⬝ᵥ (β y *ᵥ v)).re
        LocallyIntegrableOn L B volume ∧ ∀ η : 𝓓(B, ℝ),
          (∫ y, weakLevi η (q v) y * h y) = ∫ y, η y * L y) ∧
      ∃ (U : Opens X) (_ : Nonempty U) (Vf : ℝ), 0 < Vf ∧
        (∀ x, x ∈ U ↔ π x ∈ g.source ∧ q (g (π x)) ∈ B) ∧
        (∀ y ∈ B, let v := q.symm y
          let L := {x : U // g (π x.val) = v}
          range (fun x : L ↦ x.val.val) = π ⁻¹' {g.symm v} ∧
          ∃ (_ : ChartedSpace V(n-d) L) (_ : CompactSpace L) (_ : IsManifold I(n-d) ω L),
            ConnectedSpace L ∧ ∃ (b : ↥(closedForms (n-d) L)) (hb : IsPositiveForm b),
              (∀ (c : Chart (n-d) L) (j : Chart n U) t,
                t ∈ c.val.target → (c.val.symm t).val ∈ j.val.source →
                ContDiffAt ℂ ω (fun z ↦ j.val (c.val.symm z).val) t ∧
                Injective (fderiv ℂ (fun z ↦ j.val (c.val.symm z).val) t) ∧
                ∀ u s, b.val c t ![u,s] =
                  (restrictClosed w U).val j (j.val (c.val.symm t).val)
                    ![fderiv ℂ (fun z ↦ j.val (c.val.symm z).val) t u,
                      fderiv ℂ (fun z ↦ j.val (c.val.symm z).val) t s]) ∧
              (hb.measureOfVolume hb.volume) univ = ENNReal.ofReal Vf) ∧
        ν.restrict (g.source ∩ g ⁻¹' (q ⁻¹' (B : Set E(d)))) =
          ((volume.restrict (B : Set E(d))).withDensity
            (fun y ↦ ENNReal.ofReal (2 ^ d * Vf * (β y).det.re))).map (g.symm ∘ q.symm)

-- Check the common normalized frame for this very m. The arbitrary positive
-- vertical volume Γ must cancel between norm and integral.
omit [ConnectedSpace X] in
def RankOneNorm (hw : IsPositiveForm w) (π : X → V(d)) (m : V(d) → ℝ) : Prop :=
  ∃ (_ : CompactSpace Z(π)) (_ : ConnectedSpace Z(π))
    (_ : ChartedSpace V(n-d) Z(π)) (_ : IsManifold I(n-d) ω Z(π))
    (b : ↥(closedForms (n-d) Z(π))) (hb : IsPositiveForm b)
    (P : V(n) ≃L[ℂ] (V(d) × V(n-d))) (L : V(d) × Z(π) ≃ₜ X) (c : ℝ),
    0 < c ∧ (∀ y x, π (L (y,x)) = y) ∧ (∀ x, L (0,x) = x.val) ∧
    ContMDiff (I(d).prod I(n-d)) I(n) ω L ∧ ContMDiff I(n) (I(d).prod I(n-d)) ω L.symm ∧
    ∀ y, ∃ T : ℂ ≃ₗ[ℂ] ↥(anticanonicalImage (fun p ↦ L (y,p))),
      (∀ (e : Chart (n-d) Z(π)) p, p ∈ e.val.source →
        (T 1).val p = canonicalFrame e.val p ⊗ₜ[ℂ]
          anticanonicalFrame (directFamilyChart P L.toOpenPartialHomeomorph e) (L (y,p))) ∧
      ∀ Γ : PositiveVolume (n-d) Z(π),
        letI : MeasurableSpace Z(π) := borel Z(π)
        let H := fun p ↦ anticanonicalNormSq hw.volume Γ p (L (y,p)) ((T 1).val p)
        Integrable H (hb.measureOfVolume Γ) ∧ m y = c * ∫ p, H p ∂hb.measureOfVolume Γ

theorem joint (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v,Complex.I • v]) :
    letI : MeasurableSpace X := borel X
    letI := hs.complete.sigmaCompactSpace
    ∃ d ≤ n, ∃ (π : X → V(d)) (Φ : Flow ℝ X) (Ψ : Flow ℝ V(d)) (m : V(d) → ℝ)
      (G p : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯)
      (N : Type u) (_ : TopologicalSpace N) (_ : T3Space N) (_ : CompactSpace N)
      (_ : ConnectedSpace N) (_ : ChartedSpace V(n-d) N) (_ : IsManifold I(n-d) ω N)
      (b : ↥(closedForms (n-d) N)) (F : C^∞⟮𝓘(ℝ, V(n-d)), N; ℝ⟯)
      (σ : Fin n ≃ Fin d ⊕ Fin (n-d)) (φ : X ≃ₜ V(d) × N) (hb : IsKahlerRicciShrinker b F a),
      IsProperMap π ∧ Surjective π ∧ ContMDiff I(n) I(d) ω π ∧
      (∀ x, Surjective (mfderiv I(n) I(d) π x)) ∧ regularValues n d π id = univ ∧
      (∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ) ∧
      (∀ t x, π (Φ t x) = Ψ t (π x)) ∧
      (∀ t y, HasHolomorphicGerm id (Ψ t) y) ∧
      RankOneNorm hs.positive π m ∧ ContDiff ℝ ∞ m ∧ (∀ y, 0 < m y) ∧
      (M(w,hs.positive).map (euclideanModelEquiv d ∘ π) =
        volume.withDensity (fun y ↦ ENNReal.ofReal (m ((euclideanModelEquiv d).symm y)))) ∧
      (∀ y v, 0 ≤ -localDDC (Real.log ∘ m) y ![v, Complex.I • v]) ∧
      (∀ t y, m (diagonalFlow (fun _ ↦ Complex.I * (a : ℂ)) t y) = m y) ∧
      (∀ y, ConcaveOn ℝ (Ici 0) (logDiagonalFlowDensity m (fun _ ↦ a) (2*a*d) (m y) y)) ∧
      (let ν := M(w,hs.positive).map π
       LocalVolumes w a Φ π ν ∧
       (∀ t : ℝ, ν = ENNReal.ofReal (Real.exp (-2*a*d*t)) • ν.map (Ψ (-t))) ∧
       ∀ t ≥ 0, ∃ (A : ↥(closedForms n X)) (hA : IsPositiveForm A),
         (∀ (e : Chart n X) z, z ∈ e.val.target →
           metricMatrix A e z = rescaledMetricMatrix w Φ a e z t) ∧
         ENNReal.ofReal (Real.exp (2*a*(n-d : ℕ)*t)) • (M(A,hA).map π) = ν) ∧
      (∀ x, p x = G x / a) ∧ (∀ x, G x = (a / 2) * ∑ i, ‖π x i‖ ^ 2) ∧
      (∀ (e : Chart n X) z, z ∈ e.val.target →
        let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
        let D := fderiv ℂ (π ∘ e.val.symm) z
        let J := LinearMap.toMatrix' D.toLinearMap
        P ^ 2 = P ∧ P.trace = (d : ℂ) ∧
        2 * ((metricMatrix w e z)⁻¹ * metricMatrix (ddC n X G) e z).trace.re = 2 * a * d ∧
        metricMatrix (ddC n X p) e z = (1 / 2 : ℝ) • (Jᴴ * J) ∧
        (∀ v, P *ᵥ v = 0 ↔ D v = 0) ∧
        (∀ u v, v ∈ range P.mulVec → realMetricPairing (w.val e z)
            (euclideanModelEquiv n u) (euclideanModelEquiv n v) =
          ⟪euclideanModelEquiv d (D u), euclideanModelEquiv d (D v)⟫) ∧
        BijOn D (range P.mulVec) univ) ∧
      IsHolomorphicProduct w b σ φ ∧
      (∀ (g : Chart (n-d) N) z, z ∈ g.val.target →
        ∀ v, 0 ≤ hb.positive.ricci.val g z ![v, Complex.I • v]) ∧
      (∀ x, f x = (a / 2) * ∑ i, ‖(φ x).1 i‖ ^ 2 + F (φ x).2) ∧
      (∀ x, G x = (a / 2) * ∑ i, ‖(φ x).1 i‖ ^ 2) ∧
      (∀ y, IsCompact (π ⁻¹' {y}) ∧ IsConnected (π ⁻¹' {y}) ∧
        ∃ z₀, φ '' (π ⁻¹' {y}) = {z₀} ×ˢ (univ : Set N)) := by
  obtain ⟨d,Φ,π,hd,hγ,hpr,ho,hm,hh,hsub,hfib,hS,hr,he,⟨c,hRad⟩,m,
      hsm,hpos,hmap,hcur,hrot,hconc,hlog,hnorm,hvol,G,p,hp,hG,_,_,hgeom,
      N,t,h₃,hcomp,hconn,C,hN,b,F,σ,φ,hb,hprod,hRic,hpot,hfull,hGφ⟩ :=
    hs.exists_joint_projection hR
  let Ψ := diagonalFlow (fun _ : Fin d ↦ (a : ℂ))
  refine ⟨d,hd,π,Φ,Ψ,m,G,p,N,t,h₃,hcomp,hconn,C,hN,b,F,σ,φ,hb,hpr,ho,hm,hsub,hS,hγ,
    he,diagonalFlow_hasHolomorphicGerm _,hnorm,hsm,hpos,?_,hcur,hrot,
    fun y ↦ (hconc _ _ (hpos y) y).1,⟨?_,hvol⟩,hp,hG,?_,hprod,hRic,hpot,hGφ,?_⟩
  · let := hs.complete.sigmaCompactSpace
    rw [← hs.positive.measureOfVolume_volume]
    exact hmap
  · obtain ⟨_,_,_,_,_,_,_,_,hball⟩ :=
      hs.measure_eq_of_radial_limit hR Φ hγ hd hpr ho hh hS
        (fun y ↦ (hfib y).2.2) (fun _ ↦ a) hr he hRad hlog
    intro y₀
    obtain ⟨x,rfl⟩ := ho y₀
    have hreg : π x ∈ regularValues n d π id := by rw [hS]; exact mem_univ _
    obtain ⟨g,hg⟩ := hreg.1
    let e := achart V(n) x
    obtain ⟨B,_,R,hx,_,_,_,⟨δ,hδ,hB⟩,hU,hsec,_⟩ :=
      exists_regular_inverse_ball σ hpr (continuous_id (X := V(d))) hh e (mem_chart_source _ _) hg hreg
    obtain ⟨hposβ,hw,U,hu,hne,_,_,Vf,hVf,hF,_,hν⟩ := hball g B e R ⟨_,δ,hδ,hB⟩ hsec
    exact ⟨g,B,e,R,δ,((hU x).mp hx).1,hδ,hB,hsec,hposβ,hw,U,hne,Vf,hVf,hu,hF,hν⟩
  · intro e z hz
    obtain ⟨hP,ht,_,hΔ,_,hGram,hker,_,hi,hbij⟩ := (hgeom e).2.1 z hz
    exact ⟨hP,ht,hΔ,hGram,hker,hi,hbij⟩
  exact fun y ↦ ⟨(hfib y).1,(hfib y).2,hfull y (by rw [hS]; exact mem_univ _)⟩

assert_no_sorry joint
#print axioms joint
assert_no_sorry IsKahlerRicciShrinker.exists_joint_projection
assert_no_sorry IsKahlerRicciShrinker.measure_eq_of_radial_limit
#print axioms IsKahlerRicciShrinker.exists_joint_projection
#print axioms IsKahlerRicciShrinker.measure_eq_of_radial_limit
end SmoothEndpointsJointClientLocal
