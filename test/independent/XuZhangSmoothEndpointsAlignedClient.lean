import LeanGeometry.Bridges.Kahler.ShrinkerJointProjection
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler Filter Set Function MeasureTheory Matrix TopologicalSpace
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff RealInnerProductSpace

namespace SmoothEndpointsAlignedClientLocal
attribute [local instance] realEuclideanModel_manifold
universe u
local notation "V(" k ")" => (Fin k → ℂ)
local notation "E(" k ")" => EuclideanSpace ℂ (Fin k)
local notation "I(" k ")" => 𝓘(ℂ, V(k))
variable {n d : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold I(n) ω X] [T3Space X] [ConnectedSpace X]
  {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯
local notation "M(" w "," h ")" => riemannianVolumeMeasure (I := realEuclideanModel n)
  (M := X) (realMetricOfPositive w h)

-- Require the original metric on each full fibre, with one constant independent of y.
omit [ConnectedSpace X] in
def FiberVolumes (w : ↥(closedForms n X)) (π : X → V(d)) (c : ℝ) : Prop :=
  ∀ y, ∃ (U : Opens X) (_ : Nonempty U),
    let L := {x : U // π x.val = y}
    range (fun x : L ↦ x.val.val) = π ⁻¹' {y} ∧
    ∃ (_ : ChartedSpace V(n-d) L) (_ : CompactSpace L) (_ : IsManifold I(n-d) ω L),
      ConnectedSpace L ∧ ∃ (b : ↥(closedForms (n-d) L)) (hb : IsPositiveForm b),
        (∀ (e : Chart (n-d) L) (j : Chart n U) t,
          t ∈ e.val.target → (e.val.symm t).val ∈ j.val.source →
          ContDiffAt ℂ ω (fun z ↦ j.val (e.val.symm z).val) t ∧
          Injective (fderiv ℂ (fun z ↦ j.val (e.val.symm z).val) t) ∧
          ∀ u v, b.val e t ![u,v] =
            (restrictClosed w U).val j (j.val (e.val.symm t).val)
              ![fderiv ℂ (fun z ↦ j.val (e.val.symm z).val) t u,
                fderiv ℂ (fun z ↦ j.val (e.val.symm z).val) t v]) ∧
        (hb.measureOfVolume hb.volume) univ = ENNReal.ofReal c

-- The orthonormal parallel fields must come from these coordinates of π.
omit [ConnectedSpace X] in
def LiftedCoordinates (hw : IsPositiveForm w) (π : X → V(d)) : Prop :=
  ∃ s r : Fin d → FunR,
    (∀ x i, π x i = (s i x : ℂ) + Complex.I * (r i x : ℂ)) ∧
    (∀ i (e : Chart n X) z, z ∈ e.val.target →
      hw.chartGradient (r i) e z = Complex.I • hw.chartGradient (s i) e z) ∧
    (∀ i (e : Chart n X) y, S y ∈ e.val.target → ∀ v,
      chartRealCovDeriv w e (hw.chartRealGradient (s i) e) y v = 0) ∧
    (∀ i (e : Chart n X) y, S y ∈ e.val.target → ∀ v,
      chartRealCovDeriv w e (hw.chartRealGradient (r i) e) y v = 0) ∧
    (∀ i j x, hw.gradientPair (s i) (s j) x = if i = j then 1 else 0) ∧
    (∀ i j x, hw.gradientPair (r i) (r j) x = if i = j then 1 else 0) ∧
    (∀ i j x, hw.gradientPair (s i) (r j) x = 0) ∧
    (∀ i (e : Chart n X) z, z ∈ e.val.target →
      fderiv ℂ (π ∘ e.val.symm) z (hw.chartGradient (s i) e z) = Pi.single i 1)

theorem aligned (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v,Complex.I • v]) :
    letI : MeasurableSpace X := borel X
    letI := hs.complete.sigmaCompactSpace
    ∃ d ≤ n, ∃ (π : X → V(d)) (Φ : Flow ℝ X) (Ψ : Flow ℝ V(d)) (m : V(d) → ℝ)
      (G p : FunR) (N : Type u) (_ : TopologicalSpace N) (_ : T3Space N)
      (_ : CompactSpace N) (_ : ConnectedSpace N) (_ : ChartedSpace V(n-d) N)
      (_ : IsManifold I(n-d) ω N) (b : ↥(closedForms (n-d) N))
      (F : C^∞⟮𝓘(ℝ, V(n-d)), N; ℝ⟯) (σ : Fin n ≃ Fin d ⊕ Fin (n-d))
      (φ : X ≃ₜ V(d) × N) (hb : IsKahlerRicciShrinker b F a),
      IsProperMap π ∧ Surjective π ∧ ContMDiff I(n) I(d) ω π ∧
      (∀ x, Surjective (mfderiv I(n) I(d) π x)) ∧ regularValues n d π id = univ ∧
      (∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ) ∧
      (∀ t x, π (Φ t x) = Ψ t (π x)) ∧
      (∀ y, m y = m 0) ∧ 0 < m 0 ∧ FiberVolumes w π (m 0) ∧
      M(w,hs.positive).map (euclideanModelEquiv d ∘ π) =
        ENNReal.ofReal (m 0) • (volume : Measure E(d)) ∧
      (let ν := M(w,hs.positive).map π
       (∀ t : ℝ, ν = ENNReal.ofReal (Real.exp (-2*a*d*t)) • ν.map (Ψ (-t))) ∧
       ∀ t ≥ 0, ∃ (A : ↥(closedForms n X)) (hA : IsPositiveForm A),
         (∀ (e : Chart n X) z, z ∈ e.val.target →
           metricMatrix A e z = rescaledMetricMatrix w Φ a e z t) ∧
         ENNReal.ofReal (Real.exp (2*a*(n-d : ℕ)*t)) • (M(A,hA).map π) = ν) ∧
      LiftedCoordinates hs.positive π ∧
      (∀ x, p x = G x / a) ∧ (∀ x, G x = (a / 2) * ∑ i, ‖π x i‖ ^ 2) ∧
      (∀ (e : Chart n X) (y : E(n)), S y ∈ e.val.target → ∀ v,
        chartRealCovDeriv w e (hs.positive.chartRealGradient p e) y v =
          T (((metricMatrix w e (S y))⁻¹ * metricMatrix (ddC n X p) e (S y)) *ᵥ S v)) ∧
      (∀ (e : Chart n X) (y : E(n)), S y ∈ e.val.target → ∀ u v b,
        let P := fun x (s : E(n)) ↦
          T (((metricMatrix w e (S x))⁻¹ * metricMatrix (ddC n X p) e (S x)) *ᵥ S s)
        chartRealCovDeriv w e (fun x ↦ P x v) y u = P y (chartRealConnection w e y u v) ∧
        chartRealCurvature w e y u v (P y b) = 0) ∧
      IsHolomorphicProduct w b σ φ ∧
      (∀ (g : Chart (n-d) N) z, z ∈ g.val.target →
        ∀ v, 0 ≤ hb.positive.ricci.val g z ![v, Complex.I • v]) ∧
      (∀ x, f x = (a / 2) * ∑ i, ‖π x i‖ ^ 2 + F (φ x).2) ∧
      (∀ x, (φ x).1 = π x) ∧
      ∀ y, φ '' (π ⁻¹' {y}) = {y} ×ˢ (univ : Set N) := by
  obtain ⟨d,Φ,π,hd,hγ,hpr,ho,hm,hh,hsub,hfib,hS,hr,he,⟨c,hRad⟩,m,
      hsm,hpos,hmap,_,_,_,hlog,_,hvol,G,p,hp,hG,_,_,hgeom,
      N,t,h₃,hcomp,hconn,C,hN,b,F,σ,φ,hb,hprod,hRic,hpot,hφ,hslice,hconst,hμ,hHess,_⟩ :=
    hs.exists_aligned_joint_projection hR
  let Ψ := diagonalFlow (fun _ : Fin d ↦ (a : ℂ))
  obtain ⟨_,_,_,hV⟩ := hs.fiber_volume_eq_of_radial_limit hR Φ hγ hd hpr ho hh hS
    (fun y ↦ (hfib y).2.2) (fun _ ↦ a) hr he hRad hlog hsm.continuous (fun y ↦ (hpos y).le) hmap
  obtain ⟨_,_,s,r,hZ,hI,hDs,hDr,hss,hrr,hsr,hdZ,_⟩ :=
    hs.regular_geometry_with_frame_of_radial_limit hR Φ hγ hd hpr ho hh hS
      (fun y ↦ (hfib y).2.2) (fun _ ↦ a) hr hRad hlog
  refine ⟨d,hd,π,Φ,Ψ,m,G,p,N,t,h₃,hcomp,hconn,C,hN,b,F,σ,φ,hb,hpr,ho,hm,hsub,hS,hγ,
    he,hconst,hpos 0,hV,?_,hvol,⟨s,r,hZ,hI,hDs,hDr,hss,hrr,hsr,hdZ⟩,hp,hG,hHess,
    fun e ↦ (hgeom e).2.2,hprod,hRic,?_,hφ,hslice⟩
  · let := hs.complete.sigmaCompactSpace
    rw [← hs.positive.measureOfVolume_volume]
    exact hμ
  intro x
  rw [hpot,hφ]

assert_no_sorry aligned
#print axioms aligned
assert_no_sorry IsKahlerRicciShrinker.exists_aligned_joint_projection
assert_no_sorry IsKahlerRicciShrinker.fiber_volume_eq_of_radial_limit
assert_no_sorry IsKahlerRicciShrinker.regular_geometry_with_frame_of_radial_limit
assert_no_sorry IsKahlerRicciShrinker.exists_product_of_parallel_submersion
#print axioms IsKahlerRicciShrinker.exists_aligned_joint_projection
#print axioms IsKahlerRicciShrinker.fiber_volume_eq_of_radial_limit
#print axioms IsKahlerRicciShrinker.regular_geometry_with_frame_of_radial_limit
#print axioms IsKahlerRicciShrinker.exists_product_of_parallel_submersion
end SmoothEndpointsAlignedClientLocal
