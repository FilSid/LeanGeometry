module

import LeanGeometry.Bridges.Kahler.ShrinkerRadialFiberVolume
import LeanGeometry.Bridges.Kahler.ShrinkerFibration
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Matrix MeasureTheory Filter Set TopologicalSpace
open Real (exp)
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ComplexOrder Distributions Topology ENNReal

attribute [local instance] realEuclideanModel_manifold
variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V(" k ")" => (Fin k → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin d)
local notation "q" => euclideanModelEquiv d
local notation "μ" => riemannianVolumeMeasure (I := realEuclideanModel n) (M := X)

example
    (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    {π : X → V(d)} (hd : d ≤ n) (hπ : IsProperMap π) (ho : Function.Surjective π)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (π ∘ e.val.symm) z)
    (hr : regularValues n d π id = univ) (hC : ∀ y, IsPreconnected (π ⁻¹' {y}))
    (rate : Fin d → ℝ)
    (hRate : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ j,
      fderiv ℂ (π ∘ e.val.symm) z (hs.positive.chartGradient f e z) j =
        (rate j : ℂ) * π (e.val.symm z) j)
    (heq : ∀ t x, π (Φ t x) = diagonalFlow (fun j ↦ (rate j : ℂ)) t (π x))
    {c : ℝ} (hRad : TendstoLocallyUniformly
      (fun t x ↦ exp (-2 * a * t) * (f (Φ t x) + c))
      (fun x ↦ (a / 2) * ∑ j, ‖π x j‖ ^ 2) atTop)
    (hlog : HasConcaveProjectionDensities hs.positive
      (hs.positive.scalarTransport Φ (a * (n - d : ℕ))) π id d)
    {m : V(d) → ℝ} (hm : Continuous m) (hm₀ : ∀ y, 0 ≤ m y)
    (hmap : letI : MeasurableSpace X := borel X
            letI := hs.complete.sigmaCompactSpace
            (hs.positive.measureOfVolume hs.positive.volume).map (q ∘ π) =
              (volume : Measure E).withDensity (fun y ↦ ENNReal.ofReal (m ((euclideanModelEquiv d).symm y)))) :
    (∀ y, m y = m 0) ∧ 0 < m 0 ∧
    (letI : MeasurableSpace X := borel X
     letI := hs.complete.sigmaCompactSpace
     (hs.positive.measureOfVolume hs.positive.volume).map (q ∘ π) =
       ENNReal.ofReal (m 0) • (volume : Measure E)) ∧
    ∀ y : V(d), ∃ (U : Opens X) (hU : Nonempty U), letI := hU; let F := {x : U // π x.val = y}
      Set.range (fun x : F ↦ x.val.val) = π ⁻¹' {y} ∧
      ∃ (atlas : ChartedSpace V(n - d) F) (hK : CompactSpace F), letI := atlas
        letI := hK
        ∃ hF : IsManifold 𝓘(ℂ, V(n - d)) ω F, letI := hF
          ConnectedSpace F ∧ ∃ (b : ↥(closedForms (n - d) F)) (hb : IsPositiveForm b),
            (∀ (e : Chart (n - d) F) (j : Chart n U) t,
              t ∈ e.val.target → (e.val.symm t).val ∈ j.val.source →
              ContDiffAt ℂ ω (fun z ↦ j.val (e.val.symm z).val) t ∧
              Function.Injective (fderiv ℂ (fun z ↦ j.val (e.val.symm z).val) t) ∧
              ∀ u s, b.val e t ![u,s] =
                (restrictClosed w U).val j (j.val (e.val.symm t).val)
                  ![fderiv ℂ (fun z ↦ j.val (e.val.symm z).val) t u,
                    fderiv ℂ (fun z ↦ j.val (e.val.symm z).val) t s]) ∧
            (hb.measureOfVolume hb.volume) univ = ENNReal.ofReal (m 0) :=
  hs.fiber_volume_eq_of_radial_limit hR Φ hγ hd hπ ho hh hr hC rate hRate heq hRad hlog hm hm₀ hmap

assert_no_sorry IsKahlerRicciShrinker.fiber_volume_eq_of_radial_limit

-- Recover the actual metric density from the original smooth inputs.
example [Nonempty X] (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) :
    letI : MeasurableSpace X := borel X
    letI := hs.complete.sigmaCompactSpace
    ∃ (k : ℕ) (π : X → V(k)) (C : ℝ), IsProperMap π ∧ Function.Surjective π ∧ 0 < C ∧
      (hs.positive.measureOfVolume hs.positive.volume).map ((euclideanModelEquiv k) ∘ π) =
        ENNReal.ofReal C • volume := by
  let : ConnectedSpace X := ⟨inferInstance⟩
  obtain ⟨k, Φ, π, hd, hγ, hπ, ho, _, hh, _, hC, hr, hRate, heq, ⟨c, hRad⟩,
    m, hsm, hp, hmap, _, _, _, hlog, _⟩ := hs.exists_direct_image_submersion hR
  obtain ⟨_, h0, hvol, _⟩ :=
    hs.fiber_volume_eq_of_radial_limit hR Φ hγ hd hπ ho hh hr (fun y ↦ (hC y).2.2)
      (fun _ ↦ a) hRate heq hRad hlog hsm.continuous (fun y ↦ (hp y).le) hmap
  exact ⟨k, π, m 0, hπ, ho, h0, hvol⟩
