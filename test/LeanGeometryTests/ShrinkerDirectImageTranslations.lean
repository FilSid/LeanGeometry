module

import LeanGeometry.Bridges.Kahler.DirectImageTranslations
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler Complex Set MeasureTheory
open scoped Manifold ContDiff

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)
local notation "N(" Z ")" => {x // Z x = 0}

variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X] {w : ↥(closedForms n X)}

example [T2Space X] [SigmaCompactSpace X]
    (hw : IsPositiveForm w) {N : Type*} [TopologicalSpace N] [ChartedSpace V(r) N]
    [IsManifold I(r) ω N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
    {b : ↥(closedForms r N)} (hb : IsPositiveForm b)
    (P : V(n) ≃L[ℂ] (V(d) × V(r))) (T : V(d) × N ≃ₜ X)
    (hT : ContMDiff (I(d).prod I(r)) I(n) ω T)
    (hR : ContMDiff I(n) (I(d).prod I(r)) ω T.symm)
    (Z : X → V(d)) (hbase : ∀ y x, Z (T (y,x)) = y) :
    ∃ C : ℝ, 0 < C ∧ ∀ Θ : PositiveVolume n X,
      (∀ (q : Chart n X) z, z ∈ q.val.target →
        ∀ u, 0 ≤ (ricciVolume Θ).val q z ![u,I • u]) →
      letI : MeasurableSpace X := borel X
      letI : MeasurableSpace N := borel N
      let m := fun y ↦ C * (hb.measureOfVolume (directFiberVolume P T.toOpenPartialHomeomorph
        hT.contMDiffOn hR.contMDiffOn Θ y (fun _ ↦ trivial))).real univ
      ContDiff ℝ ∞ m ∧ (∀ y, 0 < m y ∧ ∀ v, 0 ≤ -(localDDC (Real.log ∘ m) y ![v,I • v])) ∧
        (hw.measureOfVolume Θ).map (euclideanModelEquiv d ∘ Z) =
          (volume : Measure E(d)).withDensity
            (fun p ↦ ENNReal.ofReal (m ((euclideanModelEquiv d).symm p))) :=
  exists_directImage_of_compact_trivialization hw hb P T hT hR Z hbase

variable [T3Space X] {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)

example [ConnectedSpace X]
    (hs : IsKahlerRicciShrinker w f a)
    (hRic : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v, 0 ≤ hs.positive.ricci.val e z ![v,I • v])
    (s r : Fin d → FunR) (Z : X → V(d)) [CompactSpace N(Z)]
    (hZ : ∀ x i, Z x i = (s i x : ℂ) + I * (r i x : ℂ))
    (hhol : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (hI : ∀ i (e : Chart n X) z, z ∈ e.val.target →
      hs.positive.chartGradient (r i) e z = I • hs.positive.chartGradient (s i) e z)
    (hpar : ∀ i (e : Chart n X) y, S y ∈ e.val.target → ∀ v,
      chartRealCovDeriv w e (hs.positive.chartRealGradient (s i) e) y v = 0)
    (hrot : ∀ i (e : Chart n X) y, S y ∈ e.val.target → ∀ v,
      chartRealCovDeriv w e (hs.positive.chartRealGradient (r i) e) y v = 0)
    (hss : ∀ i j x, hs.positive.gradientPair (s i) (s j) x = if i = j then 1 else 0)
    (hrr : ∀ i j x, hs.positive.gradientPair (r i) (r j) x = if i = j then 1 else 0)
    (hsr : ∀ i j x, hs.positive.gradientPair (s i) (r j) x = 0)
    (hdZ : ∀ i (e : Chart n X) z, z ∈ e.val.target →
      fderiv ℂ (Z ∘ e.val.symm) z (hs.positive.chartGradient (s i) e z) = Pi.single i 1) :
    letI := hs.complete.sigmaCompactSpace
    ConnectedSpace N(Z) ∧
    ∃ c : ChartedSpace V(n - d) N(Z), letI := c
    ∃ hm : IsManifold I(n - d) ω N(Z), letI := hm
    ∃ (b : ↥(closedForms (n - d) N(Z))) (hb : IsPositiveForm b)
      (P : V(n) ≃L[ℂ] (V(d) × V(n - d))) (T : V(d) × N(Z) ≃ₜ X),
      (∀ y x, Z (T (y,x)) = y) ∧ (∀ x, T (0,x) = x.val) ∧
      ∃ (hT : ContMDiff (I(d).prod I(n - d)) I(n) ω T)
        (hR : ContMDiff I(n) (I(d).prod I(n - d)) ω T.symm) (C : ℝ), 0 < C ∧
        letI : MeasurableSpace X := borel X
        letI : MeasurableSpace N(Z) := borel N(Z)
        let m := fun y ↦ C * (hb.measureOfVolume (directFiberVolume P T.toOpenPartialHomeomorph
          hT.contMDiffOn hR.contMDiffOn hs.positive.volume y (fun _ ↦ trivial))).real univ
        ContDiff ℝ ∞ m ∧ (∀ y, 0 < m y ∧ ∀ v, 0 ≤ -(localDDC (Real.log ∘ m) y ![v,I • v])) ∧
          (hs.positive.measureOfVolume hs.positive.volume).map (euclideanModelEquiv d ∘ Z) =
            (volume : Measure E(d)).withDensity
              (fun p ↦ ENNReal.ofReal (m ((euclideanModelEquiv d).symm p))) :=
  hs.exists_directImage_of_coordinates hRic s r Z hZ hhol hI hpar hrot hss hrr hsr hdZ

assert_no_sorry LeanGeometry.Kahler.exists_directImage_of_compact_trivialization
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.exists_directImage_of_coordinates
