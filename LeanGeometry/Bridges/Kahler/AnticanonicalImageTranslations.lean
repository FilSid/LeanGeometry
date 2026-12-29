module

public import LeanGeometry.Bridges.Kahler.AnticanonicalImageMass
public import LeanGeometry.Bridges.Kahler.DirectImageTranslations

/-! # The L² metric and the actual projected volume in translation coordinates

For the holomorphic translation family, identify the scalar density
of the pushforward with the squared L² norm of the tensor generator,
including the fixed conversion from the splitting to Euclidean measure.
The same trivialization is used for the norm and for curvature.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Complex Function Set MeasureTheory
open scoped Manifold ContDiff TensorProduct

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)
local notation "N(" Z ")" => {x // Z x = 0}

variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X] {w : ↥(closedForms n X)}

variable [T3Space X] {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)

/-- The generator on every translated fiber represents the base
anticanonical frame. Its squared norm times the fixed normalization
constant is the smooth positive pushforward density, with semipositive
Chern curvature in every direction. -/
theorem IsKahlerRicciShrinker.exists_anticanonicalImage_of_coordinates [ConnectedSpace X]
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
        (∀ y, ∃ E : ℂ ≃ₗ[ℂ] ↥(anticanonicalImage (fun p ↦ T (y,p))),
          (∀ (e : Chart (n - d) N(Z)) p, p ∈ e.val.source →
            (E 1).val p = canonicalFrame e.val p ⊗ₜ[ℂ]
              anticanonicalFrame (directFamilyChart P T.toOpenPartialHomeomorph e) (T (y,p))) ∧
          ∀ Γ : PositiveVolume (n - d) N(Z),
            let H := fun p ↦ anticanonicalNormSq hs.positive.volume Γ p (T (y,p)) ((E 1).val p)
            Integrable H (hb.measureOfVolume Γ) ∧
              m y = C * ∫ p, H p ∂hb.measureOfVolume Γ) ∧
        ContDiff ℝ ∞ m ∧ (∀ y, 0 < m y ∧ ∀ v, 0 ≤ -(localDDC (Real.log ∘ m) y ![v,I • v])) ∧
          (hs.positive.measureOfVolume hs.positive.volume).map (euclideanModelEquiv d ∘ Z) =
            (volume : Measure E(d)).withDensity
              (fun p ↦ ENNReal.ofReal (m ((euclideanModelEquiv d).symm p))) := by
  let := hs.complete.sigmaCompactSpace
  obtain ⟨hn,c,hm,b,hb,P,T,hbase,h0,hT,hR,C,hC,h⟩ :=
    hs.exists_directImage_of_coordinates hRic s r Z hZ hhol hI hpar hrot hss hrr hsr hdZ
  let _ : ConnectedSpace N(Z) := hn
  let _ : ChartedSpace V(n - d) N(Z) := c
  let _ : IsManifold I(n - d) ω N(Z) := hm
  refine ⟨hn,c,hm,b,hb,P,T,hbase,h0,hT,hR,C,hC,?_,h⟩
  intro y
  obtain ⟨E,he,hi⟩ := exists_anticanonicalImage_integral_of_trivialization hb P
    T.toOpenPartialHomeomorph hT.contMDiffOn hR.contMDiffOn y (fun _ ↦ trivial)
  refine ⟨E,?_,fun Γ ↦ ?_⟩
  · intro e p hp
    exact (he 1 e p hp).trans (one_smul ℂ _)
  · obtain ⟨_,hInt,hEq⟩ := hi 1 hs.positive.volume Γ
    rw [map_one normSq, one_mul] at hEq
    exact ⟨hInt,congrArg (C * ·) hEq.symm⟩

end LeanGeometry.Kahler
