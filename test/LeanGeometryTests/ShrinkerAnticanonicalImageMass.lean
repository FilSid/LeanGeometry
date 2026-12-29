module

import LeanGeometry.Bridges.Kahler.AnticanonicalImageMass
import Mathlib.Util.AssertNoSorry

/-! # Anticanonical Image Mass -/

open KAWA LeanGeometry.Kahler Complex IsManifold MeasureTheory Set
open scoped ContDiff Manifold TensorProduct

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "Fib(" f "," y ")" => {p // f p = y}
variable {n r d : ℕ} {X N Y : Type*} [TopologicalSpace X] [TopologicalSpace N]
    [ChartedSpace V(n) X] [ChartedSpace V(r) N]
    [IsManifold I(n) ω X] [IsManifold I(r) ω N]
    [T2Space N] [CompactSpace N] {b : ↥(closedForms r N)}

example (hb : IsPositiveForm b)
    (Θ : PositiveVolume n X) (Ω Γ : PositiveVolume r N)
    {ι : N → X} (A : Chart r N → OpenPartialHomeomorph X V(n))
    (hA : ∀ e, A e ∈ maximalAtlas I(n) ω X)
    (hmem : ∀ (e : Chart r N) q, q ∈ e.val.source → ι q ∈ (A e).source)
    (hΩ : ∀ (e : Chart r N) z, z ∈ e.val.target →
      Ω.density e z = Θ.atlasDensity (A e) (ι (e.val.symm z)))
    (s : ↥(anticanonicalImage ι)) (c : ℂ)
    (hs : ∀ (e : Chart r N) q, q ∈ e.val.source →
      s.val q = c • (canonicalFrame e.val q ⊗ₜ[ℂ] anticanonicalFrame (A e) (ι q))) :
    letI : MeasurableSpace N := borel N
    let h := fun p ↦ anticanonicalNormSq Θ Γ p (ι p) (s.val p)
    (∀ p, h p = normSq c * Real.exp (volumeLogRatio Ω Γ p)) ∧
      Integrable h (hb.measureOfVolume Γ) ∧
      (∫ p, h p ∂hb.measureOfVolume Γ) = normSq c * (hb.measureOfVolume Ω).real univ :=
  integral_anticanonicalNormSq hb Θ Ω Γ A hA hmem hΩ s c hs

section Fiber

variable [TopologicalSpace Y] [ChartedSpace V(d) Y] {f : X → Y} {y : Y}
    {P : V(n) ≃L[ℂ] (V(d) × V(r))}
    [ChartedSpace V(r) Fib(f,y)] [IsManifold I(r) ω Fib(f,y)]
    [T2Space Fib(f,y)] [CompactSpace Fib(f,y)] [ConnectedSpace Fib(f,y)]
    {g : ↥(closedForms r Fib(f,y))}

example (hg : IsPositiveForm g)
    (A : Chart r Fib(f,y) → OpenPartialHomeomorph X V(n))
    (hA : ∀ e, IsFiberSlice f y P (A e) e.val) :
    ∃ E : ℂ ≃ₗ[ℂ] ↥(anticanonicalImage (Subtype.val : Fib(f,y) → X)),
      (∀ c (e : Chart r Fib(f,y)) p, p ∈ e.val.source →
        (E c).val p = c • (canonicalFrame e.val p ⊗ₜ[ℂ] anticanonicalFrame (A e) p.val)) ∧
      ∀ (c : ℂ) (Θ : PositiveVolume n X) (Γ : PositiveVolume r Fib(f,y)),
        letI : MeasurableSpace Fib(f,y) := borel _
        let Ω := inducedFiberVolume Θ A hA
        let h := fun p : Fib(f,y) ↦ anticanonicalNormSq Θ Γ p p.val ((E c).val p)
        (∀ p, h p = normSq c * Real.exp (volumeLogRatio Ω Γ p)) ∧
          Integrable h (hg.measureOfVolume Γ) ∧
          (∫ p, h p ∂hg.measureOfVolume Γ) = normSq c * (hg.measureOfVolume Ω).real univ :=
  exists_anticanonicalImage_integral hg A hA

end Fiber

example [ConnectedSpace N]
    (hb : IsPositiveForm b) (P : V(n) ≃L[ℂ] (V(d) × V(r)))
    (T : OpenPartialHomeomorph (V(d) × N) X)
    (hT : ContMDiffOn (I(d).prod I(r)) I(n) ω T T.source)
    (hR : ContMDiffOn I(n) (I(d).prod I(r)) ω T.symm T.target)
    (y : V(d)) (hy : ∀ p, (y,p) ∈ T.source) :
    ∃ E : ℂ ≃ₗ[ℂ] ↥(anticanonicalImage (fun p ↦ T (y,p))),
      (∀ c (e : Chart r N) p, p ∈ e.val.source →
        (E c).val p = c • (canonicalFrame e.val p ⊗ₜ[ℂ]
          anticanonicalFrame (directFamilyChart P T e) (T (y,p)))) ∧
      ∀ (c : ℂ) (Θ : PositiveVolume n X) (Γ : PositiveVolume r N),
        letI : MeasurableSpace N := borel N
        let Ω := directFiberVolume P T hT hR Θ y hy
        let h := fun p ↦ anticanonicalNormSq Θ Γ p (T (y,p)) ((E c).val p)
        (∀ p, h p = normSq c * Real.exp (volumeLogRatio Ω Γ p)) ∧
          Integrable h (hb.measureOfVolume Γ) ∧
          (∫ p, h p ∂hb.measureOfVolume Γ) = normSq c * (hb.measureOfVolume Ω).real univ :=
  exists_anticanonicalImage_integral_of_trivialization hb P T hT hR y hy

assert_no_sorry LeanGeometry.Kahler.integral_anticanonicalNormSq
assert_no_sorry LeanGeometry.Kahler.exists_anticanonicalImage_integral
assert_no_sorry LeanGeometry.Kahler.exists_anticanonicalImage_integral_of_trivialization
