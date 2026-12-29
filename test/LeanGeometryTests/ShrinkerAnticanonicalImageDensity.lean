module

import LeanGeometry.Bridges.Kahler.AnticanonicalImageDensity
import LeanGeometry.Geometry.Kahler.PrimitiveFiberMetric
import LeanGeometry.Geometry.Kahler.DiracLogChange
import Mathlib.Util.AssertNoSorry

/-! # Anticanonical Image Density -/

open KAWA LeanGeometry.Kahler Complex MeasureTheory Set Matrix
open scoped ContDiff Manifold TensorProduct

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "Fib(" f "," y ")" => {p // f p = y}
variable {n r d : ℕ} {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]
    [ChartedSpace V(n) X] [ChartedSpace V(r) N] [IsManifold I(n) ω X]
    [IsManifold I(r) ω N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
    {w : ↥(closedForms n X)} {b : ↥(closedForms r N)}

example (hw : IsPositiveForm w)
    (hb : IsPositiveForm b) (P : V(n) ≃L[ℂ] (V(d) × V(r)))
    (T : OpenPartialHomeomorph (V(d) × N) X)
    (hT : ContMDiffOn (I(d).prod I(r)) I(n) ω T T.source)
    (hR : ContMDiffOn I(n) (I(d).prod I(r)) ω T.symm T.target)
    (y : V(d)) (hy : ∀ p, (y,p) ∈ T.source) :
    ∃ (E : ℂ ≃ₗ[ℂ] ↥(anticanonicalImage (fun p ↦ T (y,p)))) (Γ : PositiveVolume r N),
      (∀ (e : Chart r N) p, p ∈ e.val.source →
        (E 1).val p = canonicalFrame e.val p ⊗ₜ[ℂ]
          anticanonicalFrame (directFamilyChart P T e) (T (y,p))) ∧
      letI : MeasurableSpace N := borel N
      let H := fun p ↦ anticanonicalNormSq hw.volume Γ p (T (y,p)) ((E 1).val p)
      (∀ (e : Chart r N) (q : Chart n X) z, z ∈ e.val.target →
        T (y,e.val.symm z) ∈ q.val.source →
          let F := fun t : V(d) × V(r) ↦ q.val (T (t.1,e.val.symm t.2))
          let J := LinearMap.toMatrix' (fderiv ℂ (fun v ↦ F (y,v)) z).toLinearMap
          let G := metricMatrix w q (F (y,z))
          let D := (fderiv ℂ (F ∘ P) (P.symm (y,z))).toLinearMap.det
          Γ.density e z = (Jᴴ * G * J).det.re ∧
          H (e.val.symm z) = normSq D * G.det.re / (Jᴴ * G * J).det.re) ∧
      Integrable H (hb.measureOfVolume Γ) ∧
      (∫ p, H p ∂hb.measureOfVolume Γ) =
        (hb.measureOfVolume (directFiberVolume P T hT hR hw.volume y hy)).real univ :=
  IsPositiveForm.exists_anticanonicalImage_directFamily hw hb P T hT hR y hy

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace V(d) Y] {f : X → Y} {y : Y}
    {P : V(n) ≃L[ℂ] (V(d) × V(r))}
    [ChartedSpace V(r) Fib(f,y)] [IsManifold I(r) ω Fib(f,y)]
    [T2Space Fib(f,y)] [CompactSpace Fib(f,y)] [ConnectedSpace Fib(f,y)]
    {g : ↥(closedForms r Fib(f,y))}

example (hw : IsPositiveForm w)
    (hg : IsPositiveForm g) (A : Chart r Fib(f,y) → OpenPartialHomeomorph X V(n))
    (hA : ∀ e, IsFiberSlice f y P (A e) e.val) :
    ∃ (E : ℂ ≃ₗ[ℂ] ↥(anticanonicalImage (Subtype.val : Fib(f,y) → X)))
      (Γ : PositiveVolume r Fib(f,y)),
      (∀ (e : Chart r Fib(f,y)) p, p ∈ e.val.source →
        (E 1).val p = canonicalFrame e.val p ⊗ₜ[ℂ] anticanonicalFrame (A e) p.val) ∧
      letI : MeasurableSpace Fib(f,y) := borel _
      let H := fun p : Fib(f,y) ↦ anticanonicalNormSq hw.volume Γ p p.val ((E 1).val p)
      (∀ (e : Chart r Fib(f,y)) (q : Chart n X) z, z ∈ e.val.target →
        (e.val.symm z).val ∈ q.val.source →
          let F := fun t ↦ q.val (e.val.symm t).val
          let J := LinearMap.toMatrix' (fderiv ℂ F z).toLinearMap
          let G := metricMatrix w q (F z)
          Γ.density e z = (Jᴴ * G * J).det.re ∧
          H (e.val.symm z) =
            hw.volume.atlasDensity (A e) (e.val.symm z).val / (Jᴴ * G * J).det.re) ∧
      Integrable H (hg.measureOfVolume Γ) ∧
      (∫ p, H p ∂hg.measureOfVolume Γ) =
        (hg.measureOfVolume (inducedFiberVolume hw.volume A hA)).real univ :=
  IsPositiveForm.exists_anticanonicalImage_fiber hw hg A hA

/- The vertical Gram density on a shrinker coincides with the volume
of the Kähler metric already constructed from the shrinker equation. -/
example [T3Space X] {φ : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}
    (hs : IsKahlerRicciShrinker w φ a)
    (A : Chart r Fib(f,y) → OpenPartialHomeomorph X V(n))
    (hA : ∀ e, IsFiberSlice f y P (A e) e.val) :
    letI : MeasurableSpace Fib(f,y) := borel _
    let hb := shrinker_fiberMetric_positive hs A hA
    ∃ E : ℂ ≃ₗ[ℂ] ↥(anticanonicalImage (Subtype.val : Fib(f,y) → X)),
      (∀ (e : Chart r Fib(f,y)) p, p ∈ e.val.source →
        (E 1).val p = canonicalFrame e.val p ⊗ₜ[ℂ] anticanonicalFrame (A e) p.val) ∧
      let H := fun p : Fib(f,y) ↦ anticanonicalNormSq hs.positive.volume hb.volume p p.val
        ((E 1).val p)
      Integrable H (hb.measureOfVolume hb.volume) ∧
      (∫ p, H p ∂hb.measureOfVolume hb.volume) =
        (hb.measureOfVolume (inducedFiberVolume hs.positive.volume A hA)).real univ := by
  let : MeasurableSpace Fib(f,y) := borel _
  let hb := shrinker_fiberMetric_positive hs A hA
  obtain ⟨E,Γ,hE,hD,hInt,hm⟩ := hs.positive.exists_anticanonicalImage_fiber hb A hA
  have hΓ : Γ = hb.volume := by
    apply (hs.positive.existsUnique_fiberVerticalVolume A hA).unique
      (fun e q z hz hq ↦ (hD e q z hz hq).1)
    intro e q z hz hq
    have h := metricMatrix_eq_of_form_pullback e q (q.val.map_source hq)
      _ (shrinker_fiberMetric_apply hs A hA e q hz hq)
    exact (hb.volume_apply e hz).trans
      (congrArg (fun M : Matrix (Fin r) (Fin r) ℂ ↦ M.det.re) h)
  subst Γ
  exact ⟨E,hE,hInt,hm⟩

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_anticanonicalImage_directFamily
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_anticanonicalImage_fiber
