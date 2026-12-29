module

public import LeanGeometry.Bridges.Kahler.AnticanonicalImageMass
public import LeanGeometry.Geometry.Kahler.AnticanonicalImageVertical

/-! # Vertical determinant in the L² norm of an anticanonical direct image

The numerator comes from the full ambient Jacobian. The denominator
comes from the Gram matrix of the fiber differential alone. This latter
determinant is exactly the coefficient of the volume of integration.
The auxiliary form used to construct the measure may be arbitrary.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Complex MeasureTheory Set Matrix
open scoped ContDiff Manifold TensorProduct

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "Fib(" f "," y ")" => {p // f p = y}
variable {n r d : ℕ} {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]
    [ChartedSpace V(n) X] [ChartedSpace V(r) N] [IsManifold I(n) ω X]
    [IsManifold I(r) ω N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
    {w : ↥(closedForms n X)} {b : ↥(closedForms r N)}

/-- The tensor generator on each moving fiber, with its induced metric,
its squared norm in arbitrary coordinates and its integrated squared
norm in the exact normalization of the pushforward formula. -/
theorem IsPositiveForm.exists_anticanonicalImage_directFamily (hw : IsPositiveForm w)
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
        (hb.measureOfVolume (directFiberVolume P T hT hR hw.volume y hy)).real univ := by
  obtain ⟨E,hE,h⟩ := exists_anticanonicalImage_integral_of_trivialization hb P T hT hR y hy
  obtain ⟨Γ,hΓ,_⟩ := hw.existsUnique_directFamilyVerticalVolume T hT hR y hy
  obtain ⟨hpoint,hint,hmass⟩ := h 1 hw.volume Γ
  rw [map_one normSq, one_mul] at hmass
  refine ⟨E,Γ,fun e p hp ↦ (hE 1 e p hp).trans (one_smul ℂ _),?_,hint,hmass⟩
  intro e q z hz hq
  have hd := (directFiberVolume_density_chart P T e hT hR hy hw.volume hz q hq).2
  let Ω := directFiberVolume P T hT hR hw.volume y hy
  have he := hpoint (e.val.symm z)
  rw [map_one normSq, one_mul, volumeLogRatio_chart Ω Γ e hz,
    Real.exp_log (div_pos (Ω.positive e z hz) (Γ.positive e z hz))] at he
  have hvol := hw.volume_apply q (q.val.map_source hq)
  have hF := hΓ e q z hz hq
  refine ⟨hF,he.trans ?_⟩
  exact congrArg₂ (· / ·) (hd.trans (congrArg (_ * ·) hvol)) hF

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace V(d) Y] {f : X → Y} {y : Y}
    {P : V(n) ≃L[ℂ] (V(d) × V(r))}
    [ChartedSpace V(r) Fib(f,y)] [IsManifold I(r) ω Fib(f,y)]
    [T2Space Fib(f,y)] [CompactSpace Fib(f,y)] [ConnectedSpace Fib(f,y)]
    {g : ↥(closedForms r Fib(f,y))}

/-- The same metric identity on an actual fiber without a product
trivialization. The ambient determinant is evaluated directly in each
adapted chart. The induced volume is constructed from the inclusion. -/
theorem IsPositiveForm.exists_anticanonicalImage_fiber (hw : IsPositiveForm w)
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
        (hg.measureOfVolume (inducedFiberVolume hw.volume A hA)).real univ := by
  obtain ⟨E,hE,h⟩ := exists_anticanonicalImage_integral hg A hA
  obtain ⟨Γ,hΓ,_⟩ := hw.existsUnique_fiberVerticalVolume A hA
  obtain ⟨hpoint,hint,hmass⟩ := h 1 hw.volume Γ
  rw [map_one normSq, one_mul] at hmass
  refine ⟨E,Γ,fun e p hp ↦ (hE 1 e p hp).trans (one_smul ℂ _),?_,hint,hmass⟩
  intro e q z hz hq
  let Ω := inducedFiberVolume hw.volume A hA
  have he := hpoint (e.val.symm z)
  rw [map_one normSq, one_mul, volumeLogRatio_chart Ω Γ e hz,
    Real.exp_log (div_pos (Ω.positive e z hz) (Γ.positive e z hz))] at he
  have hF := hΓ e q z hz hq
  exact ⟨hF,he.trans (congrArg₂ (· / ·) (inducedFiberVolume_density hw.volume A hA e hz) hF)⟩

end LeanGeometry.Kahler
