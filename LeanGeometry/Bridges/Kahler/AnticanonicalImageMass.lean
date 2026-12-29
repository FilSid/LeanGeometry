module

public import LeanGeometry.Geometry.Kahler.AnticanonicalImageMetric
public import LeanGeometry.Geometry.Kahler.DirectFamilyChart
public import LeanGeometry.Geometry.Kahler.PrimitiveFiberDensity
public import LeanGeometry.Bridges.Kahler.DirectImageMass
import LeanGeometry.Geometry.Kahler.AnticanonicalImageFiber
import LeanGeometry.Bridges.Kahler.FiberVarianceStokes

/-! # The L² metric on the anticanonical direct image

The squared norm of a generator integrates to the mass of the ambient
coefficient on the fiber. Any positive volume used to measure the
vertical canonical line cancels against the volume of integration.
We give the formula both on an actual submersion fiber and on the
model fiber of a holomorphic trivialization.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Complex IsManifold MeasureTheory Set
open scoped ContDiff Manifold TensorProduct

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "Fib(" f "," y ")" => {p // f p = y}
variable {n r d : ℕ} {X N Y : Type*} [TopologicalSpace X] [TopologicalSpace N]
    [ChartedSpace V(n) X] [ChartedSpace V(r) N]
    [IsManifold I(n) ω X] [IsManifold I(r) ω N]
    [T2Space N] [CompactSpace N] {b : ↥(closedForms r N)}

/-- The actual Hermitian integral of a tensor section in matched frames.
No connectedness is needed once its constant coefficient is given. -/
theorem integral_anticanonicalNormSq (hb : IsPositiveForm b)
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
      (∫ p, h p ∂hb.measureOfVolume Γ) = normSq c * (hb.measureOfVolume Ω).real univ := by
  let : MeasurableSpace N := borel N
  let : BorelSpace N := ⟨rfl⟩
  let : IsFiniteMeasure (hb.measureOfVolume Γ) := hb.measureOfVolume_finite _
  intro h
  have he (p : N) : h p = normSq c * Real.exp (volumeLogRatio Ω Γ p) := by
    let e := achart V(r) p
    have hp : p ∈ e.val.source := mem_chart_source _ _
    have hd := hΩ e _ (e.val.map_source hp)
    rw [e.val.left_inv hp] at hd
    dsimp only [h]
    rw [hs e p hp]
    exact anticanonicalNormSq_smul_frame Θ Γ Ω e hp (hA e) (hmem e p hp) hd c
  refine ⟨he, ?_⟩
  rw [funext he]
  refine ⟨?_, ?_⟩
  · exact ((volumeLogRatio Ω Γ).contMDiff.continuous.rexp.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _
  · rw [integral_const_mul, hb.measureOfVolume_real_univ_eq_integral Ω Γ]

section Fiber

variable [TopologicalSpace Y] [ChartedSpace V(d) Y] {f : X → Y} {y : Y}
    {P : V(n) ≃L[ℂ] (V(d) × V(r))}
    [ChartedSpace V(r) Fib(f,y)] [IsManifold I(r) ω Fib(f,y)]
    [T2Space Fib(f,y)] [CompactSpace Fib(f,y)] [ConnectedSpace Fib(f,y)]
    {g : ↥(closedForms r Fib(f,y))}

/-- The L² norm of the generator on an actual submersion fiber. One
isomorphism works for all Hermitian metrics on both canonical lines. -/
theorem exists_anticanonicalImage_integral (hg : IsPositiveForm g)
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
          (∫ p, h p ∂hg.measureOfVolume Γ) = normSq c * (hg.measureOfVolume Ω).real univ := by
  obtain ⟨E, hE⟩ := exists_anticanonicalImage_of_fiber A hA
  refine ⟨E, hE, fun c Θ Γ ↦ ?_⟩
  exact integral_anticanonicalNormSq hg Θ (inducedFiberVolume Θ A hA) Γ A
    (fun e ↦ (hA e).1) (fun e p hp ↦ ((hA e).2.2.1 p).mp hp)
    (fun e _ hz ↦ inducedFiberVolume_density Θ A hA e hz) (E c) c (hE c)

end Fiber

/-- In the model of a holomorphic trivialization, the squared L²
norm of the tensor frame is exactly the mass of `directFiberVolume`
used in the pushforward and curvature formulas. -/
theorem exists_anticanonicalImage_integral_of_trivialization [ConnectedSpace N]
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
          (∫ p, h p ∂hb.measureOfVolume Γ) = normSq c * (hb.measureOfVolume Ω).real univ := by
  let ι := fun p ↦ T (y,p)
  let A := directFamilyChart P T
  have hA (e : Chart r N) := directFamilyChart_mem_maximalAtlas P T e hT hR
  have hmem (e : Chart r N) (p : N) (hp : p ∈ e.val.source) : ι p ∈ (A e).source := by
    rw [mem_directFamilyChart_source, show T.symm (ι p) = (y,p) from T.left_inv (hy p)]
    exact ⟨T.map_source (hy p), hp⟩
  have hdet (e g : Chart r N) (p : N) (he : p ∈ e.val.source) (hg : p ∈ g.val.source) :
      canonicalTransition (A e) (A g) (ι p) = canonicalTransition e.val g.val p := by
    have h := canonicalTransition_directFamilyChart P T e g (e.val.map_source he)
      (by rwa [e.val.left_inv he]) (hy _)
    rw [e.val.left_inv he, chartJac, LinearMap.det_toMatrix'] at h
    exact h
  have hι : ContMDiff I(r) I(n) ω ι := fun p ↦
    (hT.contMDiffAt (T.open_source.mem_nhds (hy p))).comp p
      (contMDiffAt_const.prodMk contMDiffAt_id)
  obtain ⟨E, hE⟩ :=
    exists_anticanonicalImage_equiv A hA hmem hdet (hι.mdifferentiable (by simp))
  refine ⟨E, hE, fun c Θ Γ ↦ ?_⟩
  exact integral_anticanonicalNormSq hb Θ (directFiberVolume P T hT hR Θ y hy) Γ A hA hmem
    (fun e _ hz ↦ directFiberVolume_density P T e hT hR hy Θ hz) (E c) c (hE c)

end LeanGeometry.Kahler
