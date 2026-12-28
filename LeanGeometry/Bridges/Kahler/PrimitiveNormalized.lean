module

public import LeanGeometry.Bridges.Kahler.PrimitiveInterpolation
public import LeanGeometry.Geometry.Kahler.PrimitiveFrames
public import LeanGeometry.Bridges.Kahler.PrimitiveTraceTest

/-! # Normalized trace identity over an open set in the base

The submersion supplies all the frames needed in the smooth
transgression. Properness over the support of the test supplies
compact support upstairs. Dividing by the vertical scale leaves a
background error of order ε.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Matrix MeasureTheory Filter Set TopologicalSpace
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ComplexOrder Distributions

attribute [local instance] realEuclideanModel_manifold
variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)}
local notation "V(" k ")" => (Fin k → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯
local notation "E" => EuclideanSpace ℂ (Fin d)
local notation "q" => euclideanModelEquiv d
local notation "μ(" a "," h ")" =>
  riemannianVolumeMeasure (I := realEuclideanModel n) (M := X) (realMetricOfPositive a h)

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- Normalized smooth trace test for a holomorphic submersion. The
intermediate metric depends on the test and its parameter is in (0,1). -/
theorem exists_normalized_transgression (hw : IsPositiveForm w)
    (σ : Fin n ≃ Fin d ⊕ Fin r) (hd : 0 < d)
    (S T : Finset (Fin n)) (hS : S.card = d - 1) (hT : T.card = d)
    (u : X → V(d))
    (hu : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (u ∘ e.val.symm) z)
    (hs : ∀ (e : Chart n X) z, z ∈ e.val.target →
      Function.Surjective (fderiv ℂ (u ∘ e.val.symm) z))
    {B : Opens E} (η : 𝓓(B, ℝ)) (hc : IsCompact ((q ∘ u) ⁻¹' tsupport η))
    {ε : ℝ} (hε : 0 < ε) (p : FunR) (hp : IsPositiveForm (ε • w + ddC n X p)) :
    let π := q ∘ u
    let χ := (η : E → ℝ) ∘ q
    let ψ := fun y ↦ (leviMatrix (fderiv ℝ (fderiv ℝ χ) ((euclideanModelEquiv d).symm y))).trace.re
    let Q := ∑ i, ddC n X (smoothProjectionSq u hu i)
    let A := fun s : ℝ ↦ ε • w + s • ddC n X p
    let G := fun x ↦ (ε ^ r)⁻¹ * horizontalMixedDensity w Q (A 1) S x
    Integrable (fun x ↦ η (π x) * G x) μ(w,hw) ∧
      ∃ s ∈ Ioo (0 : ℝ) 1,
        let W := fun x ↦ (ε ^ r)⁻¹ * horizontalMixedDensity w Q (A s) T x
        Integrable (fun x ↦ W x * (p x * ψ (π x))) μ(w,hw) ∧
          (∫ x, η (π x) * G x ∂μ(w,hw)) =
          ε * (∫ x, η (π x) * horizontalMixedDensity w Q w S x ∂μ(w,hw)) +
          ∫ x, W x * (p x * ψ (π x)) ∂μ(w,hw) := by
  intro π χ ψ Q A G
  have hχ : ContDiff ℝ ∞ χ := η.contDiff.comp (euclideanModelEquiv d).contDiff
  let t : FunR := ⟨χ ∘ u,contMDiff_comp_projection u χ hχ hu⟩
  have ht : HasCompactSupport t :=
    HasCompactSupport.intro' hc hc.isClosed fun x hx ↦
      show η (π x) = 0 from image_eq_zero_of_notMem_tsupport hx
  have hQ (e : Chart n X) (z : V(n)) (hz : z ∈ e.val.target) :
      (metricMatrix Q e z).PosSemidef :=
    (exists_frame_of_submersion σ u hu hs χ hχ t (fun _ ↦ rfl) e hz).1
  have hframe (x : X) : ∃ (e : Chart n X) (z : V(n)) (J : Matrix (Fin n) (Fin n) ℂ)
      (Z : Matrix (Fin d) (Fin d) ℂ), z ∈ e.val.target ∧ e.val.symm z = x ∧
        Function.Injective J.mulVec ∧
        (Jᴴ * metricMatrix Q e z * J).submatrix σ.symm σ.symm = fromBlocks 1 0 0 0 ∧
        (Jᴴ * metricMatrix (ddC n X t) e z * J).submatrix σ.symm σ.symm =
          fromBlocks Z 0 0 0 ∧ Z.trace.re = ψ (π x) := by
    let e := achart V(n) x
    have hx : x ∈ e.val.source := mem_chart_source _ _
    have hz := e.val.map_source hx
    obtain ⟨J,hJ,h₁,h₂⟩ :=
      (exists_frame_of_submersion σ u hu hs χ hχ t (fun _ ↦ rfl) e hz).2
    refine ⟨e,_,J,_,hz,e.val.left_inv hx,hJ,h₁,h₂,?_⟩
    simp only [π,ψ,Function.comp_apply,(euclideanModelEquiv d).symm_apply_apply,e.val.left_inv hx]
  obtain ⟨hi,s,h',hj,he⟩ :=
    hw.exists_horizontal_transgression σ hd S T hS hT Q hQ t ht (ψ ∘ π) hframe hε p hp
  simp only [G,mul_left_comm (η _) ((ε ^ r)⁻¹)]
  refine ⟨hi.const_mul _,s,h',?_⟩
  simp only [mul_assoc ((ε ^ r)⁻¹)]
  refine ⟨hj.const_mul _,?_⟩
  rw [integral_const_mul,integral_const_mul]
  change (ε ^ r)⁻¹ * (∫ x, t x * horizontalMixedDensity w Q (A 1) S x ∂μ(w,hw)) = _
  rw [he,mul_add,← mul_assoc,pow_succ,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hε.ne'),one_mul]
  rfl

end LeanGeometry.Kahler.IsPositiveForm
