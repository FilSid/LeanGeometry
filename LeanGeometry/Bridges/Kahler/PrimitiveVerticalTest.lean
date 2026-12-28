module

public import LeanGeometry.Bridges.Kahler.PrimitiveNormalized
import LeanGeometry.Geometry.Kahler.PrimitiveFixedVertical

/-! # Invariance of the normalized vertical pushforward on smooth tests

All d horizontal slots are fixed, so the horizontal variation produced
by mixed Stokes vanishes identically. The vertical test integral equals
the corresponding background integral after normalization.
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

/-- Smooth compact tests of the normalized vertical density are unchanged
by adding the exact form, provided both endpoints are positive. -/
theorem integral_normalized_vertical_eq (hw : IsPositiveForm w)
    (σ : Fin n ≃ Fin d ⊕ Fin r) (T : Finset (Fin n)) (hT : T.card = d)
    (u : X → V(d))
    (hu : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (u ∘ e.val.symm) z)
    (hs : ∀ (e : Chart n X) z, z ∈ e.val.target →
      Function.Surjective (fderiv ℂ (u ∘ e.val.symm) z))
    {B : Opens E} (η : 𝓓(B, ℝ)) (hc : IsCompact ((q ∘ u) ⁻¹' tsupport η))
    {ε : ℝ} (hε : 0 < ε) (p : FunR) (hp : IsPositiveForm (ε • w + ddC n X p)) :
    let π := q ∘ u
    let Q := ∑ i, ddC n X (smoothProjectionSq u hu i)
    let A := ε • w + ddC n X p
    (∫ x, ((ε ^ r)⁻¹ * horizontalMixedDensity w Q A T x) * η (π x) ∂μ(w,hw)) =
      ∫ x, horizontalMixedDensity w Q w T x * η (π x) ∂μ(w,hw) := by
  intro π Q A
  let χ := (η : E → ℝ) ∘ q
  have hχ : ContDiff ℝ ∞ χ := η.contDiff.comp (euclideanModelEquiv d).contDiff
  let t : FunR := ⟨χ ∘ u,contMDiff_comp_projection u χ hχ hu⟩
  have ht : HasCompactSupport t :=
    HasCompactSupport.intro' hc hc.isClosed fun x hx ↦
      show η (π x) = 0 from image_eq_zero_of_notMem_tsupport hx
  have hQ (e : Chart n X) (z : V(n)) (hz : z ∈ e.val.target) :
      (metricMatrix Q e z).PosSemidef :=
    (exists_frame_of_submersion σ u hu hs χ hχ t (fun _ ↦ rfl) e hz).1
  let F := fun i ↦ if i ∈ T then Q else ε • w
  let L := fun i ↦ if i ∈ T then 0 else ddC n X p
  let C := fun i ↦ if i ∈ T then 0 else ddC n X t
  let c := (n.choose T.card : ℝ)
  let M := fun s : ℝ ↦ ε • w + s • ddC n X p
  have hM (s : ℝ) (hs' : s ∈ Ioo (0 : ℝ) 1) : IsPositiveForm (M s) :=
    (hw.smul hε).positive_segment hp hs'
  have he (s : ℝ) : F + s • L = fun i ↦ if i ∈ T then Q else M s := by
    funext i
    by_cases hi : i ∈ T <;> simp [F,L,hi,M]
  have hpos (s : ℝ) (hs' : s ∈ Ioo (0 : ℝ) 1) (i : Fin n) (e : Chart n X)
      (z : V(n)) (hz : z ∈ e.val.target) :
      (metricMatrix (F i + s • L i) e z).PosSemidef := by
    change (metricMatrix ((F + s • L) i) e z).PosSemidef
    rw [he]
    dsimp only
    split
    · exact hQ e z hz
    exact ((hM s hs').posDef e hz).posSemidef
  obtain ⟨s,hs',_,h⟩ := hw.exists_mixed_transgression F T t p ht hpos
  have h₀ (x : X) : deriv (fun k : ℝ ↦ mixedDensity w (F + s • L + k • C) x) 0 = 0 := by
    let e := achart V(n) x
    have hx : x ∈ e.val.source := mem_chart_source _ _
    have hz := e.val.map_source hx
    obtain ⟨J,hJ,h₁,h₂⟩ :=
      (exists_frame_of_submersion σ u hu hs χ hχ t (fun _ ↦ rfl) e hz).2
    have h' := hw.deriv_vertical_eq_zero σ T hT e hz J hJ Q (M s) _ (hM s hs') h₁ h₂
    rw [he]
    rwa [e.val.left_inv hx] at h'
  change (∫ x, t x * mixedDensity w (F + L) x ∂μ(w,hw)) =
    (∫ x, t x * mixedDensity w F x ∂μ(w,hw)) +
    ∫ x, p x * deriv (fun k : ℝ ↦ mixedDensity w (F + s • L + k • C) x) 0 ∂μ(w,hw) at h
  simp only [h₀,mul_zero,integral_zero,add_zero] at h
  have hcard : n - T.card = r := by
    have h' := Fintype.card_congr σ
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at h'
    omega
  have hF (x : X) : ((ε ^ r)⁻¹ * c) * (t x * mixedDensity w F x) =
      horizontalMixedDensity w Q w T x * η (π x) := by
    change ((ε ^ r)⁻¹ * c) * (t x * mixedDensity w F x) =
      horizontalMixedDensity w Q w T x * t x
    rw [mul_comm (t x),← mul_assoc,mul_assoc ((ε ^ r)⁻¹) c]
    change (ε ^ r)⁻¹ * horizontalMixedDensity w Q (ε • w) T x * t x = _
    rw [horizontalMixedDensity_smul,hcard,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hε.ne'),one_mul]
  have hG (x : X) : (ε ^ r)⁻¹ * horizontalMixedDensity w Q A T x * η (π x) =
      ((ε ^ r)⁻¹ * c) * (t x * mixedDensity w (F + L) x) := by
    have h' := he 1
    simp only [M,one_smul] at h'
    rw [h',mul_comm (t x),← mul_assoc,mul_assoc ((ε ^ r)⁻¹) c]
    rfl
  simp only [hG,← hF]
  rw [integral_const_mul,h,integral_const_mul]

end LeanGeometry.Kahler.IsPositiveForm
