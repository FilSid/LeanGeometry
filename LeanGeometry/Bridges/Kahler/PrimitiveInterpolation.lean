module

public import LeanGeometry.Bridges.Kahler.PrimitiveTransgression
public import LeanGeometry.Geometry.Kahler.PrimitiveVertical
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-! # Smooth interpolation for a horizontal cutoff

For a cutoff pulled back from the base, the first mixed coefficient
has a transgression involving one intermediate vertical weight. All
forms used in Stokes are smooth. The weak limiting tensor does not
appear in the interpolation.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Matrix MeasureTheory Filter Set
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ComplexOrder

attribute [local instance] realEuclideanModel_manifold
variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
local notation "μ(" a "," h ")" =>
  riemannianVolumeMeasure (I := realEuclideanModel n) (M := X) (realMetricOfPositive a h)

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

omit [T2Space X] [SigmaCompactSpace X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] in
/-- Positivity throughout the open segment between two positive forms. -/
theorem positive_segment (hw : IsPositiveForm w) {P : ↥(closedForms n X)}
    (hP : IsPositiveForm (w + P)) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    IsPositiveForm (w + s • P) := by
  have he : w + s • P = (1 - s) • w + s • (w + P) := by
    rw [smul_add,← add_assoc,← add_smul,sub_add_cancel,one_smul]
  rw [he]
  exact fun e z hz v hv ↦ add_pos ((hw.smul (sub_pos.mpr hs.2)) e z hz v hv)
    ((hP.smul hs.1) e z hz v hv)

/-- The first test of the unnormalized volume has a background term of
order ε^(r+1) and a vertical error evaluated at one intermediate form.
Only pointwise existence of a frame is required. -/
theorem exists_horizontal_transgression (hw : IsPositiveForm w)
    (σ : Fin n ≃ Fin d ⊕ Fin r) (hd : 0 < d)
    (S T : Finset (Fin n)) (hS : S.card = d - 1) (hT : T.card = d)
    (Q : ↥(closedForms n X))
    (hQ : ∀ (e : Chart n X) z, z ∈ e.val.target → (metricMatrix Q e z).PosSemidef)
    (χ : FunR) (hχ : HasCompactSupport χ) (ψ : X → ℝ)
    (hframe : ∀ x, ∃ (e : Chart n X) (z : V) (J : Matrix (Fin n) (Fin n) ℂ)
      (Z : Matrix (Fin d) (Fin d) ℂ), z ∈ e.val.target ∧ e.val.symm z = x ∧
        Function.Injective J.mulVec ∧
        (Jᴴ * metricMatrix Q e z * J).submatrix σ.symm σ.symm = fromBlocks 1 0 0 0 ∧
        (Jᴴ * metricMatrix (ddC n X χ) e z * J).submatrix σ.symm σ.symm =
          fromBlocks Z 0 0 0 ∧ Z.trace.re = ψ x)
    {ε : ℝ} (hε : 0 < ε) (p : FunR) (hp : IsPositiveForm (ε • w + ddC n X p)) :
    let A := fun s : ℝ ↦ ε • w + s • ddC n X p
    let G := horizontalMixedDensity w Q (A 1) S
    Integrable (fun x ↦ χ x * G x) μ(w,hw) ∧
      ∃ s ∈ Ioo (0 : ℝ) 1,
        let W := horizontalMixedDensity w Q (A s) T
        Integrable (fun x ↦ W x * (p x * ψ x)) μ(w,hw) ∧
          (∫ x, χ x * G x ∂μ(w,hw)) =
          ε ^ (r + 1) * (∫ x, χ x * horizontalMixedDensity w Q w S x ∂μ(w,hw)) +
          ∫ x, W x * (p x * ψ x) ∂μ(w,hw) := by
  intro A G
  have : IsFiniteMeasureOnCompacts μ(w,hw) := riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  have h₁ : IsPositiveForm (A 1) := by simpa only [A,one_smul] using hp
  constructor
  · exact (χ.contMDiff.continuous.mul (hw.horizontalMixedDensity_nonneg Q _ hQ h₁ S).1)
      |>.integrable_of_hasCompactSupport hχ.mul_right
  let F := fun i ↦ if i ∈ S then Q else ε • w
  let B := fun i ↦ if i ∈ S then 0 else ddC n X p
  let C := fun i ↦ if i ∈ S then 0 else ddC n X χ
  let c := (n.choose S.card : ℝ)
  have hA (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : IsPositiveForm (A s) :=
    (hw.smul hε).positive_segment hp hs
  have he (s : ℝ) : F + s • B = fun i ↦ if i ∈ S then Q else A s := by
    funext i
    by_cases hi : i ∈ S <;> simp [F,B,hi,A]
  have hpos (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) (i : Fin n) (e : Chart n X)
      (z : V) (hz : z ∈ e.val.target) :
      (metricMatrix (F i + s • B i) e z).PosSemidef := by
    change (metricMatrix ((F + s • B) i) e z).PosSemidef
    rw [he]
    dsimp only
    split
    · exact hQ e z hz
    exact ((hA s hs).posDef e hz).posSemidef
  obtain ⟨s,hs,hi,ht⟩ := hw.exists_mixed_transgression F S χ p hχ hpos
  refine ⟨s,hs,?_⟩
  intro W
  let L := fun x ↦ deriv (fun t : ℝ ↦ mixedDensity w (F + s • B + t • C) x) 0
  have hL (x : X) : c * L x = W x * ψ x := by
    obtain ⟨e,z,J,Z,hz,rfl,hJ,hq,hr,ht'⟩ := hframe x
    unfold L
    rw [he,← ht']
    exact hw.deriv_eq_horizontalMixedDensity σ hd S T hS hT e hz J hJ Q (A s)
      (ddC n X χ) (hA s hs) hq hr
  have hw' (x : X) : W x * (p x * ψ x) = c * (p x * L x) := by
    rw [mul_left_comm,mul_left_comm c,hL]
  have hcard : n - S.card = r + 1 := by
    have h := Fintype.card_congr σ
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at h
    omega
  have h0 (x : X) : c * (χ x * mixedDensity w F x) =
      ε ^ (r + 1) * (χ x * horizontalMixedDensity w Q w S x) := by
    rw [mul_left_comm,mul_left_comm (ε ^ (r + 1)),← hcard,
      ← horizontalMixedDensity_smul]
    rfl
  have hg (x : X) : χ x * G x = c * (χ x * mixedDensity w (F + B) x) := by
    have h := he 1
    rw [one_smul] at h
    rw [h,mul_left_comm c]
    rfl
  simp only [hw']
  refine ⟨hi.const_mul c,?_⟩
  simp only [hg]
  rw [integral_const_mul,ht,mul_add,← integral_const_mul]
  simp only [h0]
  rw [integral_const_mul,integral_const_mul]

end LeanGeometry.Kahler.IsPositiveForm
