module

public import LeanGeometry.Bridges.Kahler.MixedStokes
public import LeanGeometry.Geometry.Kahler.PrimitivePencil
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Transgression for the first mixed trace test

Keep a prescribed set of slots fixed and interpolate linearly in the
others. The mean value theorem selects one intermediate background
for the given compact test. Stokes transfers the derivative in every
varying slot to this test. The resulting expression is a single
directional derivative at that background.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Matrix MeasureTheory Filter Equiv Function Set
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ComplexOrder

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "J" => realEuclideanModel n
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
local notation "μ(" a "," h ")" =>
  riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive a h)

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

private theorem transfer_slot (hw : IsPositiveForm w) (A : Fin n → ↥(closedForms n X))
    (hA : ∀ i (e : Chart n X) z, z ∈ e.val.target → (metricMatrix (A i) e z).PosSemidef)
    (S : Finset (Fin n)) (t p : FunR) (ht : HasCompactSupport t) (i : Fin n) :
    let B := if i ∈ S then 0 else ddC n X p
    let C := if i ∈ S then 0 else ddC n X t
    Integrable (fun x ↦ p x * mixedDensity w (update A i C) x) μ(w,hw) ∧
      (∫ x, t x * mixedDensity w (update A i B) x ∂μ(w,hw)) =
        ∫ x, p x * mixedDensity w (update A i C) x ∂μ(w,hw) := by
  by_cases hi : i ∈ S
  · have hz : mixedDensity w (update A i 0) = 0 :=
      (mixedDensity w).map_coord_zero i (update_self _ _ _)
    simp [hi,hz]
  simp only [ite_eq_right hi]
  have : IsFiniteMeasureOnCompacts μ(w,hw) := riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  cases n with
  | zero => exact i.elim0
  | succ n =>
    let σ : Perm (Fin (n + 1)) := swap 0 i
    let B := fun j : Fin n ↦ A (σ j.succ)
    have he (u : ↥(closedForms (n + 1) X)) :
        mixedDensity w (update A i u) = mixedDensity w (Fin.cons u B) := by
      rw [← mixedDensity_perm _ _ σ]
      congr 1
      funext j
      refine Fin.cases ?_ (fun k ↦ ?_) j
      · simp [σ]
      have hn : σ k.succ ≠ i := by
        have h0 : σ 0 = i := swap_apply_left _ _
        exact fun h ↦ k.succ_ne_zero (σ.injective (h.trans h0.symm))
      simp [update_of_ne hn,B]
    rw [he,he]
    exact ⟨hw.integrable_mul_mixedDensity_ddC B p t (.inr ht),
      hw.integral_mixedDensity_ddC_comm B (fun _ ↦ hA _) t p ht⟩

private noncomputable def weightedMixed (hw : IsPositiveForm w) (t : FunR)
    (ht : HasCompactSupport t) : (Fin n → ↥(closedForms n X)) →ₘₗ[ℝ] ℝ where
  toFun A := ∫ x, t x * mixedDensity w A x ∂μ(w,hw)
  map_update_add' A i a b := by
    have : IsFiniteMeasureOnCompacts μ(w,hw) := riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
    have hi (B : Fin n → ↥(closedForms n X)) :
        Integrable (fun x ↦ t x * mixedDensity w B x) μ(w,hw) :=
      (t.contMDiff.continuous.mul (hw.mixedDensity_continuous _)).integrable_of_hasCompactSupport
        ht.mul_right
    rw [MultilinearMap.map_update_add]
    simp only [Pi.add_apply,mul_add]
    exact integral_add (hi _) (hi _)
  map_update_smul' A i c a := by
    rw [MultilinearMap.map_update_smul]
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    exact mul_left_comm _ _ _

/-- For a fixed compactly supported test one intermediate metric
suffices. Only positivity along the open segment is needed. -/
theorem exists_mixed_transgression (hw : IsPositiveForm w) (A : Fin n → ↥(closedForms n X))
    (S : Finset (Fin n)) (t p : FunR) (ht : HasCompactSupport t)
    (hA : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ i (e : Chart n X) z, z ∈ e.val.target →
      (metricMatrix (A i + s • (if i ∈ S then 0 else ddC n X p)) e z).PosSemidef) :
    let B := fun i ↦ if i ∈ S then 0 else ddC n X p
    let C := fun i ↦ if i ∈ S then 0 else ddC n X t
    ∃ s ∈ Ioo (0 : ℝ) 1,
      let L := fun x ↦ deriv (fun r : ℝ ↦ mixedDensity w (A + s • B + r • C) x) 0
      Integrable (fun x ↦ p x * L x) μ(w,hw) ∧
        (∫ x, t x * mixedDensity w (A + B) x ∂μ(w,hw)) =
          (∫ x, t x * mixedDensity w A x ∂μ(w,hw)) + ∫ x, p x * L x ∂μ(w,hw) := by
  intro B C
  let T := hw.weightedMixed t ht
  let F := fun s : ℝ ↦ T (A + s • B)
  let G := fun s : ℝ ↦ ∑ i, T (update (A + s • B) i (B i))
  have hd (s : ℝ) : HasDerivAt F (G s) s := hasDerivAt_multilinear_line T A B s
  obtain ⟨s,hs,h⟩ := exists_hasDerivAt_eq_slope F G zero_lt_one
    (fun u _ ↦ (hd u).continuousAt.continuousWithinAt) (fun u _ ↦ hd u)
  refine ⟨s,hs,?_⟩
  intro L
  let W := A + s • B
  let H := fun i x ↦ p x * mixedDensity w (update W i (C i)) x
  have he (i : Fin n) := hw.transfer_slot W (hA s hs) S t p ht i
  have hl (x : X) : p x * L x = ∑ i, H i x := by
    let R := (LinearMap.proj x : (X → ℝ) →ₗ[ℝ] ℝ).compMultilinearMap (mixedDensity w)
    have hL := (hasDerivAt_multilinear_line R W C 0).deriv
    rw [zero_smul,add_zero] at hL
    unfold H
    rw [← Finset.mul_sum]
    exact congrArg (p x * ·) hL
  have hi (i : Fin n) : Integrable (H i) μ(w,hw) := (he i).1
  constructor
  · simp only [hl]
    exact integrable_finsetSum _ fun i _ ↦ hi i
  have hg : G s = ∫ x, p x * L x ∂μ(w,hw) := by
    simp only [hl]
    rw [integral_finsetSum _ (fun i _ ↦ hi i)]
    exact Finset.sum_congr rfl fun i _ ↦ (he i).2
  rw [sub_zero, div_one, hg] at h
  have h' := (sub_eq_iff_eq_add'.mp h.symm)
  simp only [F,one_smul,zero_smul,add_zero] at h'
  exact h'

end LeanGeometry.Kahler.IsPositiveForm
