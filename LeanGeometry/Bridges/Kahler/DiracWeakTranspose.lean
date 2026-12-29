module

public import LeanGeometry.Geometry.Kahler.DiracFirstOrder
public import LeanGeometry.Geometry.Kahler.DiracOperator
import LeanGeometry.Geometry.Kahler.DiracTestExtension
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-! # Weak transpose of the graded Dirac operator in a chart

Each scalar test in one even coordinate extends to a smooth even section. Testing
the global weak identity on these sections gives the componentwise distributional
identity for the real first-order system. The pairing in these dual coordinates is
bilinear, and the measure is additive Haar measure.
-/

public section
namespace LeanGeometry.Kahler.PolySection

open KAWA MeasureTheory DiracSmoothing
open scoped ContDiff Manifold Distributions

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X]
    {w : ↥(closedForms n X)} {hw : IsPositiveForm w} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}
    {μ : Measure (Fin n → ℂ)} [μ.IsAddHaarMeasure] {K : Set (Fin n → ℂ)}
    {u : PolyIndex n 1 → (Fin n → ℂ) → ℂ} {g : PolyIndex n 0 → (Fin n → ℂ) → ℂ}

local notation "V" => (Fin n → ℂ)

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] in
private theorem integrable_coeff_mul (e : Chart n X) (hK : IsCompact K) (hKU : K ⊆ e.val.target)
    {p : V → ℂ} (hp : MemLp p 2 μ) (hpK : Function.support p ⊆ K)
    (s : PolySection hw f) (J : Finset (Fin n)) :
    Integrable (fun z ↦ p z * s.coeff e z J) μ := by
  have hc : ContinuousOn (fun z ↦ s.coeff e z J) K :=
    fun z hz ↦ (contDiffAt_pi.mp (s.smooth e (hKU hz)) J).continuousAt.continuousWithinAt
  apply (integrableOn_iff_integrable_of_support_subset
    ((Function.support_mul_subset_left p (fun z ↦ s.coeff e z J)).trans hpK)).mp
  exact (hp.restrict K).integrable_mul
    (hc.memLp_restrict_of_subset_isCompact hK hK.measurableSet Set.Subset.rfl 2)

omit [T2Space X] in
private theorem gradeDirac_single (e : Chart n X)
    (j : PolyIndex n 0) (φ : V → ℂ) (t : ↥(grade hw f 0))
    (ht : ∀ k : PolyIndex n 0, (fun y ↦ t.val.coeff e y k.val) = if k = j then φ else 0)
    (i : PolyIndex n 1) {z : V} (hz : z ∈ e.val.target) :
    (gradeDirac hw f 0 t).val.coeff e z i.val =
      (∑ d, polyPrincipal (metricMatrix w e) i j d z * fderiv ℝ φ z (polyDirection n d)) +
      polyLower (chartLogWeight w f e) i j z * φ z := by
  rw [gradeDirac_apply, dirac_coeff _ e hz, t.val.polyDirac_eq_firstOrder t.property e hz i,
    firstOrder, Finset.sum_eq_single j]
  · have h : (fun y ↦ t.val.coeff e y j.val) = φ := by rw [ht, ite_eq_left rfl]
    rw [h, congrFun h z]
  · intro k _ hk
    have h : (fun y ↦ t.val.coeff e y k.val) = 0 := by rw [ht, ite_eq_right hk]
    have he : t.val.coeff e z k.val = 0 := congrFun h z
    have hz₀ : fderiv ℝ (0 : V → ℂ) z = 0 := fderiv_const_apply (𝕜 := ℝ) (0 : ℂ)
    simp only [h, he, hz₀, _root_.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  · exact fun hj ↦ (hj (Finset.mem_univ j)).elim

/-- A weak equation on the even section space yields the scalar test identities
needed for smooth approximation in the graph of the transpose. -/
theorem weak_transpose_of_gradeDirac
    (e : Chart n X) (hK : IsCompact K) (hKU : K ⊆ e.val.target)
    (hu : ∀ i, MemLp (u i) 2 μ) (hg : ∀ j, MemLp (g j) 2 μ)
    (huK : ∀ i, Function.support (u i) ⊆ K) (hgK : ∀ j, Function.support (g j) ⊆ K)
    (hwk : ∀ t : ↥(grade hw f 0),
      (∫ z, ∑ i, u i z * (gradeDirac hw f 0 t).val.coeff e z i.val ∂μ) =
      ∫ z, ∑ j, g j z * t.val.coeff e z j.val ∂μ) :
    ∀ j (φ : V → ℂ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ e.val.target →
      (∫ y, φ y * g j y ∂μ) = ∑ i, ∫ y, u i y *
        ((∑ d, polyPrincipal (metricMatrix w e) i j d y * fderiv ℝ φ y (polyDirection n d)) +
          polyLower (chartLogWeight w f e) i j y * φ y) ∂μ := by
  intro j φ hφ hc hs
  let Ω : TopologicalSpace.Opens V := ⟨e.val.target, e.val.open_target⟩
  let ψ : 𝓓(Ω, ℂ) := ⟨φ, hφ, hc, hs⟩
  let t := extendGrade hw f e 0 (Ω := Ω) (Set.Subset.refl _) (Pi.single j ψ)
  have ht (k : PolyIndex n 0) :
      (fun y ↦ t.val.coeff e y k.val) = if k = j then φ else 0 := by
    funext y
    unfold t
    rw [extendGrade_coeff]
    by_cases hk : k = j
    · rw [hk, Pi.single_eq_same, ite_eq_left rfl]
      rfl
    rw [Pi.single_eq_of_ne hk, ite_eq_right hk]
    rfl
  have h := hwk t
  rw [integral_finsetSum _ (fun i _ ↦ integrable_coeff_mul e hK hKU (hu i) (huK i)
      (gradeDirac hw f 0 t).val i.val),
    integral_finsetSum _ (fun k _ ↦ integrable_coeff_mul e hK hKU (hg k) (hgK k) t.val k.val)]
    at h
  calc
    _ = ∑ k, ∫ z, g k z * t.val.coeff e z k.val ∂μ := by
      rw [Finset.sum_eq_single j]
      · refine integral_congr_ae (ae_of_all μ fun y ↦ ?_)
        have he : t.val.coeff e y j.val = φ y := congrFun ((ht j).trans (ite_eq_left rfl)) y
        exact (mul_comm _ _).trans (congrArg (g j y * ·) he.symm)
      · intro k _ hk
        have he (y : V) : t.val.coeff e y k.val = 0 :=
          congrFun ((ht k).trans (ite_eq_right hk)) y
        simp only [he, mul_zero, integral_zero]
      · exact fun hj ↦ (hj (Finset.mem_univ j)).elim
    _ = _ := by
      rw [← h]
      refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae (ae_of_all μ fun z ↦ ?_)
      by_cases hz : z ∈ K
      · exact congrArg (u i z * ·) (gradeDirac_single e j φ t ht i (hKU hz))
      simp only [Function.support_subset_iff'.mp (huK i) z hz, zero_mul]

end LeanGeometry.Kahler.PolySection
