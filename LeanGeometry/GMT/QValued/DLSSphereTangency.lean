module

public import LeanGeometry.GMT.QValued.DLSSphereEnergy
import LeanGeometry.GMT.QValued.DLSSliceScalar

/-!
# Tangency of weak derivatives on the unit sphere

The projected coordinate fields satisfy ∑ θⱼ Xⱼ = 0. Testing their weak
derivatives with θⱼ φ yields the same identity for arbitrary scalar Sobolev
functions. Thus on a chart where |θᵢ| stays away from zero, one can discard
the i-th bound in the energy estimate for a multiple-valued map.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal ContDiff Topology

variable {m Q : ℕ} {E : Type*} [NormedAddCommGroup E]
local notation "X" => Source m
local notation "S" => (sphere (0:X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)

private theorem sq_coords (θ : S) : ∑ j, θ.val j ^ 2 = 1 := by
  simpa only [Real.norm_eq_abs,sq_abs,norm_eq_of_mem_sphere,one_pow] using
    (EuclideanSpace.norm_sq_eq θ.val).symm

private theorem tangent_sum (θ : S) : ∑ j, θ.val j • dlsSphereVector j θ = 0 := by
  simp only [dlsSphereVector,smul_sub,smul_smul,← sq,Finset.sum_sub_distrib,← Finset.sum_smul,
    sq_coords,one_smul,sub_eq_zero]
  ext i
  simp [EuclideanSpace.single,Pi.single_apply]

private theorem tangent_test (θ : S) {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ∑ j, (((m:ℝ)-1)*θ.val j*(θ.val j*φ θ.val) -
      fderiv ℝ (fun y => y j * φ y) θ.val (dlsSphereVector j θ)) = 0 := by
  have he (j : Fin m) :
      ((m:ℝ)-1)*θ.val j*(θ.val j*φ θ.val) -
        fderiv ℝ (fun y => y j * φ y) θ.val (dlsSphereVector j θ) =
      (m:ℝ)*φ θ.val * θ.val j ^ 2 - φ θ.val -
        fderiv ℝ φ θ.val (θ.val j • dlsSphereVector j θ) := by
    have hp : HasFDerivAt (fun y : X => y j) (EuclideanSpace.proj j : X →L[ℝ] ℝ) θ.val :=
      (EuclideanSpace.proj j : X →L[ℝ] ℝ).hasFDerivAt
    rw [show (fun y : X => y j * φ y) = (fun y : X => y j) * φ from rfl,
      (hp.mul (hφ.differentiable (by simp) θ.val).hasFDerivAt).fderiv]
    simp only [add_apply,smul_apply,map_smul,smul_eq_mul]
    have h : (EuclideanSpace.proj j : X →L[ℝ] ℝ) (dlsSphereVector j θ) =
        1 - θ.val j * θ.val j := by
      change (dlsSphereVector j θ) j = _
      simp [dlsSphereVector]
    rw [h]
    ring
  simp only [he,Finset.sum_sub_distrib,← Finset.mul_sum,sq_coords,← map_sum,tangent_sum,
    map_zero,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,sub_self]

/-- Weak spherical gradient vectors are almost everywhere orthogonal to
the position vector. -/
theorem dls_weak_sphere_tangent [NeZero m] {u : S → ℝ} {g : Fin m → S → ℝ}
    (hu : Integrable u σ) (hg : ∀ j, Integrable (g j) σ)
    (hw : ∀ j, IsWeakSpherePartial u (g j) j) :
    ∀ᵐ θ : S ∂σ, ∑ j, θ.val j * g j θ = 0 := by
  let v (θ : S) := ∑ j, g j θ * θ.val j
  have hi (j : Fin m) : Continuous (fun θ : S => θ.val j) :=
    (EuclideanSpace.proj j : X →L[ℝ] ℝ).continuous.comp continuous_subtype_val
  have hv : Integrable v σ :=
    integrable_finsetSum _ fun j _ => dls_sphere_integrable_mul (hg j) (hi j)
  have hz : IsWeakSpherePartial 0 0 (0 : Fin m) := by intro φ _; simp
  have h : IsWeakSpherePartial 0 v (0 : Fin m) := by
    intro φ hφ
    let ψ (j : Fin m) (y : X) := y j * φ y
    have hd (j : Fin m) : ContDiff ℝ ∞ (ψ j) :=
      (EuclideanSpace.proj j : X →L[ℝ] ℝ).contDiff.mul hφ
    simp only [v,Finset.sum_mul,mul_assoc,Pi.zero_apply,zero_mul,integral_zero]
    rw [integral_finsetSum _ (fun j _ => dls_sphere_integrable_mul (hg j)
      (φ:=fun θ => θ.val j * φ θ.val) ((hi j).mul (hφ.continuous.comp continuous_subtype_val)))]
    simp_rw [show ∀ j, (∫ θ : S, g j θ * (θ.val j * φ θ.val) ∂σ) =
        ∫ θ : S, u θ * (((m:ℝ)-1)*θ.val j*(θ.val j*φ θ.val) -
          fderiv ℝ (fun y => y j * φ y) θ.val (dlsSphereVector j θ)) ∂σ from
        fun j => hw j _ (hd j)]
    rw [← integral_finsetSum _ (fun j _ => dls_sphere_integrable_mul hu
      (dls_sphere_test_continuous j (φ:=fun y => y j * φ y) (hd j)))]
    simp only [← Finset.mul_sum,tangent_test _ hφ,mul_zero,integral_zero]
  filter_upwards [h.ae_eq hz hv (integrable_zero _ _ _)] with θ hθ
  simpa only [v,mul_comm,Pi.zero_apply] using hθ


/-- Even after passage to the least simultaneous bounds of all probes,
the omitted coordinate is controlled by the other coordinates on its chart. -/
theorem IsLeastSphereSobolevBound.erase [NeZero m] {u : S → Sym E Q} {b : Fin m → S → ℝ}
    (hb : IsLeastSphereSobolevBound 2 u b) :
    ∀ᵐ θ : S ∂σ, ∀ i, (θ.val i * b i θ) ^ 2 ≤ ∑ j ∈ Finset.univ.erase i, b j θ ^ 2 := by
  let B (i : Fin m) (θ : S) := ∑ j ∈ Finset.univ.erase i, b j θ ^ 2
  let c (i : Fin m) (θ : S) := Real.sqrt (B i θ) + (1 - |θ.val i|) * b i θ
  have hp (i : Fin m) (θ : S) : 0 ≤ B i θ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ht (i : Fin m) (θ : S) : |θ.val i| ≤ 1 := by
    simpa only [Real.norm_eq_abs,norm_eq_of_mem_sphere] using (PiLp.norm_apply_le θ.val i)
  have hc : IsSphereSobolevBound 2 u c := by
    constructor
    · intro i
      have hB : Integrable (B i) σ :=
        integrable_finsetSum _ fun j _ => (hb.1.1 j).1.integrable_sq
      have hr : MemLp (fun θ => Real.sqrt (B i θ)) 2 σ := by
        apply (memLp_two_iff_integrable_sq_norm
          (Real.continuous_sqrt.comp_aestronglyMeasurable hB.aestronglyMeasurable)).mpr
        simpa only [Function.comp_apply,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (hp i _)] using hB
      have hi : Continuous (fun θ : S => θ.val i) :=
        (EuclideanSpace.proj i : X →L[ℝ] ℝ).continuous.comp continuous_subtype_val
      have hs : MemLp (fun θ : S => (1 - |θ.val i|) * b i θ) 2 σ := by
        refine (hb.1.1 i).1.mono ((continuous_const.sub hi.abs).aestronglyMeasurable.mul
          (hb.1.1 i).1.aestronglyMeasurable) ?_
        filter_upwards with θ
        rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (ht i θ))]
        exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (abs_nonneg _))
      refine ⟨hr.add hs,?_⟩
      filter_upwards [(hb.1.1 i).2] with θ hθ
      exact add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (sub_nonneg.mpr (ht i θ)) hθ)
    · intro T
      obtain ⟨hu,h⟩ := hb.1.2 T
      choose g hg hw hm using h
      refine ⟨hu,fun i => ⟨g i,hg i,hw i,?_⟩⟩
      filter_upwards [dls_weak_sphere_tangent (hu.integrable one_le_two)
        (fun j => (hg j).integrable one_le_two) hw,ae_all_iff.mpr hm] with θ hθ hle
      let s := Finset.univ.erase i
      have hs : (∑ j ∈ s, θ.val j * g j θ) = -(θ.val i * g i θ) :=
        eq_neg_of_add_eq_zero_left ((Finset.sum_erase_add _ _ (Finset.mem_univ i)).trans hθ)
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun j => θ.val j) (fun j => g j θ)
      rw [hs,neg_sq] at hcs
      have h₁ : (∑ j ∈ s, θ.val j ^ 2) ≤ 1 :=
        (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans_eq (sq_coords θ)
      have h₂ : (∑ j ∈ s, g j θ ^ 2) ≤ B i θ :=
        Finset.sum_le_sum fun j _ => sq_le_sq.mpr ((hle j).trans (le_abs_self _))
      have h₃ : |θ.val i| * |g i θ| ≤ Real.sqrt (B i θ) := by
        rw [← abs_mul,← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (hcs.trans ((mul_le_of_le_one_left
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) h₁).trans h₂))
      unfold c
      linarith [mul_le_mul_of_nonneg_left (hle i) (sub_nonneg.mpr (ht i θ))]
  filter_upwards [ae_all_iff.mpr (hb.2 _ hc),ae_all_iff.mpr fun j => (hb.1.1 j).2] with θ h h'
  intro i
  have h₁ : |θ.val i * b i θ| ≤ Real.sqrt (B i θ) := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ b i θ from h' i)]
    have h₂ := h i
    unfold c at h₂
    linarith
  exact sq_le_sq.mpr (h₁.trans (le_abs_self _)) |>.trans_eq (Real.sq_sqrt (hp i θ))

end LeanGeometry.QValued
