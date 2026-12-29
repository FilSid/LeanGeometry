module

public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! # Testing a complex fiber observable against complex functions

On a finite measure space a dual estimate on tests dense in the
mean-zero subspace bounds the unnormalized variance. For a linear test
operator the density follows if its orthogonal complement consists of
constants. This argument uses no strict positivity of a curvature form.
-/

public section
namespace LeanGeometry.Kahler

open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem test_inner {f g : X → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫_ℂ = ∫ x, conj (f x) * g x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy, RCLike.inner_apply, mul_comm]

private theorem test_norm {f : X → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  apply Complex.ofReal_injective
  have h : ⟪hf.toLp f, hf.toLp f⟫_ℂ = (‖hf.toLp f‖ : ℂ) ^ 2 :=
    inner_self_eq_norm_sq_to_K _
  rw [Complex.ofReal_pow, ← h,
    L2.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  rfl

private theorem dual_estimate {A Z : Lp ℂ 2 μ} {T : ι → Lp ℂ 2 μ} {cost : ℝ}
    (hZ : Z ∈ closure (range T)) (he : ⟪A, Z⟫_ℂ = ⟪Z, Z⟫_ℂ)
    (hc : 0 ≤ cost) (hb : ∀ i, ‖⟪A, T i⟫_ℂ‖ ^ 2 ≤ cost * ‖T i‖ ^ 2) :
    ‖Z‖ ^ 2 ≤ cost := by
  have hs : IsClosed {Y : Lp ℂ 2 μ | ‖⟪A, Y⟫_ℂ‖ ^ 2 ≤ cost * ‖Y‖ ^ 2} :=
    isClosed_le ((continuous_const.inner continuous_id).norm.pow 2)
      (continuous_const.mul (continuous_id.norm.pow 2))
  have ht : ‖⟪A, Z⟫_ℂ‖ ^ 2 ≤ cost * ‖Z‖ ^ 2 :=
    closure_minimal (by rintro _ ⟨i, rfl⟩; exact hb i) hs hZ
  rw [he, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at ht
  by_cases h : Z = 0
  · simpa only [h, norm_zero, zero_pow (by decide : 2 ≠ 0)] using hc
  rw [sq (‖Z‖ ^ 2)] at ht
  exact le_of_mul_le_mul_right ht (pow_pos (norm_pos_iff.mpr h) _)

private theorem complex_variance_le_of_centered_mem [IsFiniteMeasure μ] {S : X → ℂ} (hS : MemLp S 2 μ)
    (F : ι → X → ℂ) (hF : ∀ i, MemLp (F i) 2 μ)
    (hdense : ∀ (g : X → ℂ) (hg : MemLp g 2 μ), (∀ x, g x = S x - (⨍ y, S y ∂μ)) →
      hg.toLp g ∈ closure (range fun i ↦ (hF i).toLp (F i)))
    {cost : ℝ} (hcost : 0 ≤ cost)
    (hbound : ∀ i, ‖∫ x, conj (S x) * F i x ∂μ‖ ^ 2 ≤ cost * ∫ x, ‖F i x‖ ^ 2 ∂μ) :
    (∫ x, ‖S x - (∫ y, S y ∂μ) / (μ.real univ : ℂ)‖ ^ 2 ∂μ) ≤ cost := by
  let m := ⨍ y, S y ∂μ
  let M := fun _ : X ↦ m
  have hm : MemLp M 2 μ := memLp_const _
  have hz := hS.sub hm
  have hzero : (∫ x, (S - M) x ∂μ) = 0 := integral_sub_average μ S
  have he : ⟪hS.toLp S, hz.toLp (S - M)⟫_ℂ =
      ⟪hz.toLp (S - M), hz.toLp (S - M)⟫_ℂ := by
    have hh : ⟪hm.toLp M, hz.toLp (S - M)⟫_ℂ = 0 := by
      rw [test_inner hm hz]
      change (∫ x, conj m * (S - M) x ∂μ) = 0
      rw [integral_const_mul, hzero, mul_zero]
    rw [MemLp.toLp_sub hS hm] at hh ⊢
    rw [inner_sub_left, hh, sub_zero]
  have hi : (∫ x, ‖S x - (∫ y, S y ∂μ) / (μ.real univ : ℂ)‖ ^ 2 ∂μ) = ‖hz.toLp (S - M)‖ ^ 2 := by
    rw [test_norm hz]
    simp only [Pi.sub_apply, M, m, average_eq, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
  rw [hi]
  refine dual_estimate (hdense _ hz (fun _ ↦ rfl)) he hcost fun i ↦ ?_
  rw [test_inner hS (hF i), test_norm (hF i)]
  exact hbound i

/-- A bound on the functional given by the observable extends from
the tests to its centered value, yielding the finite-measure variance
bound. This includes the case of a measure of total mass zero. -/
theorem complex_fiber_variance_le_of_dense [IsFiniteMeasure μ] {S : X → ℂ} (hS : MemLp S 2 μ)
    (F : ι → X → ℂ) (hF : ∀ i, MemLp (F i) 2 μ)
    (hdense : ∀ (g : X → ℂ) (hg : MemLp g 2 μ), (∫ x, g x ∂μ) = 0 →
      hg.toLp g ∈ closure (range fun i ↦ (hF i).toLp (F i)))
    {cost : ℝ} (hcost : 0 ≤ cost)
    (hbound : ∀ i, ‖∫ x, conj (S x) * F i x ∂μ‖ ^ 2 ≤ cost * ∫ x, ‖F i x‖ ^ 2 ∂μ) :
    (∫ x, ‖S x - (∫ y, S y ∂μ) / (μ.real univ : ℂ)‖ ^ 2 ∂μ) ≤ cost := by
  refine complex_variance_le_of_centered_mem hS F hF ?_ hcost hbound
  intro g hg he
  apply hdense g hg
  simp_rw [he]
  exact integral_sub_average μ S

/-- The corresponding test estimate for a real observable. -/
theorem fiber_variance_le_of_dense [IsFiniteMeasure μ] {S : X → ℝ} (hS : MemLp S 2 μ)
    (F : ι → X → ℂ) (hF : ∀ i, MemLp (F i) 2 μ)
    (hdense : ∀ (g : X → ℂ) (hg : MemLp g 2 μ), (∫ x, g x ∂μ) = 0 →
      hg.toLp g ∈ closure (range fun i ↦ (hF i).toLp (F i)))
    {cost : ℝ} (hcost : 0 ≤ cost)
    (hbound : ∀ i, ‖∫ x, (S x : ℂ) * F i x ∂μ‖ ^ 2 ≤ cost * ∫ x, ‖F i x‖ ^ 2 ∂μ) :
    (∫ x, (S x - (∫ y, S y ∂μ) / μ.real univ) ^ 2 ∂μ) ≤ cost := by
  have hs : MemLp (fun x ↦ (S x : ℂ)) 2 μ := hS.ofReal
  have h := complex_fiber_variance_le_of_dense hs F hF hdense hcost (fun i ↦ by
    simpa only [Complex.conj_ofReal] using hbound i)
  simpa only [integral_complex_ofReal, ← Complex.ofReal_div, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, sq_abs] using h

variable [AddCommGroup ι] [Module ℂ ι]

private theorem mem_closure_of_orthogonal
    (F : ι →ₗ[ℂ] (X → ℂ)) (hF : ∀ i, MemLp (F i) 2 μ)
    (g : X → ℂ) (hg : MemLp g 2 μ)
    (hker : ∀ u : X → ℂ, MemLp u 2 μ →
      (∀ i, (∫ x, conj (u x) * F i x ∂μ) = 0) → (∫ x, conj (u x) * g x ∂μ) = 0) :
    hg.toLp g ∈ closure (range fun i ↦ (hF i).toLp (F i)) := by
  let T : ι →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := fun i ↦ (hF i).toLp (F i)
      map_add' := fun i j ↦ by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (Filter.EventuallyEq.of_eq (map_add F i j))
      map_smul' := fun c i ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (Filter.EventuallyEq.of_eq (map_smul F c i)) }
  change hg.toLp g ∈ closure (T.range : Set (Lp ℂ 2 μ))
  rw [← Submodule.topologicalClosure_coe, ← Submodule.orthogonal_orthogonal_eq_closure]
  apply (Submodule.mem_orthogonal _ _).mpr
  intro u hu
  rw [← Lp.toLp_coeFn u (Lp.memLp u), test_inner]
  apply hker u (Lp.memLp u)
  intro i
  rw [← test_inner (Lp.memLp u) (hF i), Lp.toLp_coeFn]
  exact (Submodule.mem_orthogonal' _ _).mp hu (T i) ⟨i, rfl⟩

/-- Every mean-zero function is approximable in complex L² by images
of the linear test operator if all its annihilators are constant.
Only the inclusion in the constants is needed. -/
theorem mean_zero_mem_closure_of_annihilator
    (F : ι →ₗ[ℂ] (X → ℂ)) (hF : ∀ i, MemLp (F i) 2 μ)
    (hker : ∀ g : X → ℂ, MemLp g 2 μ →
      (∀ i, (∫ x, conj (g x) * F i x ∂μ) = 0) → ∃ c : ℂ, ∀ᵐ x ∂μ, g x = c)
    (g : X → ℂ) (hg : MemLp g 2 μ) (hg0 : (∫ x, g x ∂μ) = 0) :
    hg.toLp g ∈ closure (range fun i ↦ (hF i).toLp (F i)) := by
  refine mem_closure_of_orthogonal F hF g hg fun u hu ht ↦ ?_
  obtain ⟨c, hc⟩ := hker u hu ht
  calc
    _ = ∫ x, conj c * g x ∂μ := integral_congr_ae (hc.mono fun x hx ↦ by rw [hx])
    _ = 0 := by rw [integral_const_mul, hg0, mul_zero]

/-- Only the centered observable must be orthogonal to the annihilator.
This permits nonconstant holomorphic functions in the weak kernel. -/
theorem complex_variance_le_of_orthogonal [IsFiniteMeasure μ] {S : X → ℂ} (hS : MemLp S 2 μ)
    (F : ι →ₗ[ℂ] (X → ℂ)) (hF : ∀ i, MemLp (F i) 2 μ)
    (hker : ∀ g : X → ℂ, MemLp g 2 μ →
      (∀ i, (∫ x, conj (g x) * F i x ∂μ) = 0) →
        (∫ x, conj (g x) * (S x - (∫ y, S y ∂μ) / (μ.real univ : ℂ)) ∂μ) = 0)
    {cost : ℝ} (hcost : 0 ≤ cost)
    (hbound : ∀ i, ‖∫ x, conj (S x) * F i x ∂μ‖ ^ 2 ≤ cost * ∫ x, ‖F i x‖ ^ 2 ∂μ) :
    (∫ x, ‖S x - (∫ y, S y ∂μ) / (μ.real univ : ℂ)‖ ^ 2 ∂μ) ≤ cost := by
  refine complex_variance_le_of_centered_mem hS F hF ?_ hcost hbound
  intro g hg he
  refine mem_closure_of_orthogonal F hF g hg fun u hu ht ↦ ?_
  simp_rw [he]
  simpa only [average_eq, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
    using hker u hu ht

/-- Variance bound directly from the adjoint kernel and the dual test
estimate. The finite measure need not be normalized. -/
theorem complex_fiber_variance_le_of_annihilator [IsFiniteMeasure μ] {S : X → ℂ} (hS : MemLp S 2 μ)
    (F : ι →ₗ[ℂ] (X → ℂ)) (hF : ∀ i, MemLp (F i) 2 μ)
    (hker : ∀ g : X → ℂ, MemLp g 2 μ →
      (∀ i, (∫ x, conj (g x) * F i x ∂μ) = 0) → ∃ c : ℂ, ∀ᵐ x ∂μ, g x = c)
    {cost : ℝ} (hcost : 0 ≤ cost)
    (hbound : ∀ i, ‖∫ x, conj (S x) * F i x ∂μ‖ ^ 2 ≤ cost * ∫ x, ‖F i x‖ ^ 2 ∂μ) :
    (∫ x, ‖S x - (∫ y, S y ∂μ) / (μ.real univ : ℂ)‖ ^ 2 ∂μ) ≤ cost :=
  complex_fiber_variance_le_of_dense hS F hF (mean_zero_mem_closure_of_annihilator F hF hker)
    hcost hbound

/-- Real-observable version of the adjoint kernel criterion. -/
theorem fiber_variance_le_of_annihilator [IsFiniteMeasure μ] {S : X → ℝ} (hS : MemLp S 2 μ)
    (F : ι →ₗ[ℂ] (X → ℂ)) (hF : ∀ i, MemLp (F i) 2 μ)
    (hker : ∀ g : X → ℂ, MemLp g 2 μ →
      (∀ i, (∫ x, conj (g x) * F i x ∂μ) = 0) → ∃ c : ℂ, ∀ᵐ x ∂μ, g x = c)
    {cost : ℝ} (hcost : 0 ≤ cost)
    (hbound : ∀ i, ‖∫ x, (S x : ℂ) * F i x ∂μ‖ ^ 2 ≤ cost * ∫ x, ‖F i x‖ ^ 2 ∂μ) :
    (∫ x, (S x - (∫ y, S y ∂μ) / μ.real univ) ^ 2 ∂μ) ≤ cost :=
  fiber_variance_le_of_dense hS F hF (mean_zero_mem_closure_of_annihilator F hF hker)
    hcost hbound

end LeanGeometry.Kahler
