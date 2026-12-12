module

public import LeanGeometry.GMT.QValued.DLSApproxDiffEnergy
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import LeanGeometry.GMT.QValued.DLSBoundedExtension

/-! # Orthonormal coordinates and the norm convention in DLS Remarks 2.18–2.19 -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Metric Set Topology Asymptotics
open scoped ENNReal NNReal Pointwise
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {S T : Set (Source m)} {p : ℝ≥0∞}
  {Ω : Opens (Source m)} {f g : Source m → Sym (Source n) Q}
  {b c : Fin m → Source m → ℝ}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))

variable {ι : Type*} [Fintype ι]

private theorem sum_norm_sq_adjoint (A : Source m →L[ℝ] Source n)
    (e : OrthonormalBasis ι ℝ (Source m)) :
    ∑ j, ‖A (e j)‖ ^ 2 = ∑ k, ‖(ContinuousLinearMap.adjoint A)
      (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ^ 2 := by
  simp_rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_sq_inner_right (A _),
    ← ContinuousLinearMap.adjoint_inner_left]
  rw [Finset.sum_comm]
  simp only [e.sum_sq_inner_left]

/-- Column representation with the Hilbert–Schmidt norm. -/
@[expose] def dlsSheetMatrix (A : Source m →L[ℝ] Source n) :
    PiLp 2 (fun _ : Fin m => Source n) :=
  WithLp.toLp 2 (fun j => A (EuclideanSpace.single j 1))

/-- Parseval gives the same Hilbert–Schmidt norm in every orthonormal frame. -/
theorem dls_sheet_matrix_norm_sq (A : Source m →L[ℝ] Source n)
    (e : OrthonormalBasis ι ℝ (Source m)) :
    ‖dlsSheetMatrix A‖ ^ 2 = ∑ j, ‖A (e j)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2,sum_norm_sq_adjoint A e,
    ← sum_norm_sq_adjoint A (EuclideanSpace.basisFun (Fin m) ℝ)]
  simp only [dlsSheetMatrix,WithLp.ofLp_toLp,EuclideanSpace.basisFun_apply]

/-- DLS Remark 2.18, pointwise in the Q-tuple of approximate differentials. -/
theorem dls_remark_2_18 (L : Fin Q → Source m →L[ℝ] Source n)
    (e : OrthonormalBasis ι ℝ (Source m)) :
    ∑ j, ∑ i, ‖L i (e j)‖ ^ 2 = ∑ i, ‖dlsSheetMatrix (L i)‖ ^ 2 := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => (dls_sheet_matrix_norm_sq _ e).symm

/-- The frame can even vary pointwise, since the integrand is independent
of the orthonormal coordinates. -/
theorem dls_dirichlet_of_frame (hb : Bornology.IsBounded (Ω : Set (Source m)))
    (hf : MemMetricSobolev Ω 2 f)
    {a : Source m → Fin Q → Source n} {L : Source m → Fin Q → Source m →L[ℝ] Source n}
    (hd : ∀ᵐ x ∂μΩ, HasApproxQFDerivAt f (a x) (L x) x)
    (e : Source m → OrthonormalBasis ι ℝ (Source m)) :
    IntegrableOn (fun x => ∑ j, ∑ i, ‖L x i (e x j)‖ ^ 2) (Ω : Set (Source m)) ∧
    HasDirichletEnergy Ω f (∫ x in (Ω : Set (Source m)),
      ∑ j, ∑ i, ‖L x i (e x j)‖ ^ 2) := by
  have he (x : Source m) : ∑ j, ∑ i, ‖L x i (e x j)‖ ^ 2 =
      ∑ j, ∑ i, ‖L x i (EuclideanSpace.single j 1)‖ ^ 2 := by
    rw [dls_remark_2_18,← dls_remark_2_18 _ (EuclideanSpace.basisFun (Fin m) ℝ)]
    simp only [EuclideanSpace.basisFun_apply]
  simp_rw [he]
  exact dls_dirichlet_of_approx hb hf hd

/-- The norm in Remark 2.19 is distance to the zero configuration. -/
theorem dls_matching_zero_sq {E : Type*} [NormedAddCommGroup E] (a : Fin Q → E) :
    matchingDist (unorderedTuple a) (Sym.replicate Q 0) ^ 2 = ∑ i, ‖a i‖ ^ 2 := by
  let A : PiLp 2 (fun _ : Fin Q => E) := WithLp.toLp 2 a
  change matchingDist (forgetLabels A) _ ^ 2 = _
  rw [matchingDist_forgetLabels_replicate]
  change dist A 0 ^ 2 = _
  rw [dist_zero_right,PiLp.norm_sq_eq_of_L2]

/-- DLS Remark 2.19. Both the derivative and its columns have the
intrinsic norm in the corresponding unordered configuration space. -/
theorem dls_remark_2_19 (hb : Bornology.IsBounded (Ω : Set (Source m)))
    (hf : MemMetricSobolev Ω p f) (hc : IsLeastSobolevBound Ω p f b) :
    ∀ᵐ x ∂μΩ, ∀ a L, HasApproxQFDerivAt f a L x →
      (∀ j, matchingDist (unorderedTuple (fun i => L i (EuclideanSpace.single j 1)))
        (Sym.replicate Q 0) = b j x) ∧
      matchingDist (unorderedTuple (fun i => dlsSheetMatrix (L i))) (Sym.replicate Q 0) =
        dlsGradientSize b x := by
  filter_upwards [dls_partial_sq_eq_sheet_sum hb hf hc,ae_all_iff.mpr fun j => (hc.1.1 j).2]
    with x hx hnn a L hd
  have h0 {E : Type} [NormedAddCommGroup E] (u : Sym E Q) :
      0 ≤ matchingDist u (Sym.replicate Q 0) :=
    (show 0 ≤ dist u (Sym.replicate Q 0) from dist_nonneg)
  have he := hx a L hd
  constructor
  · intro j
    refine (sq_eq_sq₀ (h0 _) (hnn j)).mp ?_
    rw [dls_matching_zero_sq,he]
  unfold dlsGradientSize
  refine (sq_eq_sq₀ (h0 _) (Real.sqrt_nonneg _)).mp ?_
  rw [dls_matching_zero_sq,← dls_remark_2_18 _ (EuclideanSpace.basisFun (Fin m) ℝ),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [EuclideanSpace.basisFun_apply,he]

end LeanGeometry.QValued
