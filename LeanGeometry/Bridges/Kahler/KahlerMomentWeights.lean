module

public import LeanGeometry.Geometry.Kahler.RicciDensity
import LeanGeometry.Geometry.Kahler.HermitianFlatCoordinates
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Weights of a commuting infinitesimal unitary action

Normalize the Hermitian metric at the point and diagonalize the commuting
self-adjoint maps −iA. The family of all joint eigenvalues can be indexed
by an infinite function space, so first retain just the joint eigenspaces
of positive dimension. The common kernel then splits off from the
quadratic moment map as the space of zero weights.
-/

public section
namespace LeanGeometry.Kahler

open Module KAWA Complex Matrix
open scoped InnerProductSpace Function

private theorem common_eigenbasis {H E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {m : ℕ} (hm : finrank ℂ E = m) (B : H → E →ₗ[ℂ] E) (hs : ∀ ξ, (B ξ).IsSymmetric)
    (hc : ∀ ξ η v, B ξ (B η v) = B η (B ξ v)) :
    ∃ b : OrthonormalBasis (Fin m) ℂ E, ∀ i ξ, ∃ c : ℝ, B ξ (b i) = (c : ℂ) • b i := by
  classical
  let W := fun χ : H → ℂ ↦ ⨅ ξ, End.eigenspace (B ξ) (χ ξ)
  let S := {χ : H → ℂ // W χ ≠ ⊥}
  have hC : Pairwise (Commute on B) := fun ξ η _ ↦ LinearMap.ext (hc ξ η)
  have ht : ⨆ χ : S, W χ.val = ⊤ :=
    (iSup_ne_bot_subtype W).trans (LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute hs hC)
  have hO : OrthogonalFamily ℂ (fun χ ↦ W χ) fun χ ↦ (W χ).subtypeₗᵢ :=
    LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces hs
  let : Fintype S := (Submodule.finite_ne_bot_of_iSupIndep hO.independent).fintype
  have hO' := hO.comp (show Function.Injective (fun x : S ↦ x.val) from Subtype.val_injective)
  have hJ : DirectSum.IsInternal (fun χ : S ↦ W χ.val) := hO'.isInternal_iff.mpr (by
    rw [ht, Submodule.top_orthogonal_eq_bot])
  let b := hJ.subordinateOrthonormalBasis hm hO'
  refine ⟨b,fun i ξ ↦ ?_⟩
  let χ := hJ.subordinateOrthonormalBasisIndex hm i hO'
  have h : b i ∈ W χ.val := hJ.subordinateOrthonormalBasis_subordinate hm i hO'
  have he : b i ∈ End.eigenspace (B ξ) (χ.val ξ) := (Submodule.mem_iInf _).mp h ξ
  have he' : End.HasEigenvalue (B ξ) (χ.val ξ) :=
    End.hasEigenvalue_of_hasEigenvector ⟨he, b.orthonormal.ne_zero i⟩
  have hr : ((χ.val ξ).re : ℂ) = χ.val ξ :=
    RCLike.conj_eq_iff_re.mp ((hs ξ).conj_eigenvalue_eq_self he')
  refine ⟨(χ.val ξ).re, ?_⟩
  rw [hr]
  exact End.mem_eigenspace_iff.mp he

variable {n : ℕ} {X H : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)} [NormedAddCommGroup H] [NormedSpace ℝ H]
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)

private theorem metric_coordinates (hw : IsPositiveForm w)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    ∃ L : V ≃L[ℂ] E, ∀ u v, w.val e z ![u,v] = 2 * (⟪L u,L v⟫_ℂ).im := by
  obtain ⟨L,hL⟩ := exists_equiv_of_posDef_pullback (hw.posDef e hz)
    (LinearMap.id (M := V)) Function.injective_id
  refine ⟨L.trans (EuclideanSpace.equiv _ _).symm,fun u v ↦ ?_⟩
  rw [metricMatrix_eval w e hz u v]
  have h : star u ⬝ᵥ (metricMatrix w e z *ᵥ v) = star (L u) ⬝ᵥ L v := hL u v
  rw [h, dotProduct_comm]
  rfl

/-- A single complex-linear change of coordinates turns the Kähler form
into twice the imaginary part of the standard Hermitian product and all
infinitesimal actions into diagonal matrices with purely imaginary entries.
The real weights are continuous linear functionals of the parameter. -/
theorem IsPositiveForm.exists_diagonal_moment_coordinates (hw : IsPositiveForm w)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (A : H →L[ℝ] (V →L[ℂ] V))
    (hc : ∀ ξ η v, A ξ (A η v) = A η (A ξ v))
    (hs : ∀ ξ u v, w.val e z ![A ξ u,v] + w.val e z ![u,A ξ v] = 0) :
    ∃ (S : V ≃L[ℂ] V) (β : Fin n → H →L[ℝ] ℝ),
      (∀ v ξ i, S (A ξ v) i = I * (β i ξ : ℂ) * S v i) ∧
      ∀ u v, w.val e z ![u,v] = 2 * (star (S u) ⬝ᵥ S v).im := by
  classical
  obtain ⟨L,hL⟩ := metric_coordinates hw e hz
  have hskew (ξ : H) (u v : V) : ⟪L (A ξ u),L v⟫_ℂ = -⟪L u,L (A ξ v)⟫_ℂ := by
    have h₁ := hs ξ u (I • v)
    have h₂ := hs ξ u v
    rw [hL,hL,map_smul,map_smul,map_smul,inner_smul_right,inner_smul_right,
      I_mul_im,I_mul_im] at h₁
    rw [hL,hL] at h₂
    apply Complex.ext
    · rw [neg_re]
      linarith only [h₁]
    · rw [neg_im]
      linarith only [h₂]
  let B : H → E →ₗ[ℂ] E := fun ξ ↦
    (-I) • (L.toLinearEquiv.toLinearMap.comp
      ((A ξ).toLinearMap.comp L.symm.toLinearEquiv.toLinearMap))
  have hB (ξ) (v) : B ξ (L v) = (-I) • L (A ξ v) := by
    change (-I) • L (A ξ (L.symm (L v))) = _
    rw [L.symm_apply_apply]
  have hsym (ξ) : (B ξ).IsSymmetric := by
    intro u v
    obtain ⟨u,rfl⟩ := L.surjective u
    obtain ⟨v,rfl⟩ := L.surjective v
    rw [hB,hB,inner_smul_left,inner_smul_right,map_neg,conj_I,hskew,neg_neg,mul_neg,neg_mul]
  have hcomm (ξ η) (v) : B ξ (B η v) = B η (B ξ v) := by
    obtain ⟨u,rfl⟩ := L.surjective v
    rw [hB,hB,map_smul,map_smul,hB,hB,hc]
  obtain ⟨b,hb⟩ := common_eigenbasis (m := n) finrank_euclideanSpace_fin B hsym hcomm
  let S : V ≃L[ℂ] V := (L.trans b.repr.toContinuousLinearEquiv).trans (EuclideanSpace.equiv _ _)
  have hS (v) (i) : S v i = ⟪b i,L v⟫_ℂ := b.repr_apply_apply (L v) i
  let β : Fin n → H →L[ℝ] ℝ := fun i ↦
    Complex.imCLM.comp ((ContinuousLinearMap.proj i).comp
      ((S.restrictScalars ℝ).toContinuousLinearMap.comp
        (((ContinuousLinearMap.apply ℂ V (L.symm (b i))).restrictScalars ℝ).comp A)))
  refine ⟨S,β,?_,?_⟩
  · intro v ξ i
    obtain ⟨c,hc'⟩ := hb i ξ
    have h (u : V) : S (A ξ u) i = I * (c : ℂ) * S u i := by
      have hu : L (A ξ u) = I • B ξ (L u) := by
        rw [hB,smul_smul,mul_neg,I_mul_I,neg_neg,one_smul]
      rw [hS,hS,hu,inner_smul_right,← hsym ξ,hc',inner_smul_left,conj_ofReal,mul_assoc]
    have he : β i ξ = c := by
      change (S (A ξ (L.symm (b i))) i).im = c
      rw [h,hS,L.apply_symm_apply,b.inner_eq_ite,ite_eq_left rfl,mul_one,I_mul_im,ofReal_re]
    rw [he,h]
  · intro u v
    rw [hL, ← b.repr.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm]
    rfl

private theorem diagonal_moment (a : Fin n → ℝ) (v : V) :
    -(2 * (star (fun i ↦ I * (a i : ℂ) * v i) ⬝ᵥ v).im) / 2 = ∑ i, ‖v i‖ ^ 2 * a i := by
  rw [show ∀ x : ℝ, -(2 * x) / 2 = -x from fun x ↦ by ring,
    dotProduct, Complex.im_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.star_apply, Complex.star_def, map_mul, conj_I, conj_ofReal]
  rw [mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, mul_assoc, ← Complex.ofReal_mul,
    neg_mul, neg_im, I_mul_im, ofReal_re, neg_neg, mul_comm]

private theorem split_coordinates (β : Fin n → H →L[ℝ] ℝ)
    (S : V ≃L[ℂ] V) (A : H →L[ℝ] (V →L[ℂ] V))
    (hA : ∀ v ξ i, S (A ξ v) i = I * (β i ξ : ℂ) * S v i) :
    ∃ k d : ℕ, ∃ (T : V ≃L[ℝ] ((Fin k → ℂ) × (Fin d → ℂ))) (α : Fin d → H →L[ℝ] ℝ),
      (∀ v ξ, ∑ i, ‖S v i‖ ^ 2 * β i ξ = ∑ i, ‖(T v).2 i‖ ^ 2 * α i ξ) ∧
      (∀ v, (T v).2 = 0 ↔ ∀ ξ, A ξ v = 0) := by
  classical
  let p := fun i ↦ β i = 0
  let Z := {i : Fin n // p i}
  let N := {i : Fin n // ¬p i}
  let P : V ≃ₗ[ℝ] ((Z → ℂ) × (N → ℂ)) := {
    toEquiv := Equiv.piEquivPiSubtypeProd p (fun _ ↦ ℂ)
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  let e := (Fintype.equivFin N).symm
  let T := ((S.restrictScalars ℝ).trans P.toContinuousLinearEquiv).trans
    ((ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Z ↦ ℂ) (Fintype.equivFin Z).symm).symm.prodCongr
      (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : N ↦ ℂ) e).symm)
  have hT (v : V) (i) : (T v).2 i = S v (e i).val := rfl
  refine ⟨_,_,T,fun i ↦ β (e i).val,?_,?_⟩
  · intro v ξ
    rw [← Fintype.sum_subtype_add_sum_subtype p]
    have h0 (i : Z) : ‖S v i.val‖ ^ 2 * β i.val ξ = 0 := by
      rw [show β i.val = 0 from i.property]
      exact mul_zero _
    rw [Finset.sum_eq_zero (fun i _ ↦ h0 i),zero_add]
    exact (e.sum_comp (fun i : N ↦ ‖S v i.val‖ ^ 2 * β i.val ξ)).symm
  · intro v
    constructor
    · intro hv ξ
      apply S.injective
      ext i
      rw [map_zero, Pi.zero_apply, hA]
      by_cases hi : p i
      · rw [show β i = 0 from hi]
        simp only [_root_.zero_apply, ofReal_zero, mul_zero, zero_mul]
      obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
      have he := hT v j
      rw [hv,hj] at he
      rw [show S v i = 0 from he.symm, mul_zero]
    · intro hv
      funext i
      rw [Pi.zero_apply,hT]
      by_contra hne
      apply (e i).property
      ext ξ
      have h := hA v ξ (e i).val
      rw [hv,map_zero,Pi.zero_apply] at h
      exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp
        ((mul_eq_zero.mp h.symm).resolve_right hne)).resolve_left I_ne_zero)

/-- Simultaneous weight coordinates for a commuting infinitesimal unitary
action at a point. The first factor is exactly the common fixed subspace.
With the chart convention ω(u,v) = 2 Im h(u,v), the weight of the
operator iλ on a unitary line contributes λ times the squared norm. -/
theorem IsPositiveForm.exists_moment_weights (hw : IsPositiveForm w)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (A : H →L[ℝ] (V →L[ℂ] V))
    (hc : ∀ ξ η v, A ξ (A η v) = A η (A ξ v))
    (hs : ∀ ξ u v, w.val e z ![A ξ u,v] + w.val e z ![u,A ξ v] = 0) :
    ∃ k d : ℕ, ∃ (T : V ≃L[ℝ] ((Fin k → ℂ) × (Fin d → ℂ))) (α : Fin d → H →L[ℝ] ℝ),
      (∀ v ξ, -w.val e z ![A ξ v,v] / 2 = ∑ i, ‖(T v).2 i‖ ^ 2 * α i ξ) ∧
      (∀ v, (T v).2 = 0 ↔ ∀ ξ, A ξ v = 0) := by
  obtain ⟨S,β,hA,hS⟩ := hw.exists_diagonal_moment_coordinates e hz A hc hs
  obtain ⟨k,d,T,α,he,h0⟩ := split_coordinates β S A hA
  refine ⟨k,d,T,α,fun v ξ ↦ ?_,h0⟩
  rw [hS, show S (A ξ v) = _ from funext (hA v ξ)]
  exact (diagonal_moment (fun i ↦ β i ξ) (S v)).trans (he v ξ)

end LeanGeometry.Kahler
