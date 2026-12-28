module

public import LeanGeometry.Bridges.Kahler.PrimitiveSlice
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import LeanGeometry.Bridges.Kahler.LeviCoordinates
import LeanGeometry.Bridges.Kahler.WeakLeviIBP
import Mathlib.Tactic.Linarith

/-! # Equality of pullbacks of the limiting tensor

Two holomorphic maps on the same parameter domain with the same
limiting potential induce the same tensor almost everywhere. They
may have different ranks. In a product chart this allows comparison
with the map obtained by fixing the vertical coordinates.
-/

public section
namespace LeanGeometry.Kahler

open Filter MeasureTheory TopologicalSpace Set KAWA Matrix Complex
open scoped Distributions Topology Manifold ContDiff ComplexOrder

variable {m n : ℕ}
local notation "W" => (Fin m → ℂ)
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin m)
local notation "q" => euclideanModelEquiv m
local notation "Mat" => Matrix (Fin m) (Fin m) ℂ

private theorem ae_eq_of_test {D : Opens E} {f g : E → ℝ}
    (hf : LocallyIntegrableOn f D volume) (hg : LocallyIntegrableOn g D volume)
    (h : ∀ η : 𝓓(D, ℝ), (∫ x, η x * f x) = ∫ x, η x * g x) :
    f =ᵐ[volume.restrict D] g := by
  have hz := D.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hf.sub hg)
    fun η hη hc hs ↦ by
      let φ : 𝓓(D, ℝ) := ⟨η,hη,hc,hs⟩
      have hi : Integrable (fun x ↦ η x • f x) := φ.integrable_smul hf
      have hj : Integrable (fun x ↦ η x • g x) := φ.integrable_smul hg
      simp only [Pi.sub_apply, smul_sub]
      rw [integral_sub hi hj, sub_eq_zero]
      exact h φ
  rw [Filter.EventuallyEq, ae_restrict_iff' D.isOpen.measurableSet]
  filter_upwards [hz] with x hx hxD
  exact sub_eq_zero.mp (hx hxD)

private theorem ae_eq_matrix {D : Opens E} {A B : E → Mat}
    (hA : ∀ x ∈ D, (A x).IsHermitian) (hB : ∀ x ∈ D, (B x).IsHermitian)
    (h : ∀ v : W, ∀ᵐ x ∂volume.restrict D,
      2 * (star v ⬝ᵥ (A x *ᵥ v)).re = 2 * (star v ⬝ᵥ (B x *ᵥ v)).re) :
    A =ᵐ[volume.restrict D] B := by
  let C := A - B
  have hz (v : W) : ∀ᵐ x ∂volume.restrict D, (star v ⬝ᵥ (C x *ᵥ v)).re = 0 := by
    filter_upwards [h v] with x hx
    rw [show C x = A x - B x from rfl,sub_mulVec,dotProduct_sub,sub_re]
    linarith
  have hr (u v : W) : ∀ᵐ x ∂volume.restrict D, (star u ⬝ᵥ (C x *ᵥ v)).re = 0 := by
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet, hz u,hz v,hz (u + v)] with x hx hu hv huv
    have hc : (C x).IsHermitian := (hA x hx).sub (hB x hx)
    rw [star_add, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      ← star_hermitian_pairing hc u v, Complex.star_def, add_re, add_re, add_re, conj_re] at huv
    linarith
  have he (i j : Fin m) : ∀ᵐ x ∂volume.restrict D, C x i j = 0 := by
    let u : W := Pi.single i 1
    let v : W := Pi.single j 1
    filter_upwards [hr u v, hr u (I • v)] with x h₁ h₂
    rw [mulVec_smul,dotProduct_smul,smul_eq_mul,I_mul_re,neg_eq_zero] at h₂
    simp only [u,v,Pi.star_single,star_one,single_dotProduct,one_mul,mulVec_single_one,
      Matrix.col_apply] at h₁ h₂
    exact Complex.ext h₁ h₂
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (he i)] with x hx
  exact sub_eq_zero.mp (show C x = 0 from Matrix.ext fun i j ↦ hx i j)

/-- Whenever the potential of a weak Hermitian matrix is twice
continuously differentiable, its ordinary Levi matrix realizes that
same field almost everywhere in coordinates. -/
theorem ae_eq_leviMatrix_of_test {D : Opens E} {A : E → Mat} {g : W → ℝ}
    (hA : ∀ x ∈ D, (A x).IsHermitian)
    (hg : ∀ x ∈ D, ContDiffAt ℝ 2 g ((euclideanModelEquiv m).symm x))
    (hw : ∀ v : W, let L := fun x ↦ 2 * (star v ⬝ᵥ (A x *ᵥ v)).re
      LocallyIntegrableOn L D volume ∧ ∀ φ : 𝓓(D, ℝ),
        (∫ x, weakLevi φ (q v) x * g ((euclideanModelEquiv m).symm x)) = ∫ x, φ x * L x) :
    A =ᵐ[volume.restrict D] fun x ↦
      leviMatrix (fderiv ℝ (fderiv ℝ g) ((euclideanModelEquiv m).symm x)) := by
  let f := g ∘ (euclideanModelEquiv m).symm
  have hf : ContDiffOn ℝ 2 f D := fun x hx ↦
    ((hg x hx).comp x (euclideanModelEquiv m).symm.contDiff.contDiffAt).contDiffWithinAt
  refine ae_eq_matrix hA (fun x hx ↦ isHermitian_leviMatrix (hg x hx)) fun v ↦ ?_
  have hi : LocallyIntegrableOn (weakLevi f (q v)) D volume :=
    (continuousOn_weakLevi hf (q v)).locallyIntegrableOn D.isOpen.measurableSet
  have he := ae_eq_of_test (hw v).1 hi fun η ↦
    ((hw v).2 η).symm.trans (integral_weakLevi_eq hf (q v) η)
  filter_upwards [he,ae_restrict_mem D.isOpen.measurableSet] with x hx hxD
  refine hx.trans ?_
  have h := weakLevi_coordinates (hg x hxD) v
  rw [ContinuousLinearEquiv.apply_symm_apply,localDDC,extDeriv_dC_apply_I (hg x hxD)] at h
  exact h

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

/-- Two holomorphic slices inducing the same limiting scalar potential
have almost everywhere equal pullbacks of the pointwise tensor. -/
theorem ae_eq_pullbacks_of_eqOn (w : ↥(closedForms n X)) (Φ : Flow ℝ X)
    {a : ℝ} (ha : 0 < a) {U : ℝ → X → ℝ} {g : X → ℝ}
    (hU : TendstoLocallyUniformly U g atTop)
    (hd : ∀ (s : ℝ) (e : Chart n X) z, z ∈ e.val.target →
      ContDiffAt ℝ 2 (U s ∘ e.val.symm) z ∧ ∀ u v,
        Real.exp (-2 * a * s) * pullbackPairing w (Φ s) e z u v =
          Real.exp (-2 * a * s) * w.val e z ![u,v] + localDDC (U s ∘ e.val.symm) z ![u,v])
    (hm : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : V,
      let H (t : ℝ) := Real.exp (-2 * a * t) * pullbackPairing w (Φ t) e z v (I • v)
      Antitone H ∧ ∀ t, 0 ≤ H t)
    (D : Opens E) (e r : Chart n X) (P R : W → V)
    (hP : ∀ y ∈ D, P ((euclideanModelEquiv m).symm y) ∈ e.val.target ∧
      ContDiffAt ℂ 2 P ((euclideanModelEquiv m).symm y))
    (hR : ∀ y ∈ D, R ((euclideanModelEquiv m).symm y) ∈ r.val.target ∧
      ContDiffAt ℂ 2 R ((euclideanModelEquiv m).symm y))
    (heq : ∀ y ∈ D, g (e.val.symm (P ((euclideanModelEquiv m).symm y))) =
      g (r.val.symm (R ((euclideanModelEquiv m).symm y)))) :
    let A e z := limUnder atTop (rescaledMetricMatrix w Φ a e z)
    let T (e : Chart n X) (P : W → V) (y : E) :=
      let z := (euclideanModelEquiv m).symm y
      let J := LinearMap.toMatrix' (fderiv ℂ P z).toLinearMap
      Jᴴ * A e (P z) * J
    T e P =ᵐ[volume.restrict D] T r R := by
  intro A T
  have hh (e : Chart n X) (P : W → V) (y : E)
      (hy : P ((euclideanModelEquiv m).symm y) ∈ e.val.target) : (T e P y).IsHermitian :=
    isHermitian_conjTranspose_mul_mul _
      (tendsto_rescaledMetricMatrix w Φ a e hy (hm e _ hy)).2.1.isHermitian
  have hL (e : Chart n X) (P : W → V) (v : W) (y : E) :
      let z := (euclideanModelEquiv m).symm y
      let u := fderiv ℂ P z v
      2 * (star v ⬝ᵥ (T e P y *ᵥ v)).re = 2 * (star u ⬝ᵥ (A e (P z) *ᵥ u)).re := by
    intro z u
    let J := LinearMap.toMatrix' (fderiv ℂ P z).toLinearMap
    have hJ : J *ᵥ v = u := LinearMap.toMatrix'_mulVec _ v
    change 2 * (star v ⬝ᵥ ((Jᴴ * A e (P z) * J) *ᵥ v)).re = _
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (star v) Jᴴ, ← star_mulVec, hJ]
  refine ae_eq_matrix (fun y hy ↦ hh e P y (hP y hy).1)
    (fun y hy ↦ hh r R y (hR y hy).1) fun v ↦ ?_
  obtain ⟨hi,hp⟩ := weakLevi_limit_comp_holomorphic w Φ ha hU e
    (fun s ↦ hd s e) (hm e) D P hP v
  obtain ⟨hj,hr⟩ := weakLevi_limit_comp_holomorphic w Φ ha hU r
    (fun s ↦ hd s r) (hm r) D R hR v
  have ht := ae_eq_of_test hi hj fun η ↦ by
    rw [← hp η,← hr η]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    by_cases hy : y ∈ D
    · rw [heq y hy]
    rw [weakLevi_test_zero_of_notMem η _ hy,zero_mul,zero_mul]
  filter_upwards [ht] with y hy
  exact (hL e P v y).trans (hy.trans (hL r R v y).symm)

end LeanGeometry.Kahler
