module

public import LeanGeometry.GMT.QValued.DLSComplexPower
public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! # Integration under all sheets of the power map

For DLS Lemma 3.12, (3.24)–(3.26), the punctured disk is partitioned
by the inverse branches of z ↦ z^Q. On each sector the forward polynomial
map is smooth and injective, including at the chosen angular cut. Its
real Jacobian is the squared modulus of its complex derivative.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric
open scoped Function

local notation "𝔻" => (ball (0:ℂ) 1)

variable {Q : ℕ}

/-- The principal branch followed by the prescribed root of unity. -/
@[expose] def dlsRootBranch (i : Fin Q) (x : ℂ) : ℂ :=
  dlsRootOrbit (x ^ (Q⁻¹ : ℂ)) i

theorem dlsRootBranch_pow (i : Fin Q) (x : ℂ) : (dlsRootBranch i x)^Q = x := by
  rw [dlsRootBranch,dlsRootOrbit_pow,Complex.cpow_nat_inv_pow x (Nat.zero_lt_of_lt i.isLt).ne']

theorem dlsRootBranch_measurable (i : Fin Q) : Measurable (dlsRootBranch i) := by
  unfold dlsRootBranch dlsRootOrbit
  fun_prop

theorem dlsRootBranch_injective {x : ℂ} (hx : x ≠ 0) :
    Function.Injective (fun i : Fin Q => dlsRootBranch i x) := by
  intro i j h
  have he : x ^ (Q⁻¹ : ℂ) ≠ 0 := by
    intro h₀
    have hQ := (Nat.zero_lt_of_lt i.isLt).ne'
    have h' := Complex.cpow_nat_inv_pow x hQ
    rw [h₀,zero_pow hQ] at h'
    exact hx h'.symm
  exact dlsRootOrbit_injective he h

theorem dlsRootBranch_mem_disk (i : Fin Q) {x : ℂ} (hx : x ∈ 𝔻) : dlsRootBranch i x ∈ 𝔻 := by
  rw [mem_ball,dist_zero_right] at hx ⊢
  rw [← pow_lt_one_iff_of_nonneg (norm_nonneg _) (Nat.zero_lt_of_lt i.isLt).ne',
    ← norm_pow,dlsRootBranch_pow]
  exact hx

/-- A measurable sector with one determination of the Q-th root. -/
@[expose] def dlsRootSector (i : Fin Q) : Set ℂ :=
  (𝔻 \ {0}) ∩ {z | dlsRootBranch i (z^Q) = z}

theorem dlsRootSector_measurable (i : Fin Q) : MeasurableSet (dlsRootSector i) :=
  (measurableSet_ball.diff (measurableSet_singleton _)).inter
    (measurableSet_eq_fun ((dlsRootBranch_measurable i).comp (by fun_prop)) measurable_id)

theorem dlsRootSector_disjoint : Pairwise (Disjoint on (dlsRootSector (Q := Q))) := by
  intro i j hij
  apply disjoint_left.mpr
  intro z hi hj
  have hz : z ≠ 0 := hi.1.2
  exact hij (dlsRootBranch_injective (pow_ne_zero Q hz) (hi.2.trans hj.2.symm))

theorem dlsRootSector_union (hQ : 0 < Q) :
    (⋃ i : Fin Q, dlsRootSector i) = 𝔻 \ {0} := by
  ext z
  constructor
  · intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact hi.1
  · intro h
    have hz : z ∈ Polynomial.nthRoots Q (z^Q) := (Polynomial.mem_nthRoots hQ).mpr rfl
    have hr := dlsRootOrbit_nthRoots (Q := Q) ((z^Q) ^ (Q⁻¹ : ℂ))
    rw [Complex.cpow_nat_inv_pow _ hQ.ne'] at hr
    rw [← hr,Multiset.mem_coe,List.mem_ofFn] at hz
    obtain ⟨i,hi⟩ := hz
    exact mem_iUnion.mpr ⟨i,h,hi⟩

theorem dlsRootSector_injOn (i : Fin Q) : InjOn (fun z : ℂ => z^Q) (dlsRootSector i) := by
  intro z hz w hw he
  exact hz.2.symm.trans ((congrArg (dlsRootBranch i) he).trans hw.2)

theorem dlsRootSector_image (i : Fin Q) :
    (fun z : ℂ => z^Q) '' dlsRootSector i = 𝔻 \ {0} := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    have h := hz.1.1
    refine ⟨?_,pow_ne_zero Q (show z ≠ 0 from hz.1.2)⟩
    rw [mem_ball,dist_zero_right] at h ⊢
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) h (Nat.zero_lt_of_lt i.isLt).ne'
  · intro hx
    have hn : dlsRootBranch i x ≠ 0 := by
      intro h
      have h' := dlsRootBranch_pow i x
      rw [h,zero_pow (Nat.zero_lt_of_lt i.isLt).ne'] at h'
      exact hx.2 h'.symm
    refine ⟨dlsRootBranch i x,⟨⟨dlsRootBranch_mem_disk i hx.1,hn⟩,?_⟩,dlsRootBranch_pow i x⟩
    exact congrArg (dlsRootBranch i) (dlsRootBranch_pow i x)

/-- Real differential of the complex power map. -/
@[expose] def dlsPowerDifferential (Q : ℕ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.toSpanSingleton ℂ ((Q:ℂ) * z^(Q-1))).restrictScalars ℝ

theorem dlsPower_hasFDerivAt (Q : ℕ) (z : ℂ) :
    HasFDerivAt (fun w : ℂ => w^Q) (dlsPowerDifferential Q z) z :=
  (hasDerivAt_pow Q z).hasFDerivAt.restrictScalars ℝ

theorem dlsPowerDifferential_det (Q : ℕ) (z : ℂ) :
    (dlsPowerDifferential Q z).det = ‖(Q:ℂ) * z^(Q-1)‖^2 := by
  simp [dlsPowerDifferential, ContinuousLinearMap.det, LinearMap.det_restrictScalars,
    Algebra.norm_complex_eq, Complex.normSq_eq_norm_sq]



theorem dls_disk_restrict_ne :
    volume.restrict (𝔻 \ {0}) = volume.restrict 𝔻 := by
  apply Measure.restrict_congr_set
  filter_upwards [show ∀ᵐ x : ℂ, x ≠ 0 by simp [ae_iff]] with x hx
  simp [hx]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A single inverse branch, with the inverse Jacobian included. -/
theorem dlsRootBranch_integral {g : ℂ → E} (hg : IntegrableOn g 𝔻) (i : Fin Q) :
    let G := fun x => (‖(Q:ℂ) * dlsRootBranch i x ^ (Q-1)‖^2)⁻¹ • g (dlsRootBranch i x)
    IntegrableOn G 𝔻 ∧ (∫ x in 𝔻, G x) = ∫ z in dlsRootSector i, g z := by
  intro G
  have hd (z : ℂ) (_ : z ∈ dlsRootSector i) :=
    (dlsPower_hasFDerivAt Q z).hasFDerivWithinAt (s := dlsRootSector i)
  have hS := dlsRootSector_measurable i
  have hinj := dlsRootSector_injOn i
  have h₁ := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS hd hinj G
  have h₂ := integral_image_eq_integral_abs_det_fderiv_smul volume hS hd hinj G
  rw [dlsRootSector_image] at h₁ h₂
  have he : EqOn (fun z => |(dlsPowerDifferential Q z).det| • G (z^Q)) g
      (dlsRootSector i) := by
    intro z hz
    have hQ : (Q:ℂ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne'
    have hd' := norm_pos_iff.mpr (mul_ne_zero hQ (pow_ne_zero (Q-1) (show z ≠ 0 from hz.1.2)))
    have hp : 0 < ‖(Q:ℂ) * z^(Q-1)‖^2 := by positivity
    dsimp only [G]
    rw [dlsPowerDifferential_det,abs_of_pos hp,show dlsRootBranch i (z^Q) = z from hz.2,
      smul_inv_smul₀ hp.ne']
  have hsub : dlsRootSector i ⊆ 𝔻 := fun _ h => h.1.1
  unfold IntegrableOn at h₁ ⊢
  rw [dls_disk_restrict_ne] at h₁ h₂
  exact ⟨h₁.mpr ((hg.mono_set hsub).congr_fun he.symm hS), h₂.trans (setIntegral_congr_fun hS he)⟩

/-- Exact area formula on the whole disk, without any boundary regularity
or continuity assumption on the integrable density. -/
theorem dlsRootBranch_integral_sum (hQ : 0 < Q) {g : ℂ → E} (hg : IntegrableOn g 𝔻) :
    (∫ x in 𝔻, ∑ i : Fin Q,
      (‖(Q:ℂ) * dlsRootBranch i x ^ (Q-1)‖^2)⁻¹ • g (dlsRootBranch i x)) = ∫ z in 𝔻, g z := by
  rw [integral_finsetSum _ (fun i _ => (dlsRootBranch_integral hg i).1)]
  refine (Finset.sum_congr rfl (fun i _ => (dlsRootBranch_integral hg i).2)).trans ?_
  rw [← integral_iUnion_fintype dlsRootSector_measurable dlsRootSector_disjoint
    (fun (i : Fin Q) => hg.mono_set (show dlsRootSector i ⊆ 𝔻 from fun _ hi => hi.1.1)),
    dlsRootSector_union hQ,dls_disk_restrict_ne]

end LeanGeometry.QValued
