module

public import LeanGeometry.GMT.QValued.DLSComplexEnergy
public import LeanGeometry.GMT.QValued.DLSWhiteEnergy

/-! # Weak derivatives on the disk and unit ball

The Sobolev condition used for the single-valued map of DLS Lemma 3.12
is expressed via TauCeti weak Fréchet derivatives. Rotating the source
acts on the weak differential by precomposition. In particular the weak
differential of an invariant map is equivariant almost everywhere.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric TauCeti TopologicalSpace
open scoped ContDiff ENNReal

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
  [FiniteDimensional ℝ Y]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Unit ball for the weak derivative API. -/
abbrev dlsUnitBall (X : Type*) [NormedAddCommGroup X] : Opens X := ⟨ball 0 1,isOpen_ball⟩

/-- Square integrability of a map and every column of its weak gradient. -/
@[expose] def DLSBallGradient (f : X → E) (A : X → X →L[ℝ] E) : Prop :=
  MemLp f 2 (volume.restrict (ball (0:X) 1)) ∧
    (∀ v, MemLp (fun z => A z v) 2 (volume.restrict (ball (0:X) 1))) ∧
    HasWeakFDerivOn volume (dlsUnitBall X) f A

theorem dls_ball_measurePreserving (e : Y ≃ₗᵢ[ℝ] X) :
    MeasurePreserving e (volume.restrict (ball (0:Y) 1)) (volume.restrict (ball (0:X) 1)) := by
  simpa only [e.preimage_ball,map_zero] using e.measurePreserving.restrict_preimage
    (measurableSet_ball (x := (0:X)) (ε := 1))

omit [NormedSpace ℝ E] in
theorem dls_ball_locallyIntegrable {f : X → E}
    (hf : MemLp f 2 (volume.restrict (ball (0:X) 1))) :
    LocallyIntegrableOn f (dlsUnitBall X) volume := by
  let : IsFiniteMeasure (volume.restrict (ball (0:X) 1)) :=
    isFiniteMeasure_restrict.mpr (measure_ball_lt_top.ne)
  exact IntegrableOn.locallyIntegrableOn (hf.integrable (by norm_num))

variable {f : X → E} {A : X → X →L[ℝ] E}

theorem DLSBallGradient.isometry (hf : DLSBallGradient f A) (e : Y ≃ₗᵢ[ℝ] X) :
    DLSBallGradient (f ∘ e)
      (fun z => (A (e z)).comp e.toContinuousLinearEquiv.toContinuousLinearMap) := by
  let : CompleteSpace E := hf.2.2.completeSpace
  have hm := dls_ball_measurePreserving e
  have h₁ := hf.1.comp_measurePreserving hm
  have h₂ (v : Y) := (hf.2.1 (e v)).comp_measurePreserving hm
  refine ⟨h₁,h₂,hasWeakFDerivOn_iff.mpr (fun v =>
    (hasWeakLineDerivOn_iff (dls_ball_locallyIntegrable h₁)
      (dls_ball_locallyIntegrable (h₂ v))).mpr ?_)⟩
  intro φ hφ hc hs
  have hd : ContDiff ℝ ∞ (φ ∘ e.symm) := hφ.comp e.symm.contDiff
  have ht : tsupport (φ ∘ e.symm) ⊆ dlsUnitBall X := by
    refine (tsupport_comp_subset_preimage _ e.symm.continuous).trans ?_
    refine (preimage_mono hs).trans ?_
    change e.symm ⁻¹' ball (0:Y) 1 ⊆ ball (0:X) 1
    rw [e.symm.preimage_ball,map_zero]
  have hh := (hasWeakLineDerivOn_iff (dls_ball_locallyIntegrable hf.1)
    (dls_ball_locallyIntegrable (hf.2.1 (e v)))).mp
    (hf.2.2.hasWeakLineDerivOn (e v)) _ hd (hc.comp_homeomorph e.symm.toHomeomorph) ht
  have hme : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  rw [← e.measurePreserving.integral_comp hme,← e.measurePreserving.integral_comp hme
    (fun z => (φ ∘ e.symm) z • A z (e v))] at hh
  have he (y : Y) : lineDeriv ℝ (φ ∘ e.symm) (e y) (e v) = lineDeriv ℝ φ y v := by
    rw [((hd.differentiable (by simp)) _).lineDeriv_eq_fderiv,
      ((hφ.differentiable (by simp)) _).lineDeriv_eq_fderiv,
      (((hφ.differentiable (by simp)) _).hasFDerivAt.comp _ e.symm.hasFDerivAt).fderiv]
    simp
  simpa only [he,Function.comp_apply,e.symm_apply_apply] using hh

theorem DLSBallGradient.clm {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] (hf : DLSBallGradient f A) (L : E →L[ℝ] Z) :
    DLSBallGradient (L ∘ f) (fun z => L.comp (A z)) :=
  ⟨L.lipschitzWith.comp_memLp (map_zero L) hf.1,
    fun v => L.lipschitzWith.comp_memLp (map_zero L) (hf.2.1 v),
    hasWeakFDerivOn_iff.mpr fun v => (hf.2.2.hasWeakLineDerivOn v).clm_comp L⟩



variable {Q : ℕ}

/-- Rotation by the i-th root of unity as a real linear isometry. -/
@[expose] def dlsRootRotation (i : Fin Q) : ℂ ≃ₗᵢ[ℝ] ℂ :=
  let w := Complex.exp (2 * Real.pi * Complex.I / Q) ^ i.val
  let L : ℂ →ₗᵢ[ℝ] ℂ := {
    toLinearMap := LinearMap.mulRight ℝ w
    norm_map' := by
      intro z
      change ‖z * w‖ = ‖z‖
      have he : ‖w‖ = 1 := by
        unfold w
        rw [norm_pow,Complex.norm_exp]
        simp [Complex.div_re]
      rw [norm_mul,he,mul_one] }
  L.toLinearIsometryEquiv rfl

theorem dlsRootRotation_apply (i : Fin Q) (z : ℂ) : dlsRootRotation i z = dlsRootOrbit z i := rfl

theorem dlsRootRotation_differential (i : Fin Q) (z v : ℂ) :
    dlsPowerDifferential Q (dlsRootRotation i z) (dlsRootRotation i v) =
      dlsPowerDifferential Q z v := by
  have h := (dlsPower_hasFDerivAt Q (dlsRootRotation i z)).comp z
    ((dlsRootRotation i).hasFDerivAt)
  have he : (fun w : ℂ => w ^ Q) ∘ dlsRootRotation i = fun w : ℂ => w ^ Q :=
    funext fun w => dlsRootOrbit_pow w i
  rw [he] at h
  exact DFunLike.congr_fun (h.unique (dlsPower_hasFDerivAt Q z)) v

variable {g : ℂ → E} {D : ℂ → ℂ →L[ℝ] E}

/-- Rotational covariance of the full weak differential. -/
theorem DLSBallGradient.power_rotation
    (hg : DLSBallGradient (fun z : ℂ => g (z^Q)) D) (i : Fin Q) :
    ∀ᵐ z ∂volume.restrict (ball (0:ℂ) 1), ∀ v,
      D (dlsRootRotation i z) (dlsRootRotation i v) = D z v := by
  have hh := hg.isometry (dlsRootRotation i)
  have he : (fun z : ℂ => g (z^Q)) ∘ dlsRootRotation i = fun z : ℂ => g (z^Q) :=
    funext fun w => congrArg g (dlsRootOrbit_pow w i)
  rw [he] at hh
  exact (hh.2.2.ae_eq hg.2.2).mono fun _ h v => DFunLike.congr_fun h v

/-- Descend an equivariant differential through any preferred branch. -/
@[expose] def dlsDescend (i : Fin Q) (D : ℂ → ℂ →L[ℝ] E) (x : ℂ) : ℂ →L[ℝ] E :=
  (D (dlsRootBranch i x)).comp (dlsRootDifferential i x)

theorem DLSBallGradient.descend_pullback
    (hg : DLSBallGradient (fun z : ℂ => g (z^Q)) D) (i : Fin Q) :
    ∀ᵐ z ∂volume.restrict (ball (0:ℂ) 1), ∀ v,
      dlsDescend i D (z^Q) (dlsPowerDifferential Q z v) = D z v := by
  have hQ := Nat.zero_lt_of_lt i.isLt
  filter_upwards [ae_all_iff.mpr hg.power_rotation,
    ae_restrict_of_ae (show ∀ᵐ z : ℂ, z ≠ 0 by simp [ae_iff])] with z hz hn
  have hm : dlsRootBranch i (z^Q) ∈ Polynomial.nthRoots Q (z^Q) :=
    (Polynomial.mem_nthRoots hQ).mpr (dlsRootBranch_pow i (z^Q))
  rw [← dlsRootOrbit_nthRoots,Multiset.mem_coe,List.mem_ofFn] at hm
  obtain ⟨j,hj⟩ := hm
  intro v
  have h : dlsRootDifferential i (z^Q) (dlsPowerDifferential Q z v) =
      dlsRootRotation j v := by
    rw [← dlsRootRotation_differential j z v,dlsRootRotation_apply j z,hj]
    let a := (Q:ℂ) * dlsRootBranch i (z^Q) ^ (Q-1)
    have ha : a ≠ 0 := by
      apply mul_ne_zero (by exact_mod_cast hQ.ne')
      apply pow_ne_zero
      intro h₀
      have h' := dlsRootBranch_pow i (z^Q)
      rw [h₀,zero_pow hQ.ne'] at h'
      exact pow_ne_zero Q hn h'.symm
    change dlsRootRotation j v * a * a⁻¹ = dlsRootRotation j v
    rw [mul_inv_cancel_right₀ ha]
  rw [dlsDescend,ContinuousLinearMap.comp_apply,h,← hj]
  exact hz j v

end LeanGeometry.QValued
