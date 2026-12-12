module

public import LeanGeometry.GMT.QValued.DLSComplexPlanar

/-! # Intrinsic Sobolev scaling under translations and dilations

Weak test identities and least coordinate bounds transform under a
positive dilation in every dimension. This gives the exact energy
scaling, which is invariant in dimension two.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff Topology

variable {m Q : ℕ} {r : ℝ} {E : Type*} [NormedAddCommGroup E]

/-- Recenter at c and divide by the positive scale r. -/
@[expose] def dlsZoom (c : Source m) (hr : 0 < r) : Source m ≃ₜ Source m :=
  (Homeomorph.addRight (-c)).trans (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne'))

theorem dlsZoom_apply (c : Source m) (hr : 0 < r) (x : Source m) :
    dlsZoom c hr x = r⁻¹ • (x - c) := rfl

theorem dlsZoom_symm (c : Source m) (hr : 0 < r) (x : Source m) :
    (dlsZoom c hr).symm x = c + r • x := by
  apply (dlsZoom c hr).injective
  rw [Homeomorph.apply_symm_apply,dlsZoom_apply,add_sub_cancel_left,inv_smul_smul₀ hr.ne']

theorem dlsZoom_dist (c : Source m) (hr : 0 < r) (x y : Source m) :
    dist (dlsZoom c hr x) (dlsZoom c hr y) = dist x y / r := by
  rw [dlsZoom_apply,dlsZoom_apply,dist_eq_norm,← smul_sub,sub_sub_sub_cancel_right,norm_smul,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),← dist_eq_norm,div_eq_inv_mul]

theorem dlsZoom_preimage_ball (c : Source m) (hr : 0 < r) (x : Source m) (s : ℝ) :
    dlsZoom c hr ⁻¹' ball (dlsZoom c hr x) (s/r) = ball x s := by
  ext y
  rw [mem_preimage,mem_ball,dlsZoom_dist,mem_ball,div_lt_div_iff_of_pos_right hr]

theorem dlsZoom_preimage_unit (c : Source m) (hr : 0 < r) :
    dlsZoom c hr ⁻¹' ball (0:Source m) 1 = ball c r := by
  simpa only [show dlsZoom c hr c = 0 by rw [dlsZoom_apply,sub_self,smul_zero],div_self hr.ne']
    using dlsZoom_preimage_ball c hr c r

theorem dlsZoom_measure (c : Source m) (hr : 0 < r) (U : Set (Source m)) :
    (volume.restrict (dlsZoom c hr ⁻¹' U)).map (dlsZoom c hr) =
      ENNReal.ofReal (r^m) • volume.restrict U := by
  have he : ⇑(dlsZoom c hr) = (fun y => r⁻¹ • y) ∘ (fun x => x + -c) := rfl
  rw [← (dlsZoom c hr).measurableEmbedding.restrict_map,he,← Measure.map_map (by fun_prop)
    (by fun_prop),(measurePreserving_add_right volume (-c)).map_eq,
    Measure.map_addHaar_smul volume (inv_ne_zero hr.ne'),inv_pow,inv_inv,
    abs_of_pos (by positivity),Measure.restrict_smul]
  simp [Source]

theorem dlsZoom_quasiMeasurePreserving (c : Source m) (hr : 0 < r) (U : Set (Source m)) :
    QuasiMeasurePreserving (dlsZoom c hr) (volume.restrict (dlsZoom c hr ⁻¹' U))
      (volume.restrict U) := by
  refine ⟨(dlsZoom c hr).measurable.aemeasurable,?_⟩
  rw [dlsZoom_measure]
  intro s hs
  rw [smul_apply,hs,smul_zero]

theorem dlsZoom_integral (c : Source m) (hr : 0 < r) (U : Set (Source m)) (g : Source m → ℝ) :
    (∫ y in dlsZoom c hr ⁻¹' U, g y) =
      r^m * ∫ x in U, g ((dlsZoom c hr).symm x) := by
  have h := (dlsZoom c hr).measurableEmbedding.integral_map
    (μ := volume.restrict (dlsZoom c hr ⁻¹' U)) (fun x => g ((dlsZoom c hr).symm x))
  rw [dlsZoom_measure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),smul_eq_mul] at h
  simpa only [Homeomorph.symm_apply_apply] using h.symm

theorem dlsZoom_memLp {U : Set (Source m)} {p : ℝ≥0∞} {g : Source m → ℝ}
    (hg : MemLp g p (volume.restrict U)) (c : Source m) (hr : 0 < r) :
    MemLp (g ∘ dlsZoom c hr) p (volume.restrict (dlsZoom c hr ⁻¹' U)) := by
  apply MemLp.comp_of_map (hf := (dlsZoom c hr).measurable.aemeasurable)
  rw [dlsZoom_measure]
  exact hg.smul_measure ENNReal.ofReal_ne_top

variable {U : Set (Source m)} {p : ℝ≥0∞} {f : Source m → Sym E Q} {b : Fin m → Source m → ℝ}

theorem IsWeakPartial.zoom {u v : Source m → ℝ} {j : Fin m}
    (h : IsWeakPartial U u v j) (c : Source m) (hr : 0 < r) :
    IsWeakPartial (dlsZoom c hr ⁻¹' U) (u ∘ dlsZoom c hr)
      (fun y => r⁻¹ * v (dlsZoom c hr y)) j := by
  intro φ hφ hs ht
  let e := dlsZoom c hr
  have he : ContDiff ℝ ∞ e.symm := by
    change ContDiff ℝ ∞ (fun x => (dlsZoom c hr).symm x)
    simp only [dlsZoom_symm]
    fun_prop
  have hm : tsupport (φ ∘ e.symm) ⊆ U := by
    refine (tsupport_comp_subset_preimage _ e.symm.continuous).trans ?_
    intro x hx
    have h' : e (e.symm x) ∈ U := ht hx
    rwa [e.apply_symm_apply] at h'
  have hi := h _ (hφ.comp he) (hs.comp_homeomorph e.symm) hm
  have hd (x y : Source m) :
      fderiv ℝ (φ ∘ e.symm) x y = r * fderiv ℝ φ (e.symm x) y := by
    have ht' : HasFDerivAt e.symm (r • ContinuousLinearMap.id ℝ (Source m)) x := by
      change HasFDerivAt (fun z => (dlsZoom c hr).symm z) _ x
      simp only [dlsZoom_symm]
      exact ((hasFDerivAt_id (𝕜:=ℝ) x).const_smul r).const_add c
    rw [(((hφ.differentiable (by simp)) _).hasFDerivAt.comp _ ht').fderiv]
    simp
  rw [dlsZoom_integral,dlsZoom_integral]
  simp only [Function.comp_apply,Homeomorph.apply_symm_apply, mul_assoc,integral_const_mul]
  simp only [hd,Function.comp_apply,mul_left_comm (u _) r,integral_const_mul] at hi
  change r^m * (r⁻¹ * ∫ x in U, v x * φ (e.symm x)) = -(r^m * ∫ x in U,
    u x * fderiv ℝ φ (e.symm x) (EuclideanSpace.single j 1))
  rw [hi]
  field_simp


theorem IsSobolevBound.zoom (hb : IsSobolevBound U p f b) (c : Source m) (hr : 0 < r) :
    IsSobolevBound (dlsZoom c hr ⁻¹' U) p (f ∘ dlsZoom c hr)
      (fun j y => r⁻¹ * b j (dlsZoom c hr y)) := by
  have he := dlsZoom_quasiMeasurePreserving c hr U
  constructor
  · intro j
    refine ⟨(dlsZoom_memLp (hb.1 j).1 c hr).const_mul _,?_⟩
    filter_upwards [he.ae (hb.1 j).2] with y hy
    exact mul_nonneg (inv_pos.mpr hr).le hy
  · intro T
    refine ⟨dlsZoom_memLp (hb.2 T).1 c hr,?_⟩
    intro j
    obtain ⟨v,hv,hd,hle⟩ := (hb.2 T).2 j
    refine ⟨_,(dlsZoom_memLp hv c hr).const_mul _,hd.zoom c hr,?_⟩
    filter_upwards [he.ae hle] with y hy
    simp only [Function.comp_apply,abs_mul,abs_of_pos (inv_pos.mpr hr)]
    exact mul_le_mul_of_nonneg_left hy (inv_pos.mpr hr).le

theorem IsLeastSobolevBound.zoom (hb : IsLeastSobolevBound U p f b) (c : Source m) (hr : 0 < r) :
    IsLeastSobolevBound (dlsZoom c hr ⁻¹' U) p (f ∘ dlsZoom c hr)
      (fun j y => r⁻¹ * b j (dlsZoom c hr y)) := by
  refine ⟨hb.1.zoom c hr,?_⟩
  intro a ha j
  have hrev : dlsZoom (-(r⁻¹ • c)) (inv_pos.mpr hr) = (dlsZoom c hr).symm := by
    ext x
    rw [dlsZoom_apply,dlsZoom_symm,inv_inv,sub_neg_eq_add,smul_add,
      smul_inv_smul₀ hr.ne',add_comm]
  have he := ha.zoom (-(r⁻¹ • c)) (inv_pos.mpr hr)
  rw [hrev,inv_inv,← preimage_comp] at he
  simp only [Function.comp_def, Homeomorph.apply_symm_apply,preimage_id'] at he
  have hle := (dlsZoom_quasiMeasurePreserving c hr U).ae (hb.2 _ he j)
  filter_upwards [hle] with y hy
  simp only [Homeomorph.symm_apply_apply] at hy
  exact (inv_mul_le_iff₀ hr).mpr hy

theorem HasDirichletEnergy.zoom {D : ℝ} (hf : HasDirichletEnergy U f D)
    (c : Source m) (hr : 0 < r) :
    HasDirichletEnergy (dlsZoom c hr ⁻¹' U) (f ∘ dlsZoom c hr) (r^m * (r⁻¹^2 * D)) := by
  obtain ⟨h,b,hb,rfl⟩ := hf
  have he := hb.zoom c hr
  refine ⟨⟨h.1,h.2.1.comp_quasiMeasurePreserving (dlsZoom_quasiMeasurePreserving c hr U),
    _,he.1⟩,_,he,?_⟩
  rw [dlsZoom_integral]
  simp only [Homeomorph.apply_symm_apply,mul_pow,← Finset.mul_sum,integral_const_mul]

/-- In two dimensions translation and a positive dilation preserve the energy. -/
theorem HasDirichletEnergy.zoom_disk {F : Source 2 → Sym E Q} {D : ℝ}
    (hf : HasDirichletEnergy (ball (0:Source 2) 1) F D) (c : Source 2) (hr : 0 < r) :
    HasDirichletEnergy (ball c r) (F ∘ dlsZoom c hr) D := by
  have h := hf.zoom c hr
  rwa [dlsZoom_preimage_unit,inv_pow,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul] at h

end LeanGeometry.QValued
