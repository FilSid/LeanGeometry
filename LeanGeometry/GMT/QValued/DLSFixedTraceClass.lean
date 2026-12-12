module

public import LeanGeometry.GMT.QValued.DLSFixedTrace

/-! # The fixed-trace equivalence relation

The trace of the difference of two real probes vanishes exactly when their
difference has a representative in W¹,²₀. In particular changing a map on
an interior null set does not change its trace class.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter TauCeti
variable {m Q : ℕ} {E : Type*} [NormedAddCommGroup E]
  {Ω : Opens (Source m)} {f g h : Source m → Sym E Q}

theorem SameSobolevTrace.of_ae_eq
    (he : f =ᵐ[volume.restrict (Ω : Set (Source m))] g) : SameSobolevTrace Ω f g := by
  intro T
  refine ⟨0,?_⟩
  rw [map_zero]
  filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (Source m))),he] with x hx heq
  simp only [hx,Pi.zero_apply,heq,sub_self]

@[refl] theorem SameSobolevTrace.refl (Ω : Opens (Source m)) (f : Source m → Sym E Q) :
    SameSobolevTrace Ω f f := of_ae_eq EventuallyEq.rfl

@[symm] theorem SameSobolevTrace.symm (hfg : SameSobolevTrace Ω f g) :
    SameSobolevTrace Ω g f := by
  intro T
  obtain ⟨w,hw⟩ := hfg T
  refine ⟨-w,?_⟩
  rw [map_neg]
  filter_upwards [Lp.coeFn_neg (W1p0.valueL w),hw] with x hx hu
  rw [hx,Pi.neg_apply,hu,neg_sub]

theorem SameSobolevTrace.trans (hfg : SameSobolevTrace Ω f g) (hgh : SameSobolevTrace Ω g h) :
    SameSobolevTrace Ω f h := by
  intro T
  obtain ⟨w,hw⟩ := hfg T
  obtain ⟨v,hv⟩ := hgh T
  refine ⟨w + v,?_⟩
  rw [map_add]
  filter_upwards [Lp.coeFn_add (W1p0.valueL w) (W1p0.valueL v),hw,hv] with x hx hu hz
  rw [hx,Pi.add_apply,hu,hz,sub_add_sub_cancel]

end LeanGeometry.QValued
