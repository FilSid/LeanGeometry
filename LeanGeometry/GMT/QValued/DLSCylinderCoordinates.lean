module

public import LeanGeometry.GMT.QValued.Sobolev
import LeanGeometry.GMT.QValued.DLSChartMean
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-!
# Cylinder coordinates for DLS Lemma 3.24

Adjoin one axial coordinate to the front of an m-dimensional Euclidean
vector. The coordinate map preserves Lebesgue measure exactly.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {a b : ℝ} {U : Opens (Source m)}
local notation "X" => Source m
local notation "Y" => Source (m+1)
local notation "Z" => Sym (Source n) Q
local notation "μ" => volume.restrict (U : Set X)
local notation "ν" => volume.restrict (Ioo a b)
local notation "P" => ℝ × X

private def cylIso : WithLp 2 P ≃ₗᵢ[ℝ] Y where
  toFun z := WithLp.toLp 2 (Fin.cons z.ofLp.1 z.ofLp.2.ofLp)
  invFun y := WithLp.toLp 2 (y 0,WithLp.toLp 2 (fun j => y j.succ))
  left_inv z := by
    apply (WithLp.equiv 2 _).injective
    apply Prod.ext
    · rfl
    ext j
    exact Fin.cons_succ (α:=fun _ : Fin (m+1) => ℝ) z.ofLp.1 z.ofLp.2.ofLp j
  right_inv y := by
    ext j
    cases j using Fin.cases with
    | zero => rfl
    | succ i => simp
  map_add' z w := by
    ext j
    cases j using Fin.cases with
    | zero => rfl
    | succ i => simp [Fin.cons_succ]
  map_smul' r z := by
    ext j
    cases j using Fin.cases with
    | zero => rfl
    | succ i => simp [Fin.cons_succ]
  norm_map' z := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_succ,WithLp.prod_norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
    simp

/-- Add the leading scalar coordinate. -/
def dlsCylCons : P ≃L[ℝ] Y :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ X).symm.trans cylIso.toContinuousLinearEquiv

/-- The open cylinder on an arbitrary open base. -/
@[expose] def dlsCylinder (a b : ℝ) (U : Opens X) : Opens Y :=
  ⟨dlsCylCons '' (Ioo a b ×ˢ (U : Set X)),dlsCylCons.isOpenMap _
    (isOpen_Ioo.prod U.isOpen)⟩

local notation "C" => (dlsCylCons (m:=m))
local notation "V" => dlsCylinder a b U
local notation "λV" => volume.restrict (dlsCylinder a b U : Set Y)

@[simp] theorem dlsCylCons_zero (t : ℝ) (x : X) : C (t,x) 0 = t := by rfl

@[simp] theorem dlsCylCons_succ (t : ℝ) (x : X) (j : Fin m) : C (t,x) j.succ = x j :=
  by exact Fin.cons_succ (α:=fun _ : Fin (m+1) => ℝ) t x.ofLp j

@[simp] theorem dlsCylCons_axis : C (1,0) = EuclideanSpace.single 0 1 := by
  ext j
  cases j using Fin.cases <;> simp

@[simp] theorem dlsCylCons_transverse (j : Fin m) :
    C (0,EuclideanSpace.single j 1) = EuclideanSpace.single j.succ 1 := by
  ext i
  cases i using Fin.cases <;> simp [PiLp.single_apply]

theorem dlsCylCons_split (t : ℝ) (x : X) :
    C (t,x) = C (0,x) + t • (EuclideanSpace.single 0 1 : Y) := by
  rw [← dlsCylCons_axis,← map_smul,← map_add]
  simp

@[simp] theorem dlsCylCons_mem (t : ℝ) (x : X) :
    C (t,x) ∈ V ↔ t ∈ Ioo a b ∧ x ∈ U :=
  by exact (C).injective.mem_set_image

theorem dlsCylinder_bounded (hU : IsBounded (U : Set X)) :
    IsBounded (dlsCylinder a b U : Set Y) :=
  by exact (C).toContinuousLinearMap.lipschitzWith.isBounded_image ((isBounded_Ioo a b).prod hU)

theorem dlsCylCons_emb : MeasurableEmbedding C :=
  (C).toHomeomorph.toMeasurableEquiv.measurableEmbedding

theorem dlsCylCons_mp : MeasurePreserving C ((ν).prod μ) λV := by
  rw [Measure.prod_restrict,← Measure.volume_eq_prod]
  have h : MeasurePreserving C volume volume :=
    cylIso.measurePreserving.comp (WithLp.volume_preserving_toLp ℝ X)
  exact h.restrict_image_emb dlsCylCons_emb _


/-- The function on the cylinder constant in its leading coordinate. -/
@[expose] def dlsCylLift {E : Type*} (f : X → E) (y : Y) : E :=
  f ((C).symm y).2

@[simp] theorem dlsCylLift_cons {E : Type*} (f : X → E) (t : ℝ) (x : X) :
    dlsCylLift f (C (t,x)) = f x := by simp [dlsCylLift]

theorem dlsCylCons_mp_symm : MeasurePreserving (C).symm λV ((ν).prod μ) :=
  MeasurePreserving.symm (C).toHomeomorph.toMeasurableEquiv dlsCylCons_mp

theorem dlsCylLift_memLp {f : X → ℝ} (hf : MemLp f 2 μ) : MemLp (dlsCylLift f) 2 λV :=
  (hf.comp_snd ν).comp_measurePreserving dlsCylCons_mp_symm

theorem dlsCylLift_ae {p : X → Prop} (hp : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ y ∂λV, p ((C).symm y).2 := by
  have hh : ∀ᵐ z : P ∂(ν).prod μ, p z.2 := Measure.quasiMeasurePreserving_snd.ae hp
  exact dlsCylCons_mp_symm.quasiMeasurePreserving.ae hh

theorem dlsCylLift_integral {f : X → ℝ} (hf : Integrable f μ) (hab : a ≤ b) :
    (∫ y in (V : Set Y), dlsCylLift f y) = (b-a) * ∫ x in (U : Set X), f x := by
  rw [← dlsCylCons_mp.integral_comp dlsCylCons_emb]
  simp only [dlsCylLift,ContinuousLinearEquiv.symm_apply_apply]
  rw [integral_prod _ (hf.comp_snd ν)]
  simp [Measure.real,Real.volume_Ioo,ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

end LeanGeometry.QValued
