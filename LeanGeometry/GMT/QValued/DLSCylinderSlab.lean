module

public import LeanGeometry.GMT.QValued.DLSCylinderProjection
public import LeanGeometry.GMT.QValued.DLSComplexScaling
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Energy bookkeeping on slabs

A cross-section is null for ambient volume. Thus the energy splits into
the two open subcylinders, and translating an end cap does not change
its energy.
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
local notation "C" => (dlsCylCons (m:=m))
local notation "V" => dlsCylinder a b U
local notation "λV" => volume.restrict (dlsCylinder a b U : Set Y)
variable {c d s : ℝ} {u : Source (m+1) → Sym (Source n) Q}

private theorem cyl_measure_split (a c b : ℝ) (hac : a ≤ c) (hcb : c ≤ b) :
    volume.restrict (dlsCylinder a b U : Set Y) =
      volume.restrict (dlsCylinder a c U : Set Y) +
      volume.restrict (dlsCylinder c b U : Set Y) := by
  have h : volume.restrict (Ioo a b) =
      volume.restrict (Ioo a c) + volume.restrict (Ioo c b) := by
    have hd : Disjoint (Ioc a c) (Ioc c b) :=
      disjoint_left.mpr fun _ hu hv => hu.2.not_gt hv.1
    simp only [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    rw [← Measure.restrict_union hd measurableSet_Ioc,Ioc_union_Ioc_eq_Ioc hac hcb]
  rw [← (dlsCylCons_mp (a:=a) (b:=b)).map_eq,h,Measure.add_prod,
    Measure.map_add _ _ dlsCylCons_emb.measurable,dlsCylCons_mp.map_eq,dlsCylCons_mp.map_eq]

theorem dlsCylinder_mono (hac : a ≤ c) (hdb : d ≤ b) :
    dlsCylinder c d U ≤ dlsCylinder a b U :=
  SetLike.coe_subset_coe.mp (image_mono (prod_mono (Ioo_subset_Ioo hac hdb) Subset.rfl))

/-- Energy additivity across an arbitrary transverse section. -/
theorem HasDirichletEnergy.cylSplit (hU : IsBounded (U : Set X))
    (hac : a ≤ c) (hcb : c ≤ b) {D : ℝ} (h : HasDirichletEnergy V u D) :
    ∃ D₁ D₂, HasDirichletEnergy (dlsCylinder a c U) u D₁ ∧
      HasDirichletEnergy (dlsCylinder c b U) u D₂ ∧ D = D₁ + D₂ := by
  obtain ⟨hu,B,hB,rfl⟩ := h
  have hb := dlsCylinder_bounded (a:=a) (b:=b) hU
  have hl := dlsCylinder_mono (U:=U) (le_refl a) hcb
  have hr := dlsCylinder_mono (U:=U) hac (le_refl b)
  have h₁ := hB.mono (Ω:=V) hb one_le_two hl
  have h₂ := hB.mono (Ω:=V) hb one_le_two hr
  refine ⟨_,_,⟨hu.mono (SetLike.coe_subset_coe.mpr hl),B,h₁,rfl⟩,
    ⟨hu.mono (SetLike.coe_subset_coe.mpr hr),B,h₂,rfl⟩,?_⟩
  rw [cyl_measure_split _ _ _ hac hcb]
  exact integral_add_measure (integrable_finsetSum _ fun j _ => (h₁.1.1 j).1.integrable_sq)
    (integrable_finsetSum _ fun j _ => (h₂.1.1 j).1.integrable_sq)

theorem dlsCylCons_shift (t s : ℝ) (x : X) :
    dlsZoom (C (s,0)) one_pos (C (t,x)) = C (t-s,x) := by
  rw [dlsZoom_apply,inv_one,one_smul,← map_sub]
  simp

/-- Energy is invariant under translation in the axial direction. -/
theorem HasDirichletEnergy.cylShift {D : ℝ} (h : HasDirichletEnergy V u D) (s : ℝ) :
    HasDirichletEnergy (dlsCylinder (s+a) (s+b) U) (u ∘ dlsZoom (C (s,0)) one_pos) D := by
  have he : dlsZoom (C (s,0)) one_pos ⁻¹' (V : Set Y) =
      (dlsCylinder (s+a) (s+b) U : Set Y) := by
    ext y
    obtain ⟨⟨t,x⟩,rfl⟩ := (C).surjective y
    rw [mem_preimage,dlsCylCons_shift,SetLike.mem_coe,SetLike.mem_coe,dlsCylCons_mem,dlsCylCons_mem]
    simp only [mem_Ioo]
    constructor
    · rintro ⟨⟨h₁,h₂⟩,h₃⟩
      exact ⟨⟨by linarith,by linarith⟩,h₃⟩
    · rintro ⟨⟨h₁,h₂⟩,h₃⟩
      exact ⟨⟨by linarith,by linarith⟩,h₃⟩
  have hh := h.zoom (C (s,0)) one_pos
  simpa only [he,one_pow,inv_one,one_mul] using hh

end LeanGeometry.QValued
