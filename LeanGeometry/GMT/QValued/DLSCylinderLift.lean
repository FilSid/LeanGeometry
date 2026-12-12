module

public import LeanGeometry.GMT.QValued.DLSCylinderWeak
public import LeanGeometry.GMT.QValued.DLSVariationLocal
import LeanGeometry.GMT.QValued.DLSJoin

/-!
# Exact Dirichlet energy of cylindrical extensions

Use the same countable family of distance probes in both dimensions.
The least bounds on transverse derivatives therefore lift exactly.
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
variable {f : Source m → Sym (Source n) Q} {B : Fin m → Source m → ℝ}

private def cylinderBounds (B : Fin m → X → ℝ) : Fin (m+1) → Y → ℝ :=
  Fin.cons (fun _ => 0) (fun j => dlsCylLift (B j))

private theorem lift_bound (hab : a ≤ b) (h : IsSobolevBound U 2 f B) :
    IsSobolevBound V 2 (dlsCylLift f) (cylinderBounds B) := by
  constructor
  · intro j
    cases j using Fin.cases with
    | zero => exact ⟨MemLp.zero,Eventually.of_forall fun _ => le_rfl⟩
    | succ i =>
      simp only [cylinderBounds,Fin.cons_succ]
      exact ⟨dlsCylLift_memLp (h.1 i).1,dlsCylLift_ae (p:=fun y => 0 ≤ B i y) (h.1 i).2⟩
  intro T
  obtain ⟨hu,hd⟩ := h.2 T
  refine ⟨dlsCylLift_memLp hu,fun j => ?_⟩
  cases j using Fin.cases with
  | zero => exact ⟨fun _ => 0,MemLp.zero,dlsCylLift_weak_axis hab hu,
      Eventually.of_forall fun _ => abs_zero.le⟩
  | succ i =>
    obtain ⟨v,hv,hv',hv''⟩ := hd i
    simp only [cylinderBounds,Fin.cons_succ]
    exact ⟨dlsCylLift v,dlsCylLift_memLp hv,hv'.cylLift hu hv,
      dlsCylLift_ae (p:=fun y => |v y| ≤ B i y) hv''⟩

/-- Cylindrical extension preserves Sobolev membership. -/
theorem MemMetricSobolev.cylLift (hab : a ≤ b) (hf : MemMetricSobolev U 2 f) :
    MemMetricSobolev V 2 (dlsCylLift f) := by
  obtain ⟨_,_,B,h⟩ := hf
  exact (lift_bound hab h).memMetric one_le_two

private theorem lift_dense (hab : a ≤ b) (hU : IsBounded (U : Set X))
    (hf : MemMetricSobolev U 2 f) :
    ∃ B, IsLeastSobolevBound U 2 f B ∧
      IsLeastSobolevBound V 2 (dlsCylLift f) (cylinderBounds B) := by
  let : ProperSpace Z := matching_properSpace
  let : Nonempty Z := ⟨f 0⟩
  let T := denseSeq Z
  have ht : DenseRange T := denseRange_denseSeq _
  obtain ⟨B,hB⟩ := hf.2.2
  choose G hG hd _ using fun j k => (hB.2 (T k)).2 j
  let L : Fin (m+1) → ℕ → Y → ℝ :=
    Fin.cons (fun _ _ => 0) (fun j k => dlsCylLift (G j k))
  have hl (j : Fin (m+1)) (k : ℕ) : MemLp (L j k) 2 λV ∧
      IsWeakPartial V (fun y => matchingDist (dlsCylLift f y) (T k)) (L j k) j := by
    cases j using Fin.cases with
    | zero => exact ⟨MemLp.zero,dlsCylLift_weak_axis hab (hB.2 _).1⟩
    | succ i =>
      simp only [L,Fin.cons_succ]
      exact ⟨dlsCylLift_memLp (hG _ _),(hd i k).cylLift (hB.2 _).1 (hG _ _)⟩
  have h₁ := hf.isLeastSobolevBound_iSup U.isOpen hU ht (g:=G) (fun j k => ⟨hG j k,hd j k⟩)
  have h₂ := (hf.cylLift hab).isLeastSobolevBound_iSup (V).isOpen (dlsCylinder_bounded hU) ht hl
  refine ⟨_,h₁,?_⟩
  have he : cylinderBounds (fun j x => ⨆ k, |G j k x|) =
      fun j y => ⨆ k, |L j k y| := by
    funext j y
    cases j using Fin.cases with
    | zero => simp [cylinderBounds,L]
    | succ i => simp [cylinderBounds,L,dlsCylLift]
  rwa [he]

/-- Exact multiplicative formula for the energy of a cylindrical extension. -/
theorem HasDirichletEnergy.cylLift (hab : a ≤ b) (hU : IsBounded (U : Set X)) {D : ℝ}
    (h : HasDirichletEnergy U f D) :
    HasDirichletEnergy V (dlsCylLift f) ((b-a)*D) := by
  obtain ⟨B,h₁,h₂⟩ := lift_dense hab hU h.1
  have he : D = ∫ x in (U : Set X), ∑ j, B j x ^ 2 := h.unique ⟨h.1,B,h₁,rfl⟩
  refine ⟨h.1.cylLift hab,_,h₂,?_⟩
  have hi : Integrable (fun x => ∑ j, B j x ^ 2) μ :=
    integrable_finsetSum _ (fun j _ => (h₁.1.1 j).1.integrable_sq)
  rw [he,← dlsCylLift_integral hi hab]
  apply integral_congr_ae
  filter_upwards with y
  simp [Fin.sum_univ_succ,cylinderBounds,dlsCylLift]

end LeanGeometry.QValued
