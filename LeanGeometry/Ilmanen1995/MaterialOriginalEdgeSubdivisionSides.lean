module

public import LeanGeometry.Ilmanen1995.MaterialCommonSlitSubdivision

/-! # Ordered directed subarcs on the two sides of a physical edge -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Function Set

local notation "I" => unitInterval

variable {m : ℕ}

/-- Position of an interval in the underlying physical subdivision, as seen
from an occurrence beginning at the initial or final endpoint. -/
@[expose] public def materialSubdivisionCellIndex (b : Bool) : Fin m ≃ Fin m :=
  if b then Fin.revPerm else Equiv.refl _

/-- Read the common subdivision nodes in the order of a directed occurrence. -/
@[expose] public def materialSubdivisionDirectedNode (q : Fin (m+1) → ℝ)
    (b : Bool) (k : Fin (m+1)) : ℝ :=
  q (if b then k.rev else k)

/-- The exact restriction of an embedded material arc to a cell, using the
order of the marked nodes on the chosen directed occurrence. -/
@[expose] public noncomputable def materialSubdivisionDirectedPath {M : Type*}
    (α : ℝ → M) (q : Fin (m+1) → ℝ) (b : Bool) (j : Fin m) (t : I) : M :=
  α (lineMap (materialSubdivisionDirectedNode q b j.castSucc)
    (materialSubdivisionDirectedNode q b j.succ) t.val)

public theorem materialSubdivisionDirectedPath_reversal {M : Type*}
    (α : ℝ → M) (q : Fin (m+1) → ℝ) (b : Bool) (j : Fin m) (t : I) :
    materialSubdivisionDirectedPath α q (!b) j.rev (unitInterval.symm t) =
      materialSubdivisionDirectedPath α q b j t := by
  change α (lineMap (materialSubdivisionDirectedNode q (!b) j.rev.castSucc)
    (materialSubdivisionDirectedNode q (!b) j.rev.succ) (1-t.val)) =
    α (lineMap (materialSubdivisionDirectedNode q b j.castSucc)
      (materialSubdivisionDirectedNode q b j.succ) t.val)
  rw [lineMap_apply_one_sub]
  cases b <;> simp [materialSubdivisionDirectedNode,Fin.rev_succ,Fin.rev_castSucc]

/-- The complete directed walk across one coarse edge. Every listed cell
starts and finishes at its exact ordered positions in the common list. -/
public theorem materialSubdivisionDirectedPath_endpoints {M : Type*}
    (α : ℝ → M) (q : Fin (m+1) → ℝ) (b : Bool) (j : Fin m) :
    materialSubdivisionDirectedPath α q b j 0 = α (materialSubdivisionDirectedNode q b j.castSucc) ∧
      materialSubdivisionDirectedPath α q b j 1 = α (materialSubdivisionDirectedNode q b j.succ) := by
  change α (lineMap _ _ 0) = _ ∧ α (lineMap _ _ 1) = _
  rw [lineMap_apply_zero,lineMap_apply_one]
  exact ⟨rfl,rfl⟩

/-- Consecutive closed cells have matching material endpoints in both
traversal directions. -/
public theorem materialSubdivisionDirectedPath_next {M : Type*}
    (α : ℝ → M) (q : Fin (m+1) → ℝ) (b : Bool) (j k : Fin m)
    (h : j.val+1 = k.val) :
    materialSubdivisionDirectedPath α q b j 1 = materialSubdivisionDirectedPath α q b k 0 := by
  rw [(materialSubdivisionDirectedPath_endpoints α q b j).2,
    (materialSubdivisionDirectedPath_endpoints α q b k).1]
  have he : j.succ = k.castSucc := Fin.ext h
  rw [he]

/-- The normalized parameter on the original directed arc. In the backward
case its coordinate is reflected after the physical subarc is selected. -/
@[expose] public noncomputable def materialSubdivisionDirectedParameter
    (q : Fin (m+1) → ℝ) (hq : ∀ k, q k ∈ I) (b : Bool) (j : Fin m) (t : I) : I :=
  let u : I := ⟨lineMap (materialSubdivisionDirectedNode q b j.castSucc)
    (materialSubdivisionDirectedNode q b j.succ) t.val,by
      apply (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).segment_subset (hq _) (hq _)
      exact lineMap_mem_segment ℝ _ _ t.property⟩
  if b then unitInterval.symm u else u

/-- The reflected cell order uses exactly reversed original occurrence
parameters, including at every new node. -/
public theorem materialSubdivisionDirectedParameter_reversal
    (q : Fin (m+1) → ℝ) (hq : ∀ k, q k ∈ I) (b : Bool) (j : Fin m) (t : I) :
    materialSubdivisionDirectedParameter q hq (!b) j.rev (unitInterval.symm t) =
      unitInterval.symm (materialSubdivisionDirectedParameter q hq b j t) := by
  apply Subtype.ext
  cases b <;> simp [materialSubdivisionDirectedParameter,materialSubdivisionDirectedNode,
    Fin.rev_succ,Fin.rev_castSucc,lineMap_apply_one_sub,unitInterval.coe_symm_eq]

/-- Pulling a cell back to the original directed occurrence gives exactly
its unchanged material parametrization. -/
public theorem materialSubdivisionDirectedPath_readout {M : Type*}
    (α : ℝ → M) (q : Fin (m+1) → ℝ) (hq : ∀ k, q k ∈ I)
    (b : Bool) (j : Fin m) (t : I) :
    slitDirectedEdgePath (fun _ : Unit ↦ fun u : I ↦ α u.val) ((),b)
      (materialSubdivisionDirectedParameter q hq b j t) =
        materialSubdivisionDirectedPath α q b j t := by
  cases b <;> simp [slitDirectedEdgePath,materialSubdivisionDirectedParameter,
    materialSubdivisionDirectedPath,unitInterval.symm_symm]

/-- When the two original banks belong to different boundary cycles, compare
their actual projections by lifting the same common physical subarc in the
opposite orders. The two cycles can also be on the same original face. -/
public theorem materialOriginalEdge_projection_agrees_of_refined
    {M D₁ D₂ : Type*} (next₁ : Equiv.Perm D₁) (next₂ : Equiv.Perm D₂)
    (path₁ : D₁ → I → M) (path₂ : D₂ → I → M)
    (hEnd₁ : ∀ d, path₁ d 1 = path₁ (next₁ d) 0)
    (hEnd₂ : ∀ d, path₂ d 1 = path₂ (next₂ d) 0)
    (d₁ : D₁) (d₂ : D₂) (α : ℝ → M)
    (hRead₁ : ∀ t : I, path₁ d₁ t = α t.val)
    (hRead₂ : ∀ t : I, path₂ d₂ t = α (unitInterval.symm t).val)
    (q : Fin (m+1) → ℝ) (hq : ∀ k, q k ∈ I) (j : Fin m) (t : I) :
    let u := materialSubdivisionDirectedParameter q hq false j t
    let v := materialSubdivisionDirectedParameter q hq true j.rev (unitInterval.symm t)
    v = unitInterval.symm u ∧
      slitBoundaryProjection next₁ path₁ hEnd₁ (slitBoundaryPoint next₁ d₁ u) =
        materialSubdivisionDirectedPath α q false j t ∧
      slitBoundaryProjection next₂ path₂ hEnd₂ (slitBoundaryPoint next₂ d₂ v) =
        materialSubdivisionDirectedPath α q false j t := by
  intro u v
  refine ⟨materialSubdivisionDirectedParameter_reversal q hq false j t, ?_, ?_⟩
  · rw [slitBoundaryProjection_apply,hRead₁]
    exact materialSubdivisionDirectedPath_readout α q hq false j t
  · rw [slitBoundaryProjection_apply,hRead₂,
      ← materialSubdivisionDirectedPath_reversal α q false j t]
    exact materialSubdivisionDirectedPath_readout α q hq true j.rev (unitInterval.symm t)

section Actual

variable {ι M : Type*} [TopologicalSpace M]
  {α : ι → ℝ → M} {V : Set M} {m : ι → ℕ} {q : ∀ i, Fin (m i+1) → ℝ}

/-- The normalization used on each actual graph/slit cell stays in the
original unit parameter interval. -/
public theorem MaterialIntervalSubdivision.node_mem_unitInterval
    (data : MaterialIntervalSubdivision α V m q) (i : ι) (k : Fin (m i+1)) :
    q i k ∈ I :=
  ⟨(data.ordered i).2.2.1 ▸ (data.ordered i).2.1.monotone (Fin.zero_le k),
    (data.ordered i).2.2.2 ▸ (data.ordered i).2.1.monotone (Fin.le_last k)⟩

omit [TopologicalSpace M] in
/-- The directed subdivision is literally the already constructed physical
graph edge read in the corresponding direction. -/
public theorem materialSubdivisionDirectedPath_eq_refined
    (i : ι) (b : Bool) (j : Fin (m i)) (t : I) :
    materialSubdivisionDirectedPath (α i) (q i) b j t =
      slitDirectedEdgePath (fun (d : Σ i, Fin (m i)) (v : I) ↦ periodicGraphEdgePath α q d v.val)
        (⟨i,materialSubdivisionCellIndex b j⟩,b) t := by
  cases b
  · rfl
  · change α i (lineMap (q i j.castSucc.rev) (q i j.succ.rev) t.val) =
      α i (lineMap (q i j.rev.castSucc) (q i j.rev.succ) (1-t.val))
    rw [lineMap_apply_one_sub,Fin.rev_castSucc,Fin.rev_succ]

/-- On either bank the exact ordered subarcs cover the same closed carrier of
the original physical edge. -/
public theorem MaterialIntervalSubdivision.directedPaths_cover
    (data : MaterialIntervalSubdivision α V m q) (i : ι) (b : Bool) :
    (⋃ j : Fin (m i), range (materialSubdivisionDirectedPath (α i) (q i) b j)) = α i '' I := by
  rw [data.cover i]
  have hEach (j : Fin (m i)) :
      range (materialSubdivisionDirectedPath (α i) (q i) b j) =
        periodicGraphClosedEdge α q ⟨i,materialSubdivisionCellIndex b j⟩ := by
    rw [← data.carrier]
    ext x
    constructor
    · rintro ⟨t,rfl⟩
      rw [materialSubdivisionDirectedPath_eq_refined]
      let u := if b then unitInterval.symm t else t
      exact ⟨u.val,u.property,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      let t : I := ⟨u,hu⟩
      refine ⟨if b then unitInterval.symm t else t, ?_⟩
      rw [materialSubdivisionDirectedPath_eq_refined]
      cases b <;> simp [slitDirectedEdgePath,unitInterval.symm_symm,t]
  simp_rw [hEach]
  exact (materialSubdivisionCellIndex (m := m i) b).surjective.iUnion_comp
    (fun j ↦ periodicGraphClosedEdge α q ⟨i,j⟩)

end Actual

end LeanGeometry.Ilmanen1995
