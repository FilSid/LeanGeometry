module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Homeomorph.Lemmas

/-! # Local boundary graphs in the actual material coordinates -/

namespace LeanGeometry.Ilmanen1995

open Set Function Metric Topology
open scoped NNReal

/-- A chart of one boundary visit. The affine readout is in the common
material plane, while the chart itself distinguishes the visits. -/
public structure PhysicalBoundaryGraph {X : Type*} [TopologicalSpace X]
    (p : X → ℂ) (V : Set X) (x : X) where
  linear : (ℝ × ℝ) ≃L[ℝ] ℂ
  r : ℝ
  r_pos : 0 < r
  height : ℝ → ℝ
  height_zero : height 0 = 0
  height_lipschitz : ∃ L : ℝ≥0, LipschitzOnWith L height (Ioo (-r) r)
  window : Set (ℝ × ℝ)
  window_open : IsOpen window
  window_zero : 0 ∈ window
  window_x : window ⊆ Prod.fst ⁻¹' Ioo (-r) r
  patch : Set X
  patch_open : IsOpen patch
  coord : ↥(window ∩ {z : ℝ × ℝ | height z.1 ≤ z.2}) ≃ₜ patch
  coord_zero : (coord ⟨0,window_zero, by change height 0 ≤ 0; rw [height_zero]⟩).val = x
  read : ∀ z, p (coord z).val = p x + linear z.val
  side : ∀ z, (coord z).val ∈ V ↔ height z.val.1 < z.val.2

variable {X : Type*} [TopologicalSpace X] {p : X → ℂ} {V : Set X} {x : X}

/-- The common material readout is injective within one selected visit. -/
public theorem PhysicalBoundaryGraph.injOn_patch (G : PhysicalBoundaryGraph p V x) :
    InjOn p G.patch := by
  intro y hy z hz h
  let w := G.coord.symm ⟨y,hy⟩
  let u := G.coord.symm ⟨z,hz⟩
  have hw : G.coord w = ⟨y,hy⟩ := G.coord.apply_symm_apply _
  have hu : G.coord u = ⟨z,hz⟩ := G.coord.apply_symm_apply _
  have hwu : w = u := Subtype.ext (G.linear.injective (add_left_cancel (calc
    p x + G.linear w.val = p y := by rw [← G.read w,hw]
    _ = p z := h
    _ = p x + G.linear u.val := by rw [← G.read u,hu])))
  exact congrArg Subtype.val (hw.symm.trans ((congrArg G.coord hwu).trans hu))

/-- The center belongs to its own open patch. -/
public theorem PhysicalBoundaryGraph.center_mem (G : PhysicalBoundaryGraph p V x) :
    x ∈ G.patch := by
  apply Eq.mp (congrArg (fun y ↦ y ∈ G.patch) G.coord_zero)
  exact Subtype.property _

end LeanGeometry.Ilmanen1995
