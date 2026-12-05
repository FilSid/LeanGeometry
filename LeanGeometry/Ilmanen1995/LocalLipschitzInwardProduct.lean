module

public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.Maps.Basic

/-! # A small Lipschitz perturbation gives a genuine local product -/

namespace LeanGeometry.Ilmanen1995

open Set Function Topology Metric
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

/-- A perturbation of identity by a strict contraction on an open
coordinate domain is an open embedding. Local surjectivity is proved
by contracting on a closed ball contained in that same domain. -/
public theorem isOpenEmbedding_add_of_lipschitzOn_lt_one
    {W : Set E} (hW : IsOpen W) {d : E → E} {k : ℝ≥0}
    (hk : k < 1) (hd : LipschitzOnWith k d W) :
    IsOpenEmbedding (fun x : W ↦ x.val + d x.val) := by
  let F (x : W) := x.val + d x.val
  have hC : Continuous F := continuous_subtype_val.add hd.continuousOn.domRestrict
  have hkR : (k : ℝ) < 1 := hk
  have hI : Injective F := by
    intro x y he
    have he' : x.val - y.val = d y.val - d x.val := by
      change x.val + d x.val = y.val + d y.val at he
      exact (sub_eq_sub_iff_add_eq_add).mpr (he.trans (add_comm _ _))
    have hdist : dist x.val y.val = dist (d x.val) (d y.val) := by
      rw [dist_eq_norm,he',← dist_eq_norm,dist_comm]
    have hL := hd.dist_le_mul x.val x.property y.val y.property
    rw [← hdist] at hL
    have hzero : dist x.val y.val = 0 := by nlinarith [dist_nonneg (x := x.val) (y := y.val)]
    exact Subtype.ext (dist_eq_zero.mp hzero)
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap hC hI ?_
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x,hx,rfl⟩
  let P := (Subtype.val : W → E) '' U
  have hP : IsOpen P := hW.isOpenEmbedding_subtypeVal.isOpenMap _ hU
  have hPx : x.val ∈ P := mem_image_of_mem _ hx
  have hPW : P ⊆ W := by rintro _ ⟨z,_,rfl⟩; exact z.property
  obtain ⟨r,hr,hB⟩ := isOpen_iff.mp hP x.val hPx
  let ρ := r/2
  have hρ : 0 < ρ := half_pos hr
  have hρP : closedBall x.val ρ ⊆ P :=
    (closedBall_subset_ball (half_lt_self hr)).trans hB
  let ε := (1-(k : ℝ))*ρ
  have hε : 0 < ε := mul_pos (sub_pos.mpr hkR) hρ
  apply _root_.mem_nhds_iff.mpr
  refine ⟨ball (F x) ε,?_,isOpen_ball,mem_ball_self hε⟩
  intro y hy
  let S := closedBall x.val ρ
  let inv (z : E) := y-d z
  have hSelf (z : E) (hz : z ∈ S) : inv z ∈ S := by
    have hEq : inv z - x.val = (y - F x) + (d x.val - d z) := by
      dsimp only [inv,F]
      abel
    have hLip : dist (d x.val) (d z) ≤ (k : ℝ)*ρ := by
      refine (hd.dist_le_mul x.val x.property z (hPW (hρP hz))).trans ?_
      exact mul_le_mul_of_nonneg_left (dist_comm z x.val ▸ hz) k.coe_nonneg
    change dist (inv z) x.val ≤ ρ
    rw [dist_eq_norm,hEq]
    refine (norm_add_le _ _).trans ?_
    rw [← dist_eq_norm,← dist_eq_norm]
    have hY : dist y (F x) < ε := hy
    dsimp only [ε] at hY
    linarith
  let hMaps : MapsTo inv S S := hSelf
  have hCon : ContractingWith k (hMaps.restrict inv S S) := by
    refine ⟨hk,LipschitzWith.of_dist_le_mul ?_⟩
    intro a b
    change dist (y-d a.val) (y-d b.val) ≤ (k : ℝ) * dist a.val b.val
    rw [dist_sub_left]
    exact hd.dist_le_mul a.val (hPW (hρP a.property)) b.val (hPW (hρP b.property))
  have hxS : x.val ∈ S := mem_closedBall_self hρ.le
  obtain ⟨z,hz,hFixed,_⟩ :=
    hCon.exists_fixedPoint' isClosed_closedBall.isComplete hMaps hxS (edist_ne_top _ _)
  obtain ⟨w,hw,hWz⟩ := hρP hz
  have he : F w = y := by
    change inv z = z at hFixed
    change y-d z = z at hFixed
    change w.val+d w.val = y
    rw [hWz]
    exact (eq_add_of_sub_eq hFixed).symm
  exact ⟨w,hw,he⟩

/-- Relative restriction of a genuine local product map. When the local
chart preserves exactly the indicated side, its restricted image remains
open in that side's topology. -/
public theorem isOpenEmbedding_restrict_of_side
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {P : Set X} {Q : Set Y} {f : X → Y} (h : IsOpenEmbedding f)
    (hSide : ∀ x, f x ∈ Q ↔ x ∈ P) :
    IsOpenEmbedding (fun x : P ↦ (⟨f x.val,(hSide x.val).mpr x.property⟩ : Q)) := by
  let q (x : P) : Q := ⟨f x.val,(hSide _).mpr x.property⟩
  have hc : Continuous q := (h.continuous.comp continuous_subtype_val).subtype_mk _
  have hi : Injective q := fun _ _ he ↦ Subtype.ext (h.injective (congrArg Subtype.val he))
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap hc hi ?_
  intro U hU
  obtain ⟨W,hW,he⟩ := isOpen_induced_iff.mp hU
  have hImage : q '' U = ((↑) : Q → Y) ⁻¹' (f '' W) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.val,show x ∈ ((↑) : P → X) ⁻¹' W by rwa [he],rfl⟩
    · rintro ⟨x,hx,hxy⟩
      have hxP : x ∈ P := (hSide x).mp (hxy.symm ▸ y.property)
      exact ⟨⟨x,hxP⟩,he.symm ▸ hx,Subtype.ext hxy⟩
  rw [hImage]
  exact (h.isOpenMap _ hW).preimage continuous_subtype_val

end LeanGeometry.Ilmanen1995
