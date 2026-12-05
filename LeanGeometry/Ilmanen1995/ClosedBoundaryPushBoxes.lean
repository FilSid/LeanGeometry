module

public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Closed local push boxes along a compact boundary -/

namespace LeanGeometry.Ilmanen1995

open Function Set Topology

local notation "I" => unitInterval
local notation "H" => ℝ × {t : ℝ // 0 ≤ t}

/-- The part of a normalized closed box away from its two sides and top.
It includes the open lower edge in the topology of the half-plane. -/
@[expose] public def boundaryPushBoxCore : Set (I × I) :=
  Ioo (0 : I) 1 ×ˢ Iio (1 : I)

/-- The origin of the normalized upper half-plane model. -/
@[expose] public def boundaryHalfPlaneOrigin : H :=
  (0, ⟨0, le_rfl⟩)

universe u

variable {X : Type u} [TopologicalSpace X] {V : Set X}

/-- An actual open chart in a half-plane gives an embedded closed box
for a local inward push. The central part of the box is open in the
ambient space and meets the boundary exactly along its lower edge. -/
public theorem exists_boundaryPushBox_of_halfPlaneChart
    (e : OpenPartialHomeomorph H X)
    (hOrigin : boundaryHalfPlaneOrigin ∈ e.source)
    (hV : ∀ z ∈ e.source, e z ∈ V ↔ z.2.val = 0) :
    ∃ c : I × I → X, Continuous c ∧ Injective c ∧
      IsOpen (c '' boundaryPushBoxCore) ∧
      (∀ w, c w ∈ V ↔ w.2 = 0) ∧
      e boundaryHalfPlaneOrigin ∈ c '' boundaryPushBoxCore := by
  obtain ⟨r,hr,hBall⟩ := Metric.isOpen_iff.mp e.open_source _ hOrigin
  let δ := r/2
  have hδ : 0 < δ := half_pos hr
  have hδr : δ < r := half_lt_self hr
  let δu : {t : ℝ // 0 ≤ t} := ⟨δ,hδ.le⟩
  let g (w : I × I) : H :=
    ((2 * w.1.val - 1) * δ, ⟨δ * w.2.val, mul_nonneg hδ.le w.2.property.1⟩)
  have hg : Continuous g := by
    have h₁ : Continuous (fun w : I × I ↦ w.1.val) := continuous_subtype_val.comp continuous_fst
    have h₂ : Continuous (fun w : I × I ↦ w.2.val) := continuous_subtype_val.comp continuous_snd
    exact (((continuous_const.mul h₁).sub continuous_const).mul continuous_const).prodMk
      ((continuous_const.mul h₂).subtype_mk _)
  have hMaps (w : I × I) : g w ∈ e.source := by
    apply hBall
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    change dist ((2*w.1.val-1)*δ) 0 < r ∧ dist (δ*w.2.val) 0 < r
    rw [Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
    have h₁a := w.1.property.1
    have h₁b := w.1.property.2
    have h₂a := w.2.property.1
    have h₂b := w.2.property.2
    have h₁ : |(2*w.1.val-1)*δ| ≤ δ := by
      rw [abs_le]
      constructor <;> nlinarith
    have h₂ : |δ*w.2.val| ≤ δ := by
      rw [abs_of_nonneg (mul_nonneg hδ.le h₂a)]
      nlinarith
    exact ⟨h₁.trans_lt hδr,h₂.trans_lt hδr⟩
  let c := e ∘ g
  have hCont : Continuous c := e.continuousOn.comp_continuous hg hMaps
  have hInj : Injective c := by
    intro w z he
    have hgz : g w = g z := e.injOn (hMaps w) (hMaps z) he
    have h₁ : (2*w.1.val-1)*δ = (2*z.1.val-1)*δ := congrArg Prod.fst hgz
    have h₂ : δ*w.2.val = δ*z.2.val := congrArg (fun u : H ↦ u.2.val) hgz
    have h₁' := mul_right_cancel₀ hδ.ne' h₁
    exact Prod.ext (Subtype.ext (by linarith)) (Subtype.ext (mul_left_cancel₀ hδ.ne' h₂))
  let T : Set H := Ioo (-δ) δ ×ˢ Iio δu
  have hImage : g '' boundaryPushBoxCore = T := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      have h₁a : (0 : ℝ) < w.1.val := hw.1.1
      have h₁b : w.1.val < (1 : ℝ) := hw.1.2
      have h₂ : w.2.val < (1 : ℝ) := hw.2
      change (2*w.1.val-1)*δ ∈ Ioo (-δ) δ ∧ δ*w.2.val < δ
      exact ⟨⟨by nlinarith,by nlinarith⟩,by nlinarith⟩
    · intro hz
      have h₁a : -δ < z.1 := hz.1.1
      have h₁b : z.1 < δ := hz.1.2
      have h₂a : 0 ≤ z.2.val := z.2.property
      have h₂b : z.2.val < δ := hz.2
      have h₃ : -1 < z.1/δ := (lt_div_iff₀ hδ).2 (by linarith)
      have h₄ : z.1/δ < 1 := (div_lt_iff₀ hδ).2 (by linarith)
      have h₅ : 0 ≤ z.2.val/δ := div_nonneg h₂a hδ.le
      have h₆ : z.2.val/δ < 1 := (div_lt_iff₀ hδ).2 (by linarith)
      let u : I := ⟨(z.1/δ+1)/2, ⟨by linarith,by linarith⟩⟩
      let v : I := ⟨z.2.val/δ, ⟨h₅,h₆.le⟩⟩
      have hu : u ∈ Ioo (0 : I) 1 := by
        change (0 : ℝ) < (z.1/δ+1)/2 ∧ (z.1/δ+1)/2 < 1
        exact ⟨by linarith,by linarith⟩
      have hv : v ∈ Iio (1 : I) := h₆
      refine ⟨(u,v),⟨hu,hv⟩,Prod.ext ?_ (Subtype.ext ?_)⟩
      · change (2*((z.1/δ+1)/2)-1)*δ = z.1
        calc
          _ = z.1/δ*δ := by ring
          _ = z.1 := div_mul_cancel₀ _ hδ.ne'
      · change δ*(z.2.val/δ) = z.2.val
        rw [← mul_div_assoc]
        exact mul_div_cancel_left₀ _ hδ.ne'
  have hOpen : IsOpen (c '' boundaryPushBoxCore) := by
    change IsOpen ((fun z ↦ e (g z)) '' boundaryPushBoxCore)
    rw [← image_image (⇑e) g boundaryPushBoxCore, hImage]
    apply e.isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_Iio)
    change T ⊆ e.source
    rw [← hImage]
    rintro _ ⟨w,_,rfl⟩
    exact hMaps w
  have hAt (w : I × I) : c w ∈ V ↔ w.2 = 0 := by
    change e (g w) ∈ V ↔ w.2 = 0
    rw [hV _ (hMaps w)]
    change δ*w.2.val = 0 ↔ w.2 = 0
    constructor
    · intro h
      exact Subtype.ext (mul_eq_zero.mp h |>.resolve_left hδ.ne')
    · intro h
      simp [h]
  let mid : I := ⟨1/2, by norm_num⟩
  have hMid : mid ∈ Ioo (0 : I) 1 := by
    change (0 : ℝ) < 1/2 ∧ (1 : ℝ)/2 < 1
    norm_num
  have hG : g (mid,0) = boundaryHalfPlaneOrigin := by
    apply Prod.ext
    · change (2*(1/2 : ℝ)-1)*δ = 0
      ring
    · apply Subtype.ext
      change δ*0 = 0
      exact mul_zero _
  refine ⟨c,hCont,hInj,hOpen,hAt,⟨(mid,0),⟨hMid,?_⟩,congrArg e hG⟩⟩
  change (0:ℝ) < 1
  exact zero_lt_one

/-- Finitely many push boxes suffice to cover a compact boundary. No
agreement of the local parametrizations on their overlaps is needed. -/
public theorem exists_finite_boundaryPushBoxes_of_halfPlaneCharts
    (hV : IsCompact V)
    (hLocal : ∀ x ∈ V, ∃ e : OpenPartialHomeomorph H X,
      boundaryHalfPlaneOrigin ∈ e.source ∧ e boundaryHalfPlaneOrigin = x ∧
      ∀ z ∈ e.source, e z ∈ V ↔ z.2.val = 0) :
    ∃ (ι : Type u) (_ : Finite ι) (c : ι → I × I → X),
      (∀ i, Continuous (c i) ∧ Injective (c i) ∧
        IsOpen (c i '' boundaryPushBoxCore) ∧ (∀ w, c i w ∈ V ↔ w.2 = 0)) ∧
      V ⊆ ⋃ i, c i '' boundaryPushBoxCore := by
  classical
  have hC (x : V) : ∃ c : I × I → X, Continuous c ∧ Injective c ∧
      IsOpen (c '' boundaryPushBoxCore) ∧ (∀ w, c w ∈ V ↔ w.2 = 0) ∧
      x.val ∈ c '' boundaryPushBoxCore := by
    obtain ⟨e,hOrigin,hCenter,hSide⟩ := hLocal x.val x.property
    rw [← hCenter]
    exact exists_boundaryPushBox_of_halfPlaneChart e hOrigin hSide
  choose c hCont hInj hOpen hAt hMem using hC
  have hCover : V ⊆ ⋃ x : V, c x '' boundaryPushBoxCore :=
    fun x hx ↦ mem_iUnion.mpr ⟨⟨x,hx⟩,hMem ⟨x,hx⟩⟩
  obtain ⟨a,ha⟩ := hV.elim_finite_subcover (fun x : V ↦ c x '' boundaryPushBoxCore) hOpen hCover
  refine ⟨↥a,inferInstance,fun i ↦ c i.val,fun i ↦ ⟨hCont i.val,hInj i.val,hOpen i.val,hAt i.val⟩,?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (ha hx)
  obtain ⟨hm,hx'⟩ := mem_iUnion.mp hi
  exact mem_iUnion.mpr ⟨⟨i,hm⟩,hx'⟩

/-- The finite push boxes in the convention where the open interior is
given. Each box enters the actual interior exactly at positive height. -/
public theorem exists_finite_boundaryPushBoxes_of_halfPlaneInteriorCharts
    {U : Set X} (hBoundary : IsCompact Uᶜ)
    (hLocal : ∀ x ∉ U, ∃ e : OpenPartialHomeomorph H X,
      boundaryHalfPlaneOrigin ∈ e.source ∧ e boundaryHalfPlaneOrigin = x ∧
      ∀ z ∈ e.source, e z ∈ U ↔ 0 < z.2.val) :
    ∃ (ι : Type u) (_ : Finite ι) (c : ι → I × I → X),
      (∀ i, Continuous (c i) ∧ Injective (c i) ∧ IsOpen (c i '' boundaryPushBoxCore) ∧
        (∀ w, c i w ∈ U ↔ 0 < w.2.val)) ∧
      Uᶜ ⊆ ⋃ i, c i '' boundaryPushBoxCore := by
  have hLoc (x : X) (hx : x ∈ Uᶜ) : ∃ e : OpenPartialHomeomorph H X,
      boundaryHalfPlaneOrigin ∈ e.source ∧ e boundaryHalfPlaneOrigin = x ∧
      ∀ z ∈ e.source, e z ∈ Uᶜ ↔ z.2.val = 0 := by
    obtain ⟨e,hOrigin,hCenter,hRead⟩ := hLocal x hx
    refine ⟨e,hOrigin,hCenter,fun z hz ↦ ?_⟩
    change (e z ∉ U) ↔ _
    rw [hRead z hz, not_lt]
    exact ⟨fun h ↦ le_antisymm h z.2.property,fun h ↦ h.le⟩
  obtain ⟨ι,hι,c,hC,hCover⟩ := exists_finite_boundaryPushBoxes_of_halfPlaneCharts hBoundary hLoc
  refine ⟨ι,hι,c,fun i ↦ ?_,hCover⟩
  obtain ⟨hCont,hInj,hOpen,hRead⟩ := hC i
  refine ⟨hCont,hInj,hOpen,fun w ↦ ?_⟩
  constructor
  · intro hw
    apply lt_of_le_of_ne w.2.property.1
    intro h
    exact ((hRead w).mpr (Subtype.ext h.symm)) hw
  · intro hw
    by_contra! h
    have hw' := (hRead w).mp h
    exact hw.ne' (congrArg Subtype.val hw')

end LeanGeometry.Ilmanen1995
