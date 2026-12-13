module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.Connected.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # One-sided contact of limiting embedded sheets

For the first step of the proof of Ilmanen (1995), Theorem 2, p. 27.
The two approximating disks may vary with the index. Their ambient phases
are required to converge in volume in the observation window. The choice
of sides need not be consistent across indices.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped symmDiff

variable {E M ι : Type*}

/-- The two choices of a phase. The exterior includes the boundary when
the phase is open. Intersections of open sides use their interiors. -/
@[expose] public def sheetSide (A : Set E) (i : Bool) : Set E :=
  if i then A else Aᶜ

private theorem sheetSide_not (A : Set E) (i : Bool) : sheetSide A (!i) = (sheetSide A i)ᶜ := by
  cases i <;> simp [sheetSide]

section Separation

variable [TopologicalSpace E] {U A B : Set E}

private theorem exists_side_containing_frontier
    (hA : IsPreconnected (U ∩ frontier A)) (hAB : Disjoint (U ∩ frontier A) (U ∩ frontier B)) :
    ∃ j, U ∩ frontier A ⊆ interior (sheetSide B j) := by
  have hCover : U ∩ frontier A ⊆ interior B ∪ interior Bᶜ := by
    rw [← compl_frontier_eq_union_interior]
    exact fun _ hx h ↦ disjoint_left.mp hAB hx ⟨hx.1, h⟩
  have hd : Disjoint (interior B) (interior Bᶜ) :=
    disjoint_compl_right.mono interior_subset interior_subset
  rcases hA.subset_or_subset isOpen_interior isOpen_interior hd hCover with h | h
  · exact ⟨true, h⟩
  · exact ⟨false, h⟩

private theorem mem_other_interior {x : E} (i : Bool) (h : x ∉ frontier A)
    (hx : x ∉ interior (sheetSide A i)) : x ∈ interior (sheetSide A i)ᶜ := by
  have h' : x ∈ interior A ∪ interior Aᶜ := by
    rw [← compl_frontier_eq_union_interior]
    exact h
  cases i with
  | true => exact h'.resolve_left hx
  | false =>
    rw [show sheetSide A false = Aᶜ from rfl, compl_compl]
    exact h'.resolve_right hx

/-- Disjoint connected boundaries in a connected window exclude one of the
four phase intersections. The boundaries need only be known in the window. -/
public theorem exists_empty_sheetSide_inter_of_disjoint_frontiers
    (hU : IsPreconnected U) (hA : IsConnected (U ∩ frontier A))
    (hB : IsPreconnected (U ∩ frontier B)) (hAB : Disjoint (U ∩ frontier A) (U ∩ frontier B)) :
    ∃ i j, U ∩ (sheetSide A i ∩ sheetSide B j) = ∅ := by
  obtain ⟨i, hi⟩ := exists_side_containing_frontier hB hAB.symm
  obtain ⟨j, hj⟩ := exists_side_containing_frontier hA.isPreconnected hAB
  let P := interior (sheetSide A i) ∪ interior (sheetSide B j)
  let Q := interior (sheetSide A i)ᶜ ∩ interior (sheetSide B j)ᶜ
  have hCover : U ⊆ P ∪ Q := by
    intro x hx
    by_cases hp : x ∈ P
    · exact Or.inl hp
    have hxA : x ∉ frontier A := fun h ↦ hp (.inr (hj ⟨hx, h⟩))
    have hxB : x ∉ frontier B := fun h ↦ hp (.inl (hi ⟨hx, h⟩))
    exact Or.inr ⟨mem_other_interior i hxA (fun h ↦ hp (.inl h)),
      mem_other_interior j hxB (fun h ↦ hp (.inr h))⟩
  have hd : Disjoint P Q := by
    refine disjoint_left.mpr ?_
    rintro x (hx | hx) hy
    · exact (interior_subset hy.1) (interior_subset hx)
    · exact (interior_subset hy.2) (interior_subset hx)
  obtain ⟨z, hz⟩ := hA.nonempty
  have hp : U ⊆ P := hU.subset_left_of_subset_union
    (isOpen_interior.union isOpen_interior) (isOpen_interior.inter isOpen_interior)
    hd hCover ⟨z, hz.1, .inr (hj hz)⟩
  refine ⟨!i, !j, ?_⟩
  rw [sheetSide_not, sheetSide_not]
  refine eq_empty_iff_forall_notMem.mpr ?_
  rintro x ⟨hx, hxi, hxj⟩
  exact (hp hx).elim (fun h ↦ hxi (interior_subset h)) (fun h ↦ hxj (interior_subset h))

omit [TopologicalSpace E] in
private theorem sheetSide_error {P Q : Set E} {x : E} {i : Bool}
    (hp : x ∈ sheetSide P i) (hq : x ∉ sheetSide Q i) : x ∈ P ∆ Q := by
  cases i with
  | true => exact Or.inl ⟨hp, hq⟩
  | false => exact Or.inr ⟨not_not.mp hq, hp⟩

variable [MeasurableSpace E]

/-- With a regular open representative of the second phase, the excluded
quadrant gives nesting after the appropriate choices of sides. -/
public theorem sheetSide_subset_of_null_inter {μ : Measure E} [μ.IsOpenPosMeasure]
    {i j : Bool} (hU : IsOpen U) (hB : IsOpen B) (hReg : interior (closure B) = B)
    (hnull : μ (U ∩ (sheetSide A i ∩ sheetSide B j)) = 0) :
    U ∩ interior (sheetSide A i) ⊆ interior (sheetSide B (!j)) := by
  have hd : Disjoint (U ∩ interior (sheetSide A i)) (interior (sheetSide B j)) := by
    refine disjoint_left.mpr ?_
    rintro z ⟨hz, hi⟩ hj
    have hN : U ∩ (sheetSide A i ∩ sheetSide B j) ∈ 𝓝 z :=
      inter_mem (hU.mem_nhds hz) (inter_mem (mem_interior_iff_mem_nhds.mp hi)
        (mem_interior_iff_mem_nhds.mp hj))
    exact (Measure.measure_pos_of_mem_nhds μ hN).ne' hnull
  have h := (hd.closure_right (hU.inter isOpen_interior)).subset_compl_right
  rw [← interior_compl, ← closure_compl, ← sheetSide_not] at h
  cases j <;> simpa only [sheetSide, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ite_true, ite_false, closure_compl, hB.interior_eq, hReg] using h

variable [TopologicalSpace M] {l : Filter ι} [l.NeBot]

/-- When the two relative frontiers are images of disjoint connected
material disks in the same embedding, convergence of the regions in
volume suffices to rule out a crossing of their limiting open sides.
No convergence of the parametrizations or their derivatives is required. -/
public theorem exists_null_sheetSide_inter_of_embedded_disk_limits
    (μ : Measure E) (hU : IsPreconnected U)
    {η : ι → M → E} {a b : ι → Set M} {P Q : ι → Set E}
    (hdisks : ∀ᶠ k in l, Continuous (η k) ∧ Injective (η k) ∧
      IsConnected (a k) ∧ IsConnected (b k) ∧ Disjoint (a k) (b k) ∧
      η k '' a k = U ∩ frontier (P k) ∧ η k '' b k = U ∩ frontier (Q k))
    (hP : Tendsto (fun k ↦ μ (U ∩ (A ∆ P k))) l (𝓝 0))
    (hQ : Tendsto (fun k ↦ μ (U ∩ (B ∆ Q k))) l (𝓝 0)) :
    ∃ i j, μ (U ∩ (sheetSide A i ∩ sheetSide B j)) = 0 := by
  have hSum := hP.add hQ
  rw [zero_add] at hSum
  by_contra! hpos
  have hsmall : ∀ᶠ k in l, ∀ i j,
      μ (U ∩ (A ∆ P k)) + μ (U ∩ (B ∆ Q k)) < μ (U ∩ (sheetSide A i ∩ sheetSide B j)) :=
    eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦
      hSum.eventually_lt tendsto_const_nhds (pos_iff_ne_zero.mpr (hpos i j))
  obtain ⟨k, ⟨hc, he, ha, hb, hd, heA, heB⟩, hs⟩ := (hdisks.and hsmall).exists
  have hA := ha.image (η k) hc.continuousOn
  have hB := hb.image (η k) hc.continuousOn
  have hAB := disjoint_image_of_injective he hd
  rw [heA] at hA hAB
  rw [heB] at hB hAB
  obtain ⟨i, j, hEmpty⟩ := exists_empty_sheetSide_inter_of_disjoint_frontiers
    hU hA hB.isPreconnected hAB
  have hsub : U ∩ (sheetSide A i ∩ sheetSide B j) ⊆ U ∩ (A ∆ P k) ∪ U ∩ (B ∆ Q k) := by
    rintro x ⟨hx, hi, hj⟩
    by_cases hp : x ∈ sheetSide (P k) i
    · have hq : x ∉ sheetSide (Q k) j := fun h ↦
        eq_empty_iff_forall_notMem.mp hEmpty x ⟨hx, hp, h⟩
      exact .inr ⟨hx, sheetSide_error hj hq⟩
    · exact .inl ⟨hx, sheetSide_error hi hp⟩
  exact (hs i j).not_ge ((measure_mono hsub).trans (measure_union_le _ _))

end Separation

section Signs

variable [TopologicalSpace E]

private def strictSide (i : Bool) (r : ℝ) : Prop := if i then r < 0 else 0 < r

private theorem strictSide_eventually {φ : E → ℝ} {z : E} {i : Bool}
    (hc : ContinuousAt φ z) (h : strictSide i (φ z)) :
    ∀ᶠ y in 𝓝 z, strictSide i (φ y) := by
  cases i with
  | true => exact hc.eventually_lt continuousAt_const h
  | false => exact continuousAt_const.eventually_lt hc h

private theorem sheetSide_mem_nhds {A : Set E} {φ : E → ℝ} {z : E} {i : Bool}
    (hA : ∀ᶠ y in 𝓝 z, y ∈ A ↔ φ y < 0) (hc : ContinuousAt φ z)
    (h : strictSide i (φ z)) : sheetSide A i ∈ 𝓝 z := by
  filter_upwards [hA, strictSide_eventually hc h] with y hy hs
  cases i with
  | true => exact hy.mpr hs
  | false => exact fun ha ↦ (not_lt.mpr (le_of_lt (show 0 < φ y from hs))) (hy.mp ha)

private theorem isLocalExtr_of_missing_side {φ : E → ℝ} {z : E} {i : Bool} (hφ : φ z = 0)
    (h : ∀ᶠ y in 𝓝 z, ¬ strictSide i (φ y)) : IsLocalExtr φ z := by
  cases i with
  | true => exact .inl (h.mono fun _ hy ↦ hφ.symm ▸ le_of_not_gt hy)
  | false => exact .inr (h.mono fun _ hy ↦ hφ.symm ▸ le_of_not_gt hy)

end Signs

section Contact

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ V] in
/-- If two regular phases cannot occupy one of the four open quadrants,
then the second defining function has a local extremum on the first
sheet at any contact. This uses the nonzero differential of the first
defining function throughout a sufficiently small neighbourhood. -/
public theorem isLocalExtr_of_null_sheetSide_inter [MeasurableSpace E]
    {μ : Measure E} [μ.IsOpenPosMeasure] {U A B : Set E} {i j : Bool}
    (hnull : μ (U ∩ (sheetSide A i ∩ sheetSide B j)) = 0)
    {X : V → E} {x : V} {φ ψ : E → ℝ} (hU : U ∈ 𝓝 (X x))
    (hA : ∀ᶠ y in 𝓝 (X x), y ∈ A ↔ φ y < 0)
    (hB : ∀ᶠ y in 𝓝 (X x), y ∈ B ↔ ψ y < 0)
    (hφ : ContDiffAt ℝ 1 φ (X x)) (hψ : ContDiffAt ℝ 1 ψ (X x))
    (hReg : fderiv ℝ φ (X x) ≠ 0)
    (hX : ContinuousAt X x) (hSheet : ∀ᶠ w in 𝓝 x, φ (X w) = 0) (hMeet : ψ (X x) = 0) :
    IsLocalExtr (ψ ∘ X) x := by
  have hNo : ∀ᶠ z in 𝓝 (X x), strictSide j (ψ z) → ¬ strictSide i (φ z) := by
    filter_upwards [eventually_eventually_nhds.mpr (show ∀ᶠ y in 𝓝 (X x), y ∈ U from hU),
      hA.eventually_nhds, hB.eventually_nhds, hφ.eventually (by simp),
      hψ.eventually (by simp)] with z hz ha hb hc hd
    intro hj hi
    have hN : U ∩ (sheetSide A i ∩ sheetSide B j) ∈ 𝓝 z :=
      inter_mem hz (inter_mem (sheetSide_mem_nhds ha hc.continuousAt hi)
        (sheetSide_mem_nhds hb hd.continuousAt hj))
    exact (Measure.measure_pos_of_mem_nhds μ hN).ne' hnull
  have hNe := (hφ.continuousAt_fderiv (by decide)).eventually_ne hReg
  apply isLocalExtr_of_missing_side (φ := ψ ∘ X) (z := x) (i := j) hMeet
  filter_upwards [hSheet, hX.tendsto.eventually hNo.eventually_nhds,
    hX.tendsto.eventually hNe, hX.tendsto.eventually (hψ.eventually (by simp))] with w hw hn hr hc
  intro hSide
  have hMiss : ∀ᶠ z in 𝓝 (X w), ¬ strictSide i (φ z) :=
    (strictSide_eventually hc.continuousAt hSide).mp hn
  exact hr (isLocalExtr_of_missing_side hw hMiss).fderiv_eq_zero

/-- At a regular codimension-one contact of limits of disjoint embedded
disks, the image of the sheet differential is the tangent hyperplane
of the other sheet. This conclusion allows distinct material visits. -/
public theorem tangent_eq_of_embedded_disk_limits
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [TopologicalSpace M]
    {l : Filter ι} [l.NeBot] (μ : Measure E) [μ.IsOpenPosMeasure]
    {U A B : Set E} (hU : IsPreconnected U)
    {η : ι → M → E} {a b : ι → Set M} {P Q : ι → Set E}
    (hdisks : ∀ᶠ k in l, Continuous (η k) ∧ Injective (η k) ∧
      IsConnected (a k) ∧ IsConnected (b k) ∧ Disjoint (a k) (b k) ∧
      η k '' a k = U ∩ frontier (P k) ∧ η k '' b k = U ∩ frontier (Q k))
    (hP : Tendsto (fun k ↦ μ (U ∩ (A ∆ P k))) l (𝓝 0))
    (hQ : Tendsto (fun k ↦ μ (U ∩ (B ∆ Q k))) l (𝓝 0))
    (hdim : Module.finrank ℝ V + 1 = Module.finrank ℝ E)
    {X : V → E} {x : V} {φ ψ : E → ℝ} (hx : U ∈ 𝓝 (X x))
    (hA : ∀ᶠ y in 𝓝 (X x), y ∈ A ↔ φ y < 0)
    (hB : ∀ᶠ y in 𝓝 (X x), y ∈ B ↔ ψ y < 0)
    (hφ : ContDiffAt ℝ 1 φ (X x)) (hψ : ContDiffAt ℝ 1 ψ (X x))
    (hφreg : fderiv ℝ φ (X x) ≠ 0) (hψreg : fderiv ℝ ψ (X x) ≠ 0)
    (hX : DifferentiableAt ℝ X x) (hImm : Injective (fderiv ℝ X x))
    (hSheet : ∀ᶠ w in 𝓝 x, φ (X w) = 0) (hMeet : ψ (X x) = 0) :
    LinearMap.range (fderiv ℝ X x).toLinearMap = LinearMap.ker (fderiv ℝ ψ (X x)).toLinearMap := by
  obtain ⟨i, j, hnull⟩ := exists_null_sheetSide_inter_of_embedded_disk_limits μ hU hdisks hP hQ
  have hExt := isLocalExtr_of_null_sheetSide_inter hnull hx hA hB hφ hψ hφreg
    hX.continuousAt hSheet hMeet
  have hD := hExt.fderiv_eq_zero
  rw [fderiv_comp x (hψ.differentiableAt (by decide)) hX] at hD
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨v, rfl⟩
    exact DFunLike.congr_fun hD v
  · have hne : (fderiv ℝ ψ (X x)).toLinearMap ≠ 0 :=
      fun h ↦ hψreg (ContinuousLinearMap.coe_injective h)
    rw [LinearMap.finrank_range_of_inj (show Injective (fderiv ℝ X x).toLinearMap from hImm)]
    exact Nat.add_right_cancel (hdim.trans (Module.Dual.finrank_ker_add_one_of_ne_zero hne).symm)

end Contact

end LeanGeometry.Ilmanen1995
