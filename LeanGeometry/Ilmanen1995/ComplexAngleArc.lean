module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Geometry.Euclidean.Angle.Oriented.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Angular measure and angle sums of finite Euclidean sector tilings -/

namespace LeanGeometry.Ilmanen1995

open Complex Function MeasureTheory Set
open scoped BigOperators ComplexConjugate Real

/-- The oriented angle of a positively oriented pair of nonzero
complex rays is in the open half-turn. -/
public theorem arg_pos_and_lt_pi_of_conj_mul_im_pos {a b : ℂ}
    (hab : 0 < (conj a*b).im) : 0 < arg (conj a*b) ∧ arg (conj a*b) < π := by
  have hLe := arg_nonneg_iff.mpr hab.le
  exact ⟨lt_of_le_of_ne hLe (fun he ↦ hab.ne' (arg_eq_zero_iff.mp he.symm).2),
    arg_lt_pi_iff.mpr (Or.inr hab.ne')⟩

private theorem arg_conj_mul_cocycle {a b z : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hz : z ≠ 0) :
    ((arg (conj a*z) + arg (conj z*b) : ℝ) : Real.Angle) = arg (conj a*b) := by
  have hzConj : conj z ≠ 0 := (map_ne_zero _).mpr hz
  have haConj : conj a ≠ 0 := (map_ne_zero _).mpr ha
  rw [Real.Angle.coe_add,← arg_mul_coe_angle (mul_ne_zero haConj hz) (mul_ne_zero hzConj hb)]
  have he : (conj a*z)*(conj z*b) = (normSq z : ℂ)*(conj a*b) := by
    calc
      _ = (z*conj z)*(conj a*b) := by ring
      _ = _ := by rw [mul_conj]
  rw [he,arg_real_mul _ (normSq_pos.mpr hz)]

/-- For a positively oriented endpoint pair, membership of any
nonzero vector in the closed sector is exactly membership of its
relative argument in the closed real interval between the endpoint
arguments. The argument does not wrap within this interval. -/
public theorem conj_mul_im_nonneg_iff_arg_mem_Icc {a b z : ℂ}
    (hab : 0 < (conj a*b).im) (hz : z ≠ 0) :
    (0 ≤ (conj a*z).im ∧ 0 ≤ (conj z*b).im) ↔
      arg (conj a*z) ∈ Icc 0 (arg (conj a*b)) := by
  let : Fact (0 < 2*π) := ⟨Real.two_pi_pos⟩
  have hAB : conj a*b ≠ 0 := by intro he; simp [he] at hab
  have ha : a ≠ 0 := fun he ↦ hAB (by simp [he])
  have hb : b ≠ 0 := fun he ↦ hAB (by simp [he])
  let α := arg (conj a*z)
  let β := arg (conj a*b)
  let γ := arg (conj z*b)
  have hβ : β ∈ Ioo 0 π := arg_pos_and_lt_pi_of_conj_mul_im_pos hab
  have hPhase : ((α+γ : ℝ) : Real.Angle) = β := arg_conj_mul_cocycle ha hb hz
  change _ ↔ α ∈ Icc 0 β
  constructor
  · rintro ⟨h₁,h₂⟩
    have hα : 0 ≤ α := arg_nonneg_iff.mpr h₁
    have hγ : 0 ≤ γ := arg_nonneg_iff.mpr h₂
    have hαpi : α ≤ π := arg_le_pi _
    have hγpi : γ ≤ π := arg_le_pi _
    have hSum : α+γ < 2*π := by
      by_contra! hc
      have he : α+γ = 2*π := by linarith
      rw [he] at hPhase
      have hzB : (β : Real.Angle) = 0 := hPhase.symm.trans (AddCircle.coe_period (2*π))
      exact hβ.1.ne' ((AddCircle.coe_eq_coe_iff_of_mem_Ico
        (show β ∈ Ico 0 (0+2*π) by constructor <;> linarith [Real.pi_pos,hβ.1,hβ.2])
        (show (0 : ℝ) ∈ Ico 0 (0+2*π) by constructor <;> linarith [Real.pi_pos])).mp
        (hzB.trans (AddCircle.coe_zero (2*π)).symm))
    have he : α+γ = β := (AddCircle.coe_eq_coe_iff_of_mem_Ico
      (show α+γ ∈ Ico 0 (0+2*π) by exact ⟨add_nonneg hα hγ,by simpa only [zero_add] using hSum⟩)
      (show β ∈ Ico 0 (0+2*π) by constructor <;> linarith [Real.pi_pos,hβ.1,hβ.2])).mp hPhase
    exact ⟨hα,by linarith⟩
  · intro h
    have h' : ((γ : ℝ) : Real.Angle) = ((β-α : ℝ) : Real.Angle) := by
      rw [Real.Angle.coe_add] at hPhase
      rw [Real.Angle.coe_sub]
      exact eq_sub_of_add_eq (show (γ : Real.Angle) + (α : Real.Angle) = (β : Real.Angle) by
        rw [add_comm]
        exact hPhase)
    have hγ : γ = β-α := (AddCircle.coe_eq_coe_iff_of_mem_Ioc
      (show γ ∈ Ioc (-π) ((-π)+2*π) by simpa only [show -π+2*π = π by ring] using arg_mem_Ioc (conj z*b))
      (show β-α ∈ Ioc (-π) ((-π)+2*π) by constructor <;> linarith [h.1,h.2,hβ.2,Real.pi_pos])).mp h'
    exact ⟨arg_nonneg_iff.mp h.1,arg_nonneg_iff.mp (by change 0 ≤ γ; rw [hγ]; linarith [h.2])⟩

/-- A proper closed argument arc has its actual Lebesgue length
under the period-`2π` Haar normalization. -/
public theorem volume_angle_image_Icc {a b : ℝ} (hwidth : b-a < 2*π) :
    let T := 2*π
    letI : Fact (0 < T) := ⟨Real.two_pi_pos⟩
    (volume : Measure (AddCircle T)) (((↑) : ℝ → AddCircle T) '' Icc a b) =
      ENNReal.ofReal (b-a) := by
  intro T
  let : Fact (0 < T) := ⟨Real.two_pi_pos⟩
  let U := ((↑) : ℝ → AddCircle T) '' Icc a b
  have hSub : Icc a b ⊆ Ioc (b-T) ((b-T)+T) := by
    rintro t ⟨ht₁,ht₂⟩
    exact ⟨by dsimp [T] at *; linarith,by linarith⟩
  have hC : MeasurableSet U :=
    (isCompact_Icc.image (AddCircle.continuous_mk' T)).isClosed.measurableSet
  have hExact : (QuotientAddGroup.mk ⁻¹' U) ∩ Ioc (b-T) ((b-T)+T) = Icc a b := by
    ext t
    constructor
    · rintro ⟨⟨z,hz,he⟩,ht⟩
      exact ((AddCircle.coe_eq_coe_iff_of_mem_Ioc (hSub hz) ht).mp he) ▸ hz
    · intro ht
      exact ⟨⟨t,ht,rfl⟩,hSub ht⟩
  rw [AddCircle.add_projection_respects_measure T (b-T) hC,hExact,Real.volume_Icc]

/-- The physical angular sector on the unit circle is the projection
of the exact argument interval, even when that interval crosses the
chosen representative seam. -/
public theorem angle_mem_closed_sector_iff_mem_arc {a b : ℂ}
    (hab : 0 < (conj a*b).im) (θ : Real.Angle) :
    (0 ≤ (conj a*(θ.toCircle : ℂ)).im ∧ 0 ≤ (conj (θ.toCircle : ℂ)*b).im) ↔
      θ ∈ ((↑) : ℝ → Real.Angle) '' Icc (arg a) (arg a + arg (conj a*b)) := by
  let : Fact (0 < 2*π) := ⟨Real.two_pi_pos⟩
  let z : ℂ := θ.toCircle
  have hz : z ≠ 0 := Circle.coe_ne_zero _
  have hAB : conj a*b ≠ 0 := by intro he; simp [he] at hab
  have ha : a ≠ 0 := fun he ↦ hAB (by simp [he])
  have ha' : conj a ≠ 0 := (map_ne_zero _).mpr ha
  rw [conj_mul_im_nonneg_iff_arg_mem_Icc hab hz]
  let α := arg a
  let δ := arg (conj a*z)
  let β := arg (conj a*b)
  have hβ : 0 < β ∧ β < π := arg_pos_and_lt_pi_of_conj_mul_im_pos hab
  have hRelative : (δ : Real.Angle) = θ - (α : Real.Angle) := by
    change (arg (conj a*z) : Real.Angle) = _
    rw [arg_mul_coe_angle ha' hz,arg_conj_coe_angle]
    change -(α : Real.Angle) + (arg θ.toCircle : Real.Angle) = θ - (α : Real.Angle)
    rw [Real.Angle.arg_toCircle,sub_eq_add_neg,add_comm]
  change δ ∈ Icc 0 β ↔ θ ∈ ((↑) : ℝ → Real.Angle) '' Icc α (α+β)
  constructor
  · intro hd
    refine ⟨α+δ,⟨by linarith [hd.1],by linarith [hd.2]⟩,?_⟩
    rw [Real.Angle.coe_add,hRelative]
    abel
  · rintro ⟨t,ht,he⟩
    have hSub : t-α ∈ Icc 0 β := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hδ : δ = t-α := (AddCircle.coe_eq_coe_iff_of_mem_Ioc
      (show δ ∈ Ioc (-π) ((-π)+2*π) by
        simpa only [show -π+2*π = π by ring] using arg_mem_Ioc (conj a*z))
      (show t-α ∈ Ioc (-π) ((-π)+2*π) by
        constructor <;> linarith [hSub.1,hSub.2,hβ.2,Real.pi_pos])).mp
      (by
        change (δ : Real.Angle) = ((t-α : ℝ) : Real.Angle)
        rw [hRelative,← he,Real.Angle.coe_sub])
    rwa [hδ]

/-- The Haar length of the actual unit-circle sector is the
principal positive angle between its bounding rays. -/
public theorem volume_angles_in_closed_sector {a b : ℂ} (hab : 0 < (conj a*b).im) :
    let T := 2*π
    letI : Fact (0 < T) := ⟨Real.two_pi_pos⟩
    (volume : Measure (AddCircle T))
      {θ : Real.Angle | 0 ≤ (conj a*(θ.toCircle : ℂ)).im ∧
        0 ≤ (conj (θ.toCircle : ℂ)*b).im} = ENNReal.ofReal (arg (conj a*b)) := by
  intro T
  let : Fact (0 < T) := ⟨Real.two_pi_pos⟩
  have hs : {θ : Real.Angle | 0 ≤ (conj a*(θ.toCircle : ℂ)).im ∧
      0 ≤ (conj (θ.toCircle : ℂ)*b).im} =
      ((↑) : ℝ → Real.Angle) '' Icc (arg a) (arg a+arg (conj a*b)) :=
    Set.ext (angle_mem_closed_sector_iff_mem_arc hab)
  have hm := congrArg (fun S : Set Real.Angle ↦ (volume : Measure (AddCircle T)) S) hs
  have hβ := (arg_pos_and_lt_pi_of_conj_mul_im_pos hab).2
  refine hm.trans ?_
  have h := volume_angle_image_Icc (a := arg a) (b := arg a+arg (conj a*b)) (by
    linarith [Real.pi_pos])
  change (volume : Measure (AddCircle (2*π))) (((↑) : ℝ → AddCircle (2*π)) ''
    Icc (arg a) (arg a+arg (conj a*b))) = _
  simpa only [add_sub_cancel_left] using h

private theorem arg_not_boundary_of_im_zero {z : ℂ} (hz : z.im = 0)
    (hpi : arg z < π) : arg z = 0 := by
  by_cases hre : 0 ≤ z.re
  · exact arg_eq_zero_iff.mpr ⟨hre,hz⟩
  · exact (hpi.ne (arg_eq_pi_iff.mpr ⟨lt_of_not_ge hre,hz⟩)).elim

private theorem arc_endpoint_delta {a b z : ℂ} (hab : 0 < (conj a*b).im) (hz : z ≠ 0)
    (h : 0 ≤ (conj a*z).im ∧ 0 ≤ (conj z*b).im) :
    arg (conj a*z)+arg (conj z*b) = arg (conj a*b) := by
  let : Fact (0 < 2*π) := ⟨Real.two_pi_pos⟩
  have hAB : conj a*b ≠ 0 := by intro he; simp [he] at hab
  have ha : a ≠ 0 := fun he ↦ hAB (by simp [he])
  have hb : b ≠ 0 := fun he ↦ hAB (by simp [he])
  let δ := arg (conj a*z)
  let γ := arg (conj z*b)
  let β := arg (conj a*b)
  have hδ : δ ∈ Icc 0 β := (conj_mul_im_nonneg_iff_arg_mem_Icc hab hz).mp h
  have hβ : 0 < β ∧ β < π := arg_pos_and_lt_pi_of_conj_mul_im_pos hab
  have hγ : 0 ≤ γ := arg_nonneg_iff.mpr h.2
  have hγpi : γ ≤ π := arg_le_pi _
  have hPhase : ((δ+γ : ℝ) : Real.Angle) = β := arg_conj_mul_cocycle ha hb hz
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico
    (show δ+γ ∈ Ico 0 (0+2*π) by constructor <;> linarith [hδ.1,hδ.2,hβ.2])
    (show β ∈ Ico 0 (0+2*π) by constructor <;> linarith [hβ.1,hβ.2,Real.pi_pos])).mp hPhase

/-- Only the two physical endpoint directions are lost by passing
from a closed argument sector to its strict part. -/
public theorem angle_closed_sector_sdiff_open_subset_endpoints {a b : ℂ}
    (hab : 0 < (conj a*b).im) :
    {θ : Real.Angle | 0 ≤ (conj a*(θ.toCircle : ℂ)).im ∧
      0 ≤ (conj (θ.toCircle : ℂ)*b).im} \
      {θ : Real.Angle | 0 < (conj a*(θ.toCircle : ℂ)).im ∧
        0 < (conj (θ.toCircle : ℂ)*b).im} ⊆
      {(arg a : Real.Angle), ((arg a+arg (conj a*b) : ℝ) : Real.Angle)} := by
  rintro θ ⟨hc,hn⟩
  let z : ℂ := θ.toCircle
  have hz : z ≠ 0 := Circle.coe_ne_zero _
  have hAB : conj a*b ≠ 0 := by intro he; simp [he] at hab
  have ha : a ≠ 0 := fun he ↦ hAB (by simp [he])
  have ha' : conj a ≠ 0 := (map_ne_zero _).mpr ha
  let α := arg a
  let δ := arg (conj a*z)
  let γ := arg (conj z*b)
  let β := arg (conj a*b)
  have hδ : δ ∈ Icc 0 β := (conj_mul_im_nonneg_iff_arg_mem_Icc hab hz).mp hc
  have hSum : δ+γ = β := arc_endpoint_delta hab hz hc
  have hβ : β < π := (arg_pos_and_lt_pi_of_conj_mul_im_pos hab).2
  have hRelative : (δ : Real.Angle) = θ - (α : Real.Angle) := by
    change (arg (conj a*z) : Real.Angle) = _
    rw [arg_mul_coe_angle ha' hz,arg_conj_coe_angle]
    change -(α : Real.Angle) + (arg θ.toCircle : Real.Angle) = θ - (α : Real.Angle)
    rw [Real.Angle.arg_toCircle,sub_eq_add_neg,add_comm]
  have hArg : θ = ((α+δ : ℝ) : Real.Angle) := by
    rw [Real.Angle.coe_add,hRelative]
    abel
  have hEnds : δ = 0 ∨ δ = β := by
    by_cases h₁ : 0 < (conj a*z).im
    · have h₂ : ¬0 < (conj z*b).im := fun h₂ ↦ hn ⟨h₁,h₂⟩
      have hZero : (conj z*b).im = 0 := le_antisymm (le_of_not_gt h₂) hc.2
      have hGamma : γ = 0 := arg_not_boundary_of_im_zero hZero (by linarith [hδ.1])
      exact Or.inr (by linarith)
    · have hZero : (conj a*z).im = 0 := le_antisymm (le_of_not_gt h₁) hc.1
      exact Or.inl (arg_not_boundary_of_im_zero hZero (hδ.2.trans_lt hβ))
  rcases hEnds with he|he
  · exact mem_insert_iff.mpr (Or.inl (by rw [hArg,he,add_zero]))
  · exact mem_insert_of_mem _ (by rw [hArg,he]; exact mem_singleton _)

/-- Any finite tiling by genuine positive ray sectors has total
principal angle equal to the Haar length of its actual intersection
with the unit circle. Strict sector disjointness suffices because
closed-sector overlaps can occur only at null endpoint sets. -/
public theorem sum_arg_eq_volume_of_raySector_tiling
    {ι : Type*} [Fintype ι] (a b : ι → ℂ) (D : Set ℂ)
    (hPos : ∀ i, 0 < (conj (a i)*b i).im)
    (hCover : (⋃ i, {z : ℂ | 0 ≤ (conj (a i)*z).im ∧ 0 ≤ (conj z*b i).im}) = D)
    (hDis : Pairwise fun i j ↦ Disjoint
      {z : ℂ | 0 < (conj (a i)*z).im ∧ 0 < (conj z*b i).im}
      {z : ℂ | 0 < (conj (a j)*z).im ∧ 0 < (conj z*b j).im}) :
    letI : Fact (0 < 2*π) := ⟨Real.two_pi_pos⟩
    (∑ i, arg (conj (a i)*b i)) =
      ((volume : Measure (AddCircle (2*π))) {θ : Real.Angle | (θ.toCircle : ℂ) ∈ D}).toReal := by
  let : Fact (0 < 2*π) := ⟨Real.two_pi_pos⟩
  let μ : Measure (AddCircle (2*π)) := volume
  let closed (i : ι) := {θ : Real.Angle | 0 ≤ (conj (a i)*(θ.toCircle : ℂ)).im ∧
    0 ≤ (conj (θ.toCircle : ℂ)*b i).im}
  let strict (i : ι) := {θ : Real.Angle | 0 < (conj (a i)*(θ.toCircle : ℂ)).im ∧
    0 < (conj (θ.toCircle : ℂ)*b i).im}
  have hMeas (i : ι) : @MeasurableSet (AddCircle (2*π)) _ (closed i) := by
    have hEq : closed i = ((↑) : ℝ → Real.Angle) '' Icc (arg (a i)) (arg (a i)+arg (conj (a i)*b i)) :=
      Set.ext (angle_mem_closed_sector_iff_mem_arc (hPos i))
    rw [hEq]
    exact (isCompact_Icc.image (AddCircle.continuous_mk' (2*π))).isClosed.measurableSet
  have hPoint (t : ℝ) : μ {(t : Real.Angle)} = 0 := by
    change μ {(t : AddCircle (2*π))} = 0
    simpa only [Icc_self,image_singleton,sub_self,ENNReal.ofReal_zero] using
      volume_angle_image_Icc (a := t) (b := t) (by simpa only [sub_self] using Real.two_pi_pos)
  have hNull (i : ι) : μ (closed i \ strict i) = 0 := by
    have hEnd := angle_closed_sector_sdiff_open_subset_endpoints (hPos i)
    refine measure_mono_null hEnd ?_
    exact measure_union_null (hPoint _) (hPoint _)
  have hMDis : Pairwise (AEDisjoint μ on closed) := by
    intro i j hij
    change μ (closed i ∩ closed j) = 0
    apply measure_mono_null ?_ (measure_union_null (hNull i) (hNull j))
    rintro θ ⟨hi,hj⟩
    by_cases hsi : θ ∈ strict i
    · exact Or.inr ⟨hj,fun hsj ↦ Set.disjoint_left.mp (hDis hij) hsi hsj⟩
    · exact Or.inl ⟨hi,hsi⟩
  have hFull : (⋃ i, closed i) = {θ : Real.Angle | (θ.toCircle : ℂ) ∈ D} := by
    ext θ
    have hEq : (θ.toCircle : ℂ) ∈ (⋃ i, {z : ℂ | 0 ≤ (conj (a i)*z).im ∧ 0 ≤ (conj z*b i).im}) ↔
        (θ.toCircle : ℂ) ∈ D := by rw [hCover]
    constructor
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact hEq.mp (mem_iUnion.mpr ⟨i,hi⟩)
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp (hEq.mpr h)
      exact mem_iUnion.mpr ⟨i,hi⟩
  have hM := measure_iUnion₀ hMDis (fun i ↦ (hMeas i).nullMeasurableSet)
  have hMeasure := (congrArg (fun S : Set Real.Angle ↦ μ S) hFull).symm.trans hM
  rw [tsum_fintype] at hMeasure
  have hEach (i : ι) : μ (closed i) = ENNReal.ofReal (arg (conj (a i)*b i)) :=
    volume_angles_in_closed_sector (hPos i)
  simp only [hEach,← ENNReal.ofReal_sum_of_nonneg
    (fun i _ ↦ (arg_pos_and_lt_pi_of_conj_mul_im_pos (hPos i)).1.le)] at hMeasure
  change _ = (μ {θ : Real.Angle | (θ.toCircle : ℂ) ∈ D}).toReal
  calc
    _ = (ENNReal.ofReal (∑ i, arg (conj (a i)*b i))).toReal :=
      (ENNReal.toReal_ofReal (Finset.sum_nonneg (fun i _ ↦
        (arg_pos_and_lt_pi_of_conj_mul_im_pos (hPos i)).1.le))).symm
    _ = _ := congrArg ENNReal.toReal hMeasure.symm

/-- The angular slice of any closed half-plane through the origin
has length exactly `π` in the period-`2π` normalization. -/
public theorem volume_angles_in_halfPlane {a : ℂ} (ha : a ≠ 0) :
    letI : Fact (0 < 2*π) := ⟨Real.two_pi_pos⟩
    (volume : Measure (AddCircle (2*π)))
      {θ : Real.Angle | 0 ≤ (conj a*(θ.toCircle : ℂ)).im} =
      ENNReal.ofReal π := by
  let : Fact (0 < 2*π) := ⟨Real.two_pi_pos⟩
  let α := arg a
  let S := {θ : Real.Angle | 0 ≤ (conj a*(θ.toCircle : ℂ)).im}
  have hS : S = ((↑) : ℝ → Real.Angle) '' Icc α (α+π) := by
    ext θ
    let z : ℂ := θ.toCircle
    let δ := arg (conj a*z)
    have hz : z ≠ 0 := Circle.coe_ne_zero _
    have ha' : conj a ≠ 0 := (map_ne_zero _).mpr ha
    have hδ : (δ : Real.Angle) = θ - (α : Real.Angle) := by
      change (arg (conj a*z) : Real.Angle) = _
      rw [arg_mul_coe_angle ha' hz,arg_conj_coe_angle]
      change -(α : Real.Angle) + (arg θ.toCircle : Real.Angle) = θ - (α : Real.Angle)
      rw [Real.Angle.arg_toCircle,sub_eq_add_neg,add_comm]
    constructor
    · intro ht
      have hArg₁ : 0 ≤ δ := arg_nonneg_iff.mpr ht
      have hArg₂ : δ ≤ π := arg_le_pi _
      refine ⟨α+δ,⟨by linarith,by linarith⟩,?_⟩
      rw [Real.Angle.coe_add,hδ]
      abel
    · rintro ⟨t,ht,he⟩
      have hDiff : t-α ∈ Ioc (-π) ((-π)+2*π) := by
        constructor <;> linarith [ht.1,ht.2,Real.pi_pos]
      have hEquality : δ = t-α := (AddCircle.coe_eq_coe_iff_of_mem_Ioc
        (show δ ∈ Ioc (-π) ((-π)+2*π) by
          simpa only [show -π+2*π = π by ring] using arg_mem_Ioc (conj a*z)) hDiff).mp
        (by change (δ : Real.Angle) = ((t-α : ℝ) : Real.Angle); rw [hδ,← he,Real.Angle.coe_sub])
      exact arg_nonneg_iff.mp (show 0 ≤ δ by rw [hEquality]; linarith [ht.1])
  have h := volume_angle_image_Icc (a := α) (b := α+π) (by linarith [Real.pi_pos])
  refine (congrArg (fun s : Set Real.Angle ↦ (volume : Measure (AddCircle (2*π))) s) hS).trans ?_
  change (volume : Measure (AddCircle (2*π))) (((↑) : ℝ → AddCircle (2*π)) ''
    Icc α (α+π)) = _
  simpa only [add_sub_cancel_left] using h

/-- The sum of the positive principal angles in a finite tiling of
a closed half-plane by disjoint strict sectors is exactly `π`. -/
public theorem sum_arg_eq_pi_of_raySector_halfPlane_tiling
    {ι : Type*} [Fintype ι] (a b : ι → ℂ) (n : ℂ) (hn : n ≠ 0)
    (hPos : ∀ i, 0 < (conj (a i)*b i).im)
    (hCover : (⋃ i, {z : ℂ | 0 ≤ (conj (a i)*z).im ∧ 0 ≤ (conj z*b i).im}) =
      {z | 0 ≤ (conj n*z).im})
    (hDis : Pairwise fun i j ↦ Disjoint
      {z : ℂ | 0 < (conj (a i)*z).im ∧ 0 < (conj z*b i).im}
      {z : ℂ | 0 < (conj (a j)*z).im ∧ 0 < (conj z*b j).im}) :
    (∑ i, arg (conj (a i)*b i)) = π := by
  have h := sum_arg_eq_volume_of_raySector_tiling a b _ hPos hCover hDis
  exact h.trans ((congrArg ENNReal.toReal (volume_angles_in_halfPlane hn)).trans
    (ENNReal.toReal_ofReal Real.pi_pos.le))

/-- The sum of the positive principal angles in a finite tiling of
the whole plane by disjoint strict sectors is exactly `2π`. -/
public theorem sum_arg_eq_two_pi_of_raySector_plane_tiling
    {ι : Type*} [Fintype ι] (a b : ι → ℂ)
    (hPos : ∀ i, 0 < (conj (a i)*b i).im)
    (hCover : (⋃ i, {z : ℂ | 0 ≤ (conj (a i)*z).im ∧ 0 ≤ (conj z*b i).im}) = univ)
    (hDis : Pairwise fun i j ↦ Disjoint
      {z : ℂ | 0 < (conj (a i)*z).im ∧ 0 < (conj z*b i).im}
      {z : ℂ | 0 < (conj (a j)*z).im ∧ 0 < (conj z*b j).im}) :
    (∑ i, arg (conj (a i)*b i)) = 2*π := by
  let : Fact (0 < 2*π) := ⟨Real.two_pi_pos⟩
  have h := sum_arg_eq_volume_of_raySector_tiling a b _ hPos hCover hDis
  have hU : {θ : Real.Angle | (θ.toCircle : ℂ) ∈ (univ : Set ℂ)} = univ :=
    eq_univ_of_forall (fun _ ↦ mem_univ _)
  have hVol := congrArg (fun s : Set Real.Angle ↦ (volume : Measure (AddCircle (2*π))) s) hU
  exact h.trans ((congrArg ENNReal.toReal (hVol.trans (AddCircle.measure_univ (2*π)))).trans
    (ENNReal.toReal_ofReal Real.two_pi_pos.le))

/-- The measured sector length is the ordinary Euclidean angle, when
the two genuinely oriented rays bound less than one half-turn. -/
public theorem complex_angle_eq_positive_sector_argument {a b : ℂ} (hab : 0 < (conj a*b).im) :
    InnerProductGeometry.angle a b = arg (conj a*b) := by
  let : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩
  have hAB : conj a*b ≠ 0 := by intro he; simp [he] at hab
  have ha : a ≠ 0 := fun he ↦ hAB (by simp [he])
  have hb : b ≠ 0 := fun he ↦ hAB (by simp [he])
  rw [Complex.orientation.angle_eq_abs_oangle_toReal ha hb,Complex.oangle,
    arg_coe_angle_toReal_eq_arg,abs_of_pos (arg_pos_and_lt_pi_of_conj_mul_im_pos hab).1]

end LeanGeometry.Ilmanen1995
