module

public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Homeomorph.Lemmas

/-! # Uniform injectivity near a compact zero section -/

namespace LeanGeometry.Ilmanen1995

open Set Function Topology
open scoped unitInterval

variable {B X : Type*} [TopologicalSpace B] [CompactSpace B]
  [TopologicalSpace X] [T2Space X]

/-- For a continuous strip map, injectivity on the compact zero section
and local injectivity around that section imply injectivity on a
uniform closed strip of positive thickness. -/
public theorem exists_thin_strip_injOn_of_zero_section
    (f : B × I → X) (hf : Continuous f)
    (hZero : Injective (fun b ↦ f (b,0)))
    (hLocal : ∀ b : B, ∃ W : Set (B × I), IsOpen W ∧ (b,0) ∈ W ∧ InjOn f W) :
    ∃ a : I, 0 < a ∧ a < 1 ∧ InjOn f ((univ : Set B) ×ˢ Iic a) := by
  let S := B × I
  let C : Set (S × S) := {z | f z.1 = f z.2}
  let G : Set (S × S) := ⋃ W : {W : Set S // IsOpen W ∧ InjOn f W}, W.val ×ˢ W.val
  let K := C ∩ Gᶜ
  let time (z : S × S) := max z.1.2 z.2.2
  have hC : IsClosed C := isClosed_eq (hf.comp continuous_fst) (hf.comp continuous_snd)
  have hG : IsOpen G := isOpen_iUnion fun W ↦ W.property.1.prod W.property.1
  have hK : IsCompact K := (hC.inter hG.isClosed_compl).isCompact
  have hTime : Continuous time := continuous_fst.snd.max continuous_snd.snd
  have hN : (0 : I) ∉ time '' K := by
    rintro ⟨⟨⟨b,s⟩,⟨c,t⟩⟩,⟨hEq,hBad⟩,hz⟩
    change max s t = 0 at hz
    have hs : s = 0 := eq_of_le_of_ge (hz ▸ le_max_left s t) s.property.1
    have ht : t = 0 := eq_of_le_of_ge (hz ▸ le_max_right s t) t.property.1
    subst s t
    have hbc : b = c := hZero hEq
    subst c
    obtain ⟨W,hW,hB,hInj⟩ := hLocal b
    exact hBad (mem_iUnion.mpr ⟨⟨W,hW,hInj⟩,hB,hB⟩)
  obtain ⟨r,hr,hSmall⟩ := Metric.mem_nhds_iff.mp ((hK.image hTime).isClosed.isOpen_compl.mem_nhds hN)
  let d := min r 1 / 2
  have hMin : 0 < min r 1 := lt_min hr zero_lt_one
  have hd : 0 < d := half_pos hMin
  have hdR : d < r := (half_lt_self hMin).trans_le (min_le_left _ _)
  have hd1 : d < 1 := (half_lt_self hMin).trans_le (min_le_right _ _)
  let a : I := ⟨d,hd.le,hd1.le⟩
  refine ⟨a,hd,hd1,?_⟩
  intro z hz w hw hEq
  have hNo : (z,w) ∉ K := by
    intro hPair
    have hTimeSmall : time (z,w) ∈ Metric.ball (0 : I) r := by
      change dist (time (z,w)).val (0 : ℝ) < r
      rw [Real.dist_0_eq_abs,abs_of_nonneg (time (z,w)).property.1]
      have ht : time (z,w) ≤ a := max_le hz.2 hw.2
      exact lt_of_le_of_lt ht hdR
    exact hSmall hTimeSmall ⟨(z,w),hPair,rfl⟩
  have hGood : (z,w) ∈ G := by
    by_contra h
    exact hNo ⟨hEq,h⟩
  obtain ⟨W,hzW,hwW⟩ := mem_iUnion.mp hGood
  exact W.property.2 hzW hwW hEq

/-- The chosen uniform closed strip is genuinely embedded. -/
public theorem exists_thin_strip_closedEmbedding_of_zero_section
    (f : B × I → X) (hf : Continuous f)
    (hZero : Injective (fun b ↦ f (b,0)))
    (hLocal : ∀ b : B, ∃ W : Set (B × I), IsOpen W ∧ (b,0) ∈ W ∧ InjOn f W) :
    ∃ a : I, 0 < a ∧ a < 1 ∧
      IsClosedEmbedding (fun z : ↥((univ : Set B) ×ˢ Iic a) ↦ f z.val) := by
  obtain ⟨a,ha,ha₁,h⟩ := exists_thin_strip_injOn_of_zero_section f hf hZero hLocal
  let : CompactSpace ↥((univ : Set B) ×ˢ Iic a) := isCompact_iff_compactSpace.mp
    (isCompact_univ.prod isClosed_Iic.isCompact)
  exact ⟨a,ha,ha₁,(hf.comp continuous_subtype_val).isClosedEmbedding
    (fun x y he ↦ Subtype.ext (h x.property y.property he))⟩

end LeanGeometry.Ilmanen1995
