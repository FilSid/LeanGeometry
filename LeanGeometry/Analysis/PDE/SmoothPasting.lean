module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Smooth pasting across initial time

A full matching jet on the time-zero face yields a genuine smooth
extension to the other side. This separates the construction of a
matching jet from the gluing step needed for time regularity in KAWA §3.3.
-/

public section
namespace LeanGeometry
open Set Filter
open scoped ContDiff Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω : Set E} {T : ℝ} {u v : E × ℝ → F}


/-- The two closed half-cylinders share a Taylor field. At time zero each
of its derivatives follows by taking the union of the two within-derivatives. -/
private theorem smooth_of_shared_series {g : E × ℝ → F}
    {S : E × ℝ → FormalMultilinearSeries ℝ (E × ℝ) F}
    (ho : IsOpen Ω)
    (hp : HasFTaylorSeriesUpToOn ∞ g S (Ω ×ˢ Icc 0 T))
    (hn : HasFTaylorSeriesUpToOn ∞ g S (Ω ×ˢ Iic 0)) :
    ContDiffOn ℝ ∞ g (Ω ×ˢ Iio T) := by
  have hd (m : ℕ) (p : E × ℝ) (h : p ∈ Ω ×ˢ Iio T) :
      HasFDerivAt (fun y ↦ S y m) (S p m.succ).curryLeft p := by
    have hm : (m : WithTop ℕ∞) < ∞ := WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m)
    have ht : p.2 < T := h.2
    rcases lt_trichotomy p.2 0 with he | he | he
    · apply (hn.fderivWithin m hm p ⟨h.1, he.le⟩).hasFDerivAt
      exact mem_of_superset ((ho.prod isOpen_Iio).mem_nhds ⟨h.1, he⟩)
        (prod_mono_right Iio_subset_Iic_self)
    · apply ((hn.fderivWithin m hm p ⟨h.1, he.le⟩).union
        (hp.fderivWithin m hm p ⟨h.1, he.ge, ht.le⟩)).hasFDerivAt
      apply mem_of_superset ((ho.prod isOpen_Iio).mem_nhds h)
      intro q hq
      rcases le_total q.2 0 with h' | h'
      · exact Or.inl ⟨hq.1, h'⟩
      · exact Or.inr ⟨hq.1, h', le_of_lt hq.2⟩
    · apply (hp.fderivWithin m hm p ⟨h.1, he.le, ht.le⟩).hasFDerivAt
      exact mem_of_superset ((ho.prod isOpen_Ioo).mem_nhds ⟨h.1, he, ht⟩)
        (prod_mono_right Ioo_subset_Icc_self)
  have hs : HasFTaylorSeriesUpToOn ∞ g S (Ω ×ˢ Iio T) := by
    refine ⟨?_, fun m _ p hx ↦ (hd m p hx).hasFDerivWithinAt,
      fun m _ p hx ↦ (hd m p hx).continuousAt.continuousWithinAt⟩
    intro p hx
    rcases le_total p.2 0 with h | h
    · exact hn.zero_eq p ⟨hx.1, h⟩
    · exact hp.zero_eq p ⟨hx.1, h, le_of_lt hx.2⟩
  exact hs.contDiffOn

/-- A function smooth up to initial time extends across it by a smooth function
with the same full jet on that face. This includes order zero, so the pasted
function agrees with both original values at time zero. -/
theorem contDiffOn_paste_time (ho : IsOpen Ω) (hT : 0 < T)
    (hu : ContDiffOn ℝ ∞ u (Ω ×ˢ Icc 0 T)) (hv : ContDiff ℝ ∞ v)
    (he : ∀ k : ℕ, ∀ x ∈ Ω, iteratedFDerivWithin ℝ k u (Ω ×ˢ Icc 0 T) (x, 0) =
      iteratedFDeriv ℝ k v (x, 0)) :
    ContDiffOn ℝ ∞ (fun p ↦ if p.2 < 0 then v p else u p) (Ω ×ˢ Iio T) := by
  let S := fun p : E × ℝ ↦
    if p.2 < 0 then ftaylorSeries ℝ v p else ftaylorSeriesWithin ℝ u (Ω ×ˢ Icc 0 T) p
  refine smooth_of_shared_series (S := S) ho ?_ ?_
  · have h := hu.ftaylorSeriesWithin (ho.uniqueDiffOn.prod (uniqueDiffOn_Icc hT))
    refine (h.congr (fun p hp ↦ ite_eq_right (not_lt.mpr hp.2.1))).congr_series ?_
    intro m _ p hp
    simp only [S, ite_eq_right (not_lt.mpr hp.2.1)]
  · have h := hv.ftaylorSeries.hasFTaylorSeriesUpToOn (Ω ×ˢ Iic 0)
    refine (h.congr ?_).congr_series ?_
    · rintro ⟨x, t⟩ hp
      have ht : t ≤ 0 := hp.2
      rcases ht.lt_or_eq with ht | rfl
      · exact ite_eq_left ht
      · rw [ite_eq_right (lt_irrefl (0 : ℝ))]
        simpa only [iteratedFDerivWithin_zero_apply, iteratedFDeriv_zero_apply] using
          congrArg (fun b ↦ b (0 : Fin 0 → E × ℝ)) (he 0 x hp.1)
    · rintro m _ ⟨x, t⟩ hp
      have ht : t ≤ 0 := hp.2
      rcases ht.lt_or_eq with ht | rfl
      · simp only [S, ite_eq_left ht]
      · simp only [S, ite_eq_right (lt_irrefl (0 : ℝ))]
        exact (he m x hp.1).symm

end LeanGeometry
