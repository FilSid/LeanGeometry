module

public import LeanGeometry.Ilmanen1995.PeriodicEdgeFaceWalks
public import LeanGeometry.Ilmanen1995.CrossingSectorFaceIncidence
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Bool
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-! # Vertex rays of a subdivided periodic material graph

The labels at a material vertex retain the incident periodic curve and
the direction of traversal on that curve. A degree-two marked point has
two such labels. A crossing of two distinct curves has four.
-/

namespace LeanGeometry.Ilmanen1995

open Equiv Function Set

private theorem periodic_rightNode_injective {ι X : Type*} {n : ι → ℕ}
    (γ : ι → ℝ → X) (p : ∀ i, Fin (n i + 1) → ℝ) (a b : ι → ℝ)
    (hp : ∀ i, StrictMono (p i)) (hStart : ∀ i, p i 0 = a i)
    (hStop : ∀ i, p i (Fin.last (n i)) = b i)
    (hInj : ∀ i, InjOn (γ i) (Ioc (a i) (b i))) (i : ι) :
    Injective (fun j : Fin (n i) ↦ γ i (p i j.succ)) := by
  intro j k h
  have hj (l : Fin (n i)) : p i l.succ ∈ Ioc (a i) (b i) := by
    rw [← hStart i, ← hStop i]
    exact ⟨hp i (Fin.succ_pos l), (hp i).monotone (Fin.le_last _)⟩
  exact Fin.succ_inj.mp ((hp i).injective (hInj i (hj j) (hj k) h))

private theorem exists_periodic_rightNode {ι X : Type*} {n : ι → ℕ}
    (γ : ι → ℝ → X) (p : ∀ i, Fin (n i + 1) → ℝ) (i : ι) (hn : 0 < n i)
    (hClosed : γ i (p i (Fin.last (n i))) = γ i (p i 0))
    {x : X} (hx : x ∈ range (γ i ∘ p i)) :
    ∃ j : Fin (n i), γ i (p i j.succ) = x := by
  obtain ⟨k, hk⟩ := hx
  refine Fin.cases ?_ (fun j hj ↦ ⟨j, hj⟩) k hk
  intro h0
  let j : Fin (n i) := ⟨n i - 1, by omega⟩
  have hLast : j.succ = Fin.last (n i) := Fin.ext (by
    change (n i - 1) + 1 = n i
    omega)
  exact ⟨j, by rw [hLast, hClosed]; exact h0⟩

/-- The actual endpoint fiber at a material vertex is indexed by the curves
marked there and the two parameter directions. This identification includes
the two end-of-period labels at the seam. The Boolean is the arrival-end
label, so false selects the ray of increasing parameter. -/
public theorem exists_periodicEdgeEndFiberEquiv {ι X : Type*} {n : ι → ℕ}
    (γ : ι → ℝ → X) (p : ∀ i, Fin (n i + 1) → ℝ) (a b : ι → ℝ)
    (hn : ∀ i, 0 < n i) (hp : ∀ i, StrictMono (p i))
    (hStart : ∀ i, p i 0 = a i) (hStop : ∀ i, p i (Fin.last (n i)) = b i)
    (hInj : ∀ i, InjOn (γ i) (Ioc (a i) (b i)))
    (hClosed : ∀ i, γ i (b i) = γ i (a i))
    (hNext : ∀ i (j : Fin (n i)), γ i (p i j.succ) =
      γ i (p i (finRotate (n i) j).castSucc))
    (x : X) :
    ∃ label : {d // periodicEdgeEndpoint γ p d = x} ≃
        ({i // x ∈ range (γ i ∘ p i)} × Bool),
      ∀ d, (label d).1.val = d.val.1.1 ∧ (label d).2 = d.val.2 := by
  classical
  let label (d : {d // periodicEdgeEndpoint γ p d = x}) :
      {i // x ∈ range (γ i ∘ p i)} × Bool :=
    (⟨d.val.1.1, ⟨if d.val.2 then d.val.1.2.succ else d.val.1.2.castSucc, by
      cases hs : d.val.2 <;> simpa [periodicEdgeEndpoint, hs] using d.property⟩⟩,
      d.val.2)
  have hBij : Bijective label := by
    constructor
    · intro d f h
      rcases d with ⟨⟨⟨i, j⟩, s⟩, hj⟩
      rcases f with ⟨⟨⟨i', k⟩, t⟩, hk⟩
      have hi : i = i' := congrArg (fun e ↦ e.1.val) h
      have hs : s = t := congrArg Prod.snd h
      subst i'
      subst t
      apply Subtype.ext
      have hInject := periodic_rightNode_injective γ p a b hp hStart hStop hInj i
      cases s
      · change ((⟨i, j⟩, false) : (Σ i, Fin (n i)) × Bool) = (⟨i, k⟩, false)
        change γ i (p i j.castSucc) = x at hj
        change γ i (p i k.castSucc) = x at hk
        have h' (q : Fin (n i)) :
            γ i (p i ((finRotate (n i)).symm q).succ) = γ i (p i q.castSucc) := by
          simpa only [apply_symm_apply] using hNext i ((finRotate (n i)).symm q)
        have hjk : (finRotate (n i)).symm j = (finRotate (n i)).symm k :=
          hInject ((h' j).trans (hj.trans (hk.symm.trans (h' k).symm)))
        rw [(finRotate (n i)).symm.injective hjk]
      · change ((⟨i, j⟩, true) : (Σ i, Fin (n i)) × Bool) = (⟨i, k⟩, true)
        change γ i (p i j.succ) = x at hj
        change γ i (p i k.succ) = x at hk
        rw [hInject (hj.trans hk.symm)]
    · rintro ⟨⟨i, hi⟩, s⟩
      have hc : γ i (p i (Fin.last (n i))) = γ i (p i 0) := by
        rw [hStart, hStop]
        exact hClosed i
      obtain ⟨j, hj⟩ := exists_periodic_rightNode γ p i (hn i) hc hi
      cases s
      · exact ⟨⟨(⟨i, finRotate (n i) j⟩, false), (hNext i j).symm.trans hj⟩, rfl⟩
      · exact ⟨⟨(⟨i, j⟩, true), hj⟩, rfl⟩
  exact ⟨Equiv.ofBijective label hBij, fun d ↦ ⟨rfl, rfl⟩⟩

/-- No triple intersection forces each vertex of the actual endpoint graph
to have valence two or four. The count is of end labels, so seam
occurrences and different curves through the same vertex remain distinct. -/
public theorem periodicEdgeEndFiber_card_eq_two_or_four {ι X : Type*} [Finite ι]
    {n : ι → ℕ} (γ : ι → ℝ → X) (p : ∀ i, Fin (n i + 1) → ℝ)
    (B : ι → Set X) (hNodes : ∀ i, range (γ i ∘ p i) ⊆ B i)
    (hTriple : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → Disjoint (B i) (B j ∩ B k))
    (x : X) (hx : x ∈ range (periodicEdgeEndpoint γ p))
    (label : {d // periodicEdgeEndpoint γ p d = x} ≃
      ({i // x ∈ range (γ i ∘ p i)} × Bool)) :
    Nat.card {d // periodicEdgeEndpoint γ p d = x} = 2 ∨
      Nat.card {d // periodicEdgeEndpoint γ p d = x} = 4 := by
  classical
  let C := {i // x ∈ range (γ i ∘ p i)}
  let : Fintype C := Fintype.ofFinite C
  have hBound : Fintype.card C ≤ 2 := by
    by_contra! h
    let rank := Fintype.equivFin C
    let lift (k : Fin 3) : C := rank.symm (Fin.castLE h k)
    have hInj : Injective lift := rank.symm.injective.comp (Fin.castLE_injective h)
    let i := lift 0
    let j := lift 1
    let k := lift 2
    have hij : i.val ≠ j.val := fun he ↦ (by decide : (0 : Fin 3) ≠ 1)
      (hInj (Subtype.ext he))
    have hik : i.val ≠ k.val := fun he ↦ (by decide : (0 : Fin 3) ≠ 2)
      (hInj (Subtype.ext he))
    have hjk : j.val ≠ k.val := fun he ↦ (by decide : (1 : Fin 3) ≠ 2)
      (hInj (Subtype.ext he))
    exact disjoint_left.mp (hTriple i j k hij hik hjk) (hNodes i i.property)
      ⟨hNodes j j.property, hNodes k k.property⟩
  obtain ⟨d, hd⟩ := hx
  have hPos : 0 < Fintype.card C := Fintype.card_pos_iff.mpr ⟨(label ⟨d, hd⟩).1⟩
  have hCard : Nat.card {d // periodicEdgeEndpoint γ p d = x} = Fintype.card C * 2 := by
    rw [Nat.card_congr label, Nat.card_prod]
    change Nat.card C * Nat.card Bool = _
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    rfl
  omega

private theorem axis_subarcs_not_both_positive {f g : ℝ → ℝ} {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r)
    (hf : ContinuousOn f (Icc 0 l)) (hg : ContinuousOn g (Icc 0 r))
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) (hfl : 0 < f l) (hgr : 0 < g r)
    (hDisj : ∀ u ∈ Ioc 0 l, ∀ v ∈ Ioc 0 r, f u ≠ g v) : False := by
  let w := min (f l) (g r)
  have hw : 0 < w := lt_min hfl hgr
  obtain ⟨u, hu, hfu⟩ := intermediate_value_Icc hl.le hf
    (show w ∈ Icc (f 0) (f l) from ⟨by rw [hf0]; exact hw.le, min_le_left _ _⟩)
  obtain ⟨v, hv, hgv⟩ := intermediate_value_Icc hr.le hg
    (show w ∈ Icc (g 0) (g r) from ⟨by rw [hg0]; exact hw.le, min_le_right _ _⟩)
  have hu0 : 0 < u := lt_of_le_of_ne hu.1 (by
    intro h
    subst u
    exact hw.ne' (hfu.symm.trans hf0))
  have hv0 : 0 < v := lt_of_le_of_ne hv.1 (by
    intro h
    subst v
    exact hw.ne' (hgv.symm.trans hg0))
  exact hDisj u ⟨hu0, hu.2⟩ v ⟨hv0, hv.2⟩ (hfu.trans hgv.symm)

/-- Two continuous embedded arcs on one coordinate axis that share the
origin and have disjoint punctured images occupy opposite rays. Each
parameter here increases away from the vertex, so the argument applies
also when the arcs come from opposite ends of the period interval. -/
public theorem continuous_axis_arcs_opposite_sides {f g : ℝ → ℝ} {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r)
    (hf : ContinuousOn f (Icc 0 l)) (hg : ContinuousOn g (Icc 0 r))
    (hfInj : InjOn f (Icc 0 l)) (hgInj : InjOn g (Icc 0 r))
    (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hDisj : ∀ u ∈ Ioc 0 l, ∀ v ∈ Ioc 0 r, f u ≠ g v) :
    ∃ positive : Bool,
      (∀ u ∈ Ioc 0 l, if positive then 0 < f u else f u < 0) ∧
      (∀ v ∈ Ioc 0 r, if positive then g v < 0 else 0 < g v) := by
  have hpos {q : ℝ → ℝ} {a : ℝ} (hm : StrictMonoOn q (Icc 0 a)) (hq0 : q 0 = 0) :
      ∀ t ∈ Ioc 0 a, 0 < q t := by
    intro t ht
    rw [← hq0]
    exact hm ⟨le_rfl, ht.1.le.trans ht.2⟩ ⟨ht.1.le, ht.2⟩ ht.1
  have hneg {q : ℝ → ℝ} {a : ℝ} (hm : StrictAntiOn q (Icc 0 a)) (hq0 : q 0 = 0) :
      ∀ t ∈ Ioc 0 a, q t < 0 := by
    intro t ht
    rw [← hq0]
    exact hm ⟨le_rfl, ht.1.le.trans ht.2⟩ ⟨ht.1.le, ht.2⟩ ht.1
  rcases hf.strictMonoOn_of_injOn_Icc' hl.le hfInj with hfMono | hfAnti <;>
    rcases hg.strictMonoOn_of_injOn_Icc' hr.le hgInj with hgMono | hgAnti
  · exact False.elim (axis_subarcs_not_both_positive hl hr hf hg hf0 hg0
      (hpos hfMono hf0 l ⟨hl, le_rfl⟩) (hpos hgMono hg0 r ⟨hr, le_rfl⟩) hDisj)
  · exact ⟨true, hpos hfMono hf0, hneg hgAnti hg0⟩
  · exact ⟨false, hneg hfAnti hf0, hpos hgMono hg0⟩
  · have hDisj' : ∀ u ∈ Ioc 0 l, ∀ v ∈ Ioc 0 r, -f u ≠ -g v :=
      fun u hu v hv hn ↦ hDisj u hu v hv (neg_injective hn)
    exact False.elim (axis_subarcs_not_both_positive hl hr hf.neg hg.neg
      (by simp [hf0]) (by simp [hg0])
      (neg_pos.mpr (hneg hfAnti hf0 l ⟨hl, le_rfl⟩))
      (neg_pos.mpr (hneg hgAnti hg0 r ⟨hr, le_rfl⟩)) hDisj')

/-- The actual point on the chart ray at its longitudinal coordinate. -/
@[expose] public def crossingChartAxisPoint (vertical : Bool) (t : ℝ) : ℝ × ℝ :=
  if vertical then (0, t) else (t, 0)

/-- Every endpoint of an actual embedded parameter interval admits a
short inward parameter arc in any prescribed open neighborhood. The
positive parameters map to the original open edge. The left endpoint
uses the increasing parameter and the right endpoint uses the decreasing
parameter, including the two separate endpoint copies at a period seam. -/
public theorem exists_inward_arc_of_embedded_edge_endpoint {X : Type*} [TopologicalSpace X]
    (γ : ℝ → X) (hγ : Continuous γ) {a b : ℝ} (hab : a < b) (hInj : InjOn γ (Icc a b))
    {U : Set X} (hU : IsOpen U) (atEnd : Bool) (hUend : γ (if atEnd then b else a) ∈ U) :
    let arc := fun t : ℝ ↦ γ (if atEnd then b - t else a + t)
    ∃ δ : ℝ, 0 < δ ∧ arc 0 = γ (if atEnd then b else a) ∧
      ContinuousOn arc (Icc 0 δ) ∧ InjOn arc (Icc 0 δ) ∧ MapsTo arc (Icc 0 δ) U ∧
      arc '' Ioc 0 δ ⊆ γ '' Ioo a b := by
  let param (t : ℝ) := if atEnd then b - t else a + t
  let arc := γ ∘ param
  have h0 : arc 0 = γ (if atEnd then b else a) := by cases atEnd <;> simp [arc, param]
  have hCont : Continuous param := by
    cases atEnd
    · exact continuous_const.add continuous_id
    · exact continuous_const.sub continuous_id
  have hInjParam : Injective param := by
    intro t s h
    cases atEnd
    · change a + t = a + s at h
      linarith
    · change b - t = b - s at h
      linarith
  have hContArc := hγ.comp hCont
  have hUn : IsOpen (arc ⁻¹' U) := hU.preimage hContArc
  have hUn0 : (0 : ℝ) ∈ arc ⁻¹' U := show arc 0 ∈ U from h0.symm ▸ hUend
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp hUn 0 hUn0
  let δ := min (r / 2) ((b - a) / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδr : δ < r := (min_le_left _ _).trans_lt (by linarith)
  have hδab : δ < b - a := (min_le_right _ _).trans_lt (by linarith)
  have hParam (t : ℝ) (ht : t ∈ Icc 0 δ) : param t ∈ Icc a b := by
    obtain ⟨ht0, htδ⟩ := ht
    cases atEnd
    · change a ≤ a + t ∧ a + t ≤ b
      exact ⟨by linarith, by linarith⟩
    · change a ≤ b - t ∧ b - t ≤ b
      exact ⟨by linarith, by linarith⟩
  refine ⟨δ, hδ, h0, hContArc.continuousOn, ?_, ?_, ?_⟩
  · intro t ht s hs hts
    exact hInjParam (hInj (hParam _ ht) (hParam _ hs) hts)
  · intro t ht
    apply hBall
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact ht.2.trans_lt hδr
  · rintro _ ⟨t, ⟨ht0, htδ⟩, rfl⟩
    refine ⟨param t, ?_, rfl⟩
    cases atEnd
    · change a < a + t ∧ a + t < b
      exact ⟨by linarith, by linarith⟩
    · change a < b - t ∧ b - t < b
      exact ⟨by linarith, by linarith⟩

/-- Each of two actual embedded material subarcs supplies a representative
on its own chart ray. Their meeting point is the chart origin and their
punctured material images are disjoint. The two representatives lie on
opposite rays of the same axis. -/
public theorem exists_opposite_chart_ray_representatives {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X (ℝ × ℝ)) {R l r : ℝ} (hTarget : e.target ⊆ Ioo (-R) R ×ˢ Ioo (-R) R)
    (vertical : Bool) (α β : ℝ → X) (hl : 0 < l) (hr : 0 < r)
    (hα : ContinuousOn α (Icc 0 l)) (hβ : ContinuousOn β (Icc 0 r))
    (hiα : InjOn α (Icc 0 l)) (hiβ : InjOn β (Icc 0 r))
    (hsα : MapsTo α (Icc 0 l) e.source) (hsβ : MapsTo β (Icc 0 r) e.source)
    (hα0 : e (α 0) = (0, 0)) (hβ0 : e (β 0) = (0, 0))
    (haα : ∀ t ∈ Icc 0 l, if vertical then (e (α t)).1 = 0 else (e (α t)).2 = 0)
    (haβ : ∀ t ∈ Icc 0 r, if vertical then (e (β t)).1 = 0 else (e (β t)).2 = 0)
    (hDisj : Disjoint (α '' Ioc 0 l) (β '' Ioc 0 r)) :
    ∃ positive : Bool,
      (∃ u ∈ crossingOpenHalf R positive, e.symm (crossingChartAxisPoint vertical u) ∈ α '' Ioc 0 l) ∧
      (∃ v ∈ crossingOpenHalf R (!positive), e.symm (crossingChartAxisPoint vertical v) ∈ β '' Ioc 0 r) := by
  let coord (z : ℝ × ℝ) := if vertical then z.2 else z.1
  have hCoord : Continuous coord := by
    cases vertical
    · exact continuous_fst
    · exact continuous_snd
  have hZero : coord (0, 0) = 0 := by cases vertical <;> rfl
  have hRepr (z : ℝ × ℝ) (hz : if vertical then z.1 = 0 else z.2 = 0) :
      crossingChartAxisPoint vertical (coord z) = z := by
    rcases z with ⟨x, y⟩
    cases vertical
    · change y = 0 at hz
      rw [hz]
      rfl
    · change x = 0 at hz
      rw [hz]
      rfl
  have hInj (γ : ℝ → X) {a : ℝ} (hγ : InjOn γ (Icc 0 a))
      (hs : MapsTo γ (Icc 0 a) e.source)
      (ha : ∀ t ∈ Icc 0 a, if vertical then (e (γ t)).1 = 0 else (e (γ t)).2 = 0) :
      InjOn (coord ∘ e ∘ γ) (Icc 0 a) := by
    intro u hu v hv heq
    apply hγ hu hv (e.injOn (hs hu) (hs hv) ?_)
    exact (hRepr _ (ha u hu)).symm.trans
      ((congrArg (crossingChartAxisPoint vertical) heq).trans (hRepr _ (ha v hv)))
  have hScalarDisj : ∀ u ∈ Ioc 0 l, ∀ v ∈ Ioc 0 r, (coord ∘ e ∘ α) u ≠ (coord ∘ e ∘ β) v := by
    intro u hu v hv heq
    have h' : e (α u) = e (β v) :=
      (hRepr _ (haα u (Ioc_subset_Icc_self hu))).symm.trans
        ((congrArg (crossingChartAxisPoint vertical) heq).trans (hRepr _ (haβ v (Ioc_subset_Icc_self hv))))
    have h'' := e.injOn (hsα (Ioc_subset_Icc_self hu)) (hsβ (Ioc_subset_Icc_self hv)) h'
    exact disjoint_left.mp hDisj (mem_image_of_mem α hu) (h'' ▸ mem_image_of_mem β hv)
  have hCont (γ : ℝ → X) {a : ℝ} (hγ : ContinuousOn γ (Icc 0 a))
      (hs : MapsTo γ (Icc 0 a) e.source) : ContinuousOn (coord ∘ e ∘ γ) (Icc 0 a) :=
    hCoord.comp_continuousOn (e.continuousOn.comp hγ hs)
  obtain ⟨positive, hLeft, hRight⟩ := continuous_axis_arcs_opposite_sides hl hr
    (hCont α hα hsα) (hCont β hβ hsβ) (hInj α hiα hsα haα) (hInj β hiβ hsβ haβ)
    (show coord (e (α 0)) = 0 by rw [hα0, hZero])
    (show coord (e (β 0)) = 0 by rw [hβ0, hZero]) hScalarDisj
  have hBound (z : ℝ × ℝ) (hz : z ∈ e.target) : coord z ∈ Ioo (-R) R := by
    cases vertical
    · exact (hTarget hz).1
    · exact (hTarget hz).2
  have hSample (γ : ℝ → X) {a : ℝ} (ha : 0 < a)
      (hs : MapsTo γ (Icc 0 a) e.source)
      (hAxis : ∀ t ∈ Icc 0 a, if vertical then (e (γ t)).1 = 0 else (e (γ t)).2 = 0)
      (s : Bool) (hSign : if s then 0 < coord (e (γ a)) else coord (e (γ a)) < 0) :
      ∃ u ∈ crossingOpenHalf R s, e.symm (crossingChartAxisPoint vertical u) ∈ γ '' Ioc 0 a := by
    have hSource := hs (right_mem_Icc.mpr ha.le)
    have hI := hBound _ (e.map_source hSource)
    refine ⟨coord (e (γ a)), ?_, a, ⟨ha, le_rfl⟩, ?_⟩
    · cases s
      · exact ⟨hI.1, hSign⟩
      · exact ⟨hSign, hI.2⟩
    · rw [hRepr _ (hAxis a (right_mem_Icc.mpr ha.le)), e.left_inv hSource]
  refine ⟨positive, hSample α hl hsα haα positive (hLeft l ⟨hl, le_rfl⟩),
    hSample β hr hsβ haβ (!positive) ?_⟩
  cases positive <;> exact hRight r ⟨hr, le_rfl⟩

/-- Two actual embedded graph edges through the chart origin have
opposite ray representatives when they lie on one axis and have disjoint
open edges. This applies also when their endpoints are represented by
opposite ends of a closed parameter period. -/
public theorem exists_opposite_chart_rays_of_embedded_edge_endpoints {X : Type*}
    [TopologicalSpace X] (e : OpenPartialHomeomorph X (ℝ × ℝ)) {R : ℝ}
    (hTarget : e.target ⊆ Ioo (-R) R ×ˢ Ioo (-R) R) (vertical : Bool)
    (γ : Bool → ℝ → X) (a b : Bool → ℝ) (atEnd : Bool → Bool)
    (hab : ∀ k, a k < b k) (hCont : ∀ k, Continuous (γ k))
    (hInj : ∀ k, InjOn (γ k) (Icc (a k) (b k)))
    (hSource : ∀ k, γ k (if atEnd k then b k else a k) ∈ e.source)
    (hCenter : ∀ k, e (γ k (if atEnd k then b k else a k)) = (0, 0))
    (hAxis : ∀ k y, y ∈ γ k '' Ioo (a k) (b k) → y ∈ e.source →
      (if vertical then (e y).1 = 0 else (e y).2 = 0))
    (hDisj : Disjoint (γ false '' Ioo (a false) (b false)) (γ true '' Ioo (a true) (b true))) :
    ∃ positive : Bool,
      (∃ u ∈ crossingOpenHalf R positive,
        e.symm (crossingChartAxisPoint vertical u) ∈ γ false '' Ioo (a false) (b false)) ∧
      (∃ v ∈ crossingOpenHalf R (!positive),
        e.symm (crossingChartAxisPoint vertical v) ∈ γ true '' Ioo (a true) (b true)) := by
  let arc (k : Bool) (t : ℝ) := γ k (if atEnd k then b k - t else a k + t)
  choose δ hδ hEnd hArcCont hArcInj hArcSrc hPunct using fun k ↦
    exists_inward_arc_of_embedded_edge_endpoint (γ k) (hCont k) (hab k) (hInj k)
      e.open_source (atEnd k) (hSource k)
  have hOrigin (k : Bool) : e (arc k 0) = (0, 0) :=
    (congrArg e (hEnd k)).trans (hCenter k)
  have hArcAxis (k : Bool) (t : ℝ) (ht : t ∈ Icc 0 (δ k)) :
      if vertical then (e (arc k t)).1 = 0 else (e (arc k t)).2 = 0 := by
    by_cases he : t = 0
    · rw [he, hOrigin]
      cases vertical <;> rfl
    · have hMem : arc k t ∈ γ k '' Ioo (a k) (b k) :=
        hPunct k (mem_image_of_mem _ ⟨lt_of_le_of_ne ht.1 (Ne.symm he), ht.2⟩)
      exact hAxis k _ hMem (hArcSrc k ht)
  obtain ⟨s, ⟨u, hu, hU⟩, ⟨v, hv, hV⟩⟩ :=
    exists_opposite_chart_ray_representatives e hTarget vertical (arc false) (arc true)
      (hδ false) (hδ true) (hArcCont false) (hArcCont true) (hArcInj false) (hArcInj true)
      (hArcSrc false) (hArcSrc true) (hOrigin false) (hOrigin true) (hArcAxis false) (hArcAxis true)
      (hDisj.mono (hPunct false) (hPunct true))
  exact ⟨s, ⟨u, hu, hPunct false hU⟩, ⟨v, hv, hPunct true hV⟩⟩

/-- Given an axis label and a parameter-end label for each actual end,
opposite representative pairs convert them into all four rectangular
chart ray labels. The axis of each end is preserved. -/
public theorem exists_crossing_chart_ray_labels {D X : Type*} [TopologicalSpace X]
    (endLabel : D ≃ Bool × Bool) (e : OpenPartialHomeomorph X (ℝ × ℝ)) (R : ℝ)
    (I : D → Set X)
    (hPair : ∀ axis : Bool, ∃ pos : Bool,
      (∃ u ∈ crossingOpenHalf R pos,
        e.symm (crossingChartAxisPoint axis u) ∈ I (endLabel.symm (axis, false))) ∧
      (∃ v ∈ crossingOpenHalf R (!pos),
        e.symm (crossingChartAxisPoint axis v) ∈ I (endLabel.symm (axis, true)))) :
    ∃ ray : D ≃ Bool × Bool, ∀ d, (ray d).1 = (endLabel d).1 ∧
      ∃ u ∈ crossingOpenHalf R (ray d).2, e.symm (crossingChartAxisPoint (ray d).1 u) ∈ I d := by
  classical
  choose pos hFalse hTrue using hPair
  let changeLabel (z : Bool × Bool) : Bool × Bool :=
    (z.1, if pos z.1 then !z.2 else z.2)
  have hInv : Involutive changeLabel := by
    rintro ⟨axis, sign⟩
    cases h : pos axis <;> simp [changeLabel, h]
  let ray := endLabel.trans (hInv.toPerm changeLabel)
  refine ⟨ray, fun d ↦ ⟨rfl, ?_⟩⟩
  have hleft (axis : Bool) :
      changeLabel (axis, false) = (axis, pos axis) := by
    cases h : pos axis <;> simp [changeLabel, h]
  have hright (axis : Bool) :
      changeLabel (axis, true) = (axis, !(pos axis)) := by
    cases h : pos axis <;> simp [changeLabel, h]
  have hd : endLabel.symm (endLabel d) = d := endLabel.symm_apply_apply d
  generalize hz : endLabel d = z at hd ⊢
  rcases z with ⟨axis, sign⟩
  have hre : ray d = changeLabel (axis, sign) := congrArg changeLabel hz
  rw [hre, ← hd]
  cases sign
  · rw [hleft]
    exact hFalse axis
  · rw [hright]
    exact hTrue axis

/-- Rotate the two outgoing rays at a marked vertex. The Boolean ray
coordinate records its positive or negative longitudinal chart sign. -/
@[expose] public def markedVertexRayRotation {D : Type*} (ray : D ≃ Bool) : Perm D :=
  (ray.trans Equiv.boolNot).trans ray.symm

/-- In a rectangular crossing chart the four rays are identified by
(axis is vertical, coordinate along the axis is positive). The cyclic
ordering runs from east to north, then west, then south. -/
@[expose] public def crossingChartRayRotate : Perm (Bool × Bool) where
  toFun ray := (!ray.1, if ray.1 then !ray.2 else ray.2)
  invFun ray := (!ray.1, if ray.1 then ray.2 else !ray.2)
  left_inv := by rintro ⟨a, b⟩; cases a <;> cases b <;> rfl
  right_inv := by rintro ⟨a, b⟩; cases a <;> cases b <;> rfl

/-- The transverse sign of the quadrant immediately after the ray in
the positive chart order. -/
@[expose] public def crossingChartRayAfter (ray : Bool × Bool) : Bool :=
  if ray.1 then !ray.2 else ray.2

/-- Convert a longitudinal ray sign and a transverse side sign into
the two signs (positive x, positive y) of a chart quadrant. -/
@[expose] public def crossingChartRayQuadrant (ray : Bool × Bool) (side : Bool) : Bool × Bool :=
  if ray.1 then (side, ray.2) else (ray.2, side)

/-- The two directions of the same corner give the same quadrant. -/
public theorem crossingChartRayQuadrant_next_before (ray : Bool × Bool) :
    crossingChartRayQuadrant (crossingChartRayRotate ray)
        (!(crossingChartRayAfter (crossingChartRayRotate ray))) =
      crossingChartRayQuadrant ray (crossingChartRayAfter ray) := by
  rcases ray with ⟨vertical, positive⟩
  cases vertical <;> cases positive <;> rfl

/-- A ray representative and whole-edge incidence propagation determine
the physical-side incidence from its actual open chart quadrant. The
same formula covers all four rays and both sides of each ray. -/
public theorem crossingChartRay_edge_incidence_iff {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X (ℝ × ℝ)) {R : ℝ} (hR : 0 < R)
    (hTarget : Ioo (-R) R ×ˢ Ioo (-R) R ⊆ e.target)
    (S : Set X) (hAxes : ∀ z ∈ Ioo (-R) R ×ˢ Ioo (-R) R,
      e.symm z ∈ S ↔ z.1 ≠ 0 ∧ z.2 ≠ 0)
    (Q : Bool → Bool → Set X) (hSides : ∀ axis sign z, z ∈ Ioo (-R) R ×ˢ Ioo (-R) R →
      (e.symm z ∈ Q axis sign ↔ (if axis then z.1 else z.2) ∈ crossingOpenHalf R sign))
    (x : X) (I : Set X) (ray : Bool × Bool) (side : Bool)
    (hRay : ∃ u ∈ crossingOpenHalf R ray.2, e.symm (crossingChartAxisPoint ray.1 u) ∈ I) :
    let C := connectedComponentIn S x
    let A := I ∩ closure (C ∩ Q ray.1 side)
    let q := crossingChartRayQuadrant ray side
    (A.Nonempty → I ⊆ closure (C ∩ Q ray.1 side)) →
    (A.Nonempty ↔ crossingChartSector e R q.1 q.2 ⊆ C) := by
  intro C A q hProp
  obtain ⟨u, hu, hRay⟩ := hRay
  have hLocal : e.symm (crossingChartAxisPoint ray.1 u) ∈ closure (C ∩ Q ray.1 side) ↔
      crossingChartSector e R q.1 q.2 ⊆ C := by
    rcases ray with ⟨axis, sign⟩
    cases axis
    · exact (crossing_sector_ray_incidence e hR hTarget hAxes sign side
        (hSides false side) (hSides true sign) x).1 u hu
    · exact (crossing_sector_ray_incidence e hR hTarget hAxes side sign
        (hSides false sign) (hSides true side) x).2 u hu
  exact ⟨fun h ↦ hLocal.mp (hProp h hRay), fun h ↦ ⟨_, hRay, hLocal.mpr h⟩⟩

/-- The crossing rotation on the actual endpoint fiber is the pullback
of the positively ordered chart rays. -/
@[expose] public def crossingVertexRayRotation {D : Type*} (ray : D ≃ Bool × Bool) : Perm D :=
  (ray.trans crossingChartRayRotate).trans ray.symm

private theorem boolPerm_apply_not (e : Perm Bool) (b : Bool) : e (!b) = !(e b) :=
  Bool.eq_not_of_ne (e.injective.ne (Bool.not_ne_self b))

/-- The consecutive rays of a marked curve enclose the same local
half-plane. The selected chart side can be named by either physical
side, with the translation carried by `side`. -/
public theorem markedVertexRayRotation_incidence {D : Type*} (ray : D ≃ Bool)
    (side : Perm Bool) (incident : D → Bool → Prop) (halfPlane : Bool → Prop)
    (hHalfPlane : ∀ d sign, incident d (side sign) ↔ halfPlane sign) (d : D) :
    let turn := markedVertexRayRotation ray
    let after := fun g ↦ side (ray g)
    incident (turn d) (!(after (turn d))) ↔ incident d (after d) := by
  have hRay : ray (markedVertexRayRotation ray d) = !(ray d) := by
    unfold markedVertexRayRotation
    exact ray.apply_symm_apply (!(ray d))
  dsimp only
  rw [← boolPerm_apply_not, hHalfPlane, hHalfPlane, hRay]
  rw [Bool.not_not]

/-- Once edge-side incidence in the chart is read from its quadrant, the
two consecutive endpoint rays give the same physical-side incidence. The
axis-dependent Boolean permutation permits different physical labels on
the two original curves. -/
public theorem crossingVertexRayRotation_incidence {D : Type*} (ray : D ≃ Bool × Bool)
    (side : Bool → Perm Bool) (incident : D → Bool → Prop) (quadrant : (Bool × Bool) → Prop)
    (hQuadrant : ∀ d sign, incident d (side (ray d).1 sign) ↔
      quadrant (crossingChartRayQuadrant (ray d) sign)) (d : D) :
    let turn := crossingVertexRayRotation ray
    let after := fun g ↦ side (ray g).1 (crossingChartRayAfter (ray g))
    incident (turn d) (!(after (turn d))) ↔ incident d (after d) := by
  have hRay : ray (crossingVertexRayRotation ray d) = crossingChartRayRotate (ray d) := by
    unfold crossingVertexRayRotation
    exact ray.apply_symm_apply (crossingChartRayRotate (ray d))
  dsimp only
  rw [← boolPerm_apply_not, hQuadrant, hQuadrant, hRay, crossingChartRayQuadrant_next_before]

/-- The rotation pulled back from the four actual chart rays preserves
physical edge-side incidence when it turns across a quadrant. The ray
representatives are taken in the open material edges, and propagation
uses those same open edges and physical-side sets. -/
public theorem crossingVertexRayRotation_incidence_of_chart {D X : Type*} [TopologicalSpace X]
    (ray : D ≃ Bool × Bool) (side : Bool → Perm Bool)
    (e : OpenPartialHomeomorph X (ℝ × ℝ)) {R : ℝ} (hR : 0 < R)
    (hTarget : Ioo (-R) R ×ˢ Ioo (-R) R ⊆ e.target)
    (S : Set X) (hAxes : ∀ z ∈ Ioo (-R) R ×ˢ Ioo (-R) R, e.symm z ∈ S ↔ z.1 ≠ 0 ∧ z.2 ≠ 0)
    (P : D → Bool → Set X)
    (hSides : ∀ d sign z, z ∈ Ioo (-R) R ×ˢ Ioo (-R) R →
      (e.symm z ∈ P d (side (ray d).1 sign) ↔
        (if (ray d).1 then z.1 else z.2) ∈ crossingOpenHalf R sign))
    (x : X) (I : D → Set X)
    (hRays : ∀ d, ∃ u ∈ crossingOpenHalf R (ray d).2,
      e.symm (crossingChartAxisPoint (ray d).1 u) ∈ I d)
    (hProp : ∀ d s,
      let C := connectedComponentIn S x
      (I d ∩ closure (C ∩ P d s)).Nonempty → I d ⊆ closure (C ∩ P d s))
    (d : D) :
    let turn := crossingVertexRayRotation ray
    let after := fun g ↦ side (ray g).1 (crossingChartRayAfter (ray g))
    let C := connectedComponentIn S x
    (I (turn d) ∩ closure (C ∩ P (turn d) (!(after (turn d))))).Nonempty ↔
      (I d ∩ closure (C ∩ P d (after d))).Nonempty := by
  let C := connectedComponentIn S x
  refine crossingVertexRayRotation_incidence ray side (fun g s ↦ (I g ∩ closure (C ∩ P g s)).Nonempty)
    (fun q ↦ crossingChartSector e R q.1 q.2 ⊆ C) ?_ d
  intro g s
  let select (axis : Bool) : D := if axis = (ray g).1 then g else ray.symm (axis, true)
  have hAxis (axis : Bool) : (ray (select axis)).1 = axis := by
    by_cases ha : axis = (ray g).1
    · simp [select, ha]
    · simp [select, ha]
  let Q (axis sign : Bool) := P (select axis) (side axis sign)
  have hQ (axis sign : Bool) (z : ℝ × ℝ) (hz : z ∈ Ioo (-R) R ×ˢ Ioo (-R) R) :
      e.symm z ∈ Q axis sign ↔ (if axis then z.1 else z.2) ∈ crossingOpenHalf R sign := by
    have h := hSides (select axis) sign z hz
    rwa [hAxis] at h
  have heq : Q (ray g).1 s = P g (side (ray g).1 s) := by simp [Q, select]
  have h := crossingChartRay_edge_incidence_iff e hR hTarget S hAxes Q hQ x (I g) (ray g) s (hRays g)
  rw [heq] at h
  exact h (hProp g (side (ray g).1 s))

/-- Local marked and crossing incidence equivalences combine with the
actual periodic endpoint map. The resulting face decomposition retains
every incident flag and every distinct walk class. -/
@[expose] public def periodicVertexIncidence_faceOrbitEquiv {ι X : Type*} {n : ι → ℕ}
    (γ : ι → ℝ → X) (p : ∀ i, Fin (n i + 1) → ℝ)
    (rotate : ∀ x, Perm {d // periodicEdgeEndpoint γ p d = x})
    (after : (Σ i, Fin (n i)) × Bool → Bool)
    (incident : Set ((Σ i, Fin (n i)) × Bool))
    (hLocal : ∀ x (d : {d // periodicEdgeEndpoint γ p d = x}),
      let g := (rotate x d).val
      (g.1, !(after g)) ∈ incident ↔ (d.val.1, after d.val) ∈ incident) :
    let successor := edgeSideSuccessor (periodicEdgeEndpoint γ p) rotate after
    {f : PeriodicEdgeSide (Σ i, Fin (n i)) // (f.1.1, f.2) ∈ incident} ≃
      Σ c : {c : EdgeSideOrbit successor // ∃ f : PeriodicEdgeSide (Σ i, Fin (n i)),
        edgeSideOrbitOf successor f = c ∧ (f.1.1, f.2) ∈ incident},
        {f // edgeSideOrbitOf successor f = c.val} :=
  edgeSideFaceEquivOrbitFibers (periodicEdgeEndpoint γ p) rotate after incident
    (edgeSideCorner_mem_iff_of_after (vertexEdgeEndRotation (periodicEdgeEndpoint γ p) rotate)
      after incident (fun d ↦ hLocal (periodicEdgeEndpoint γ p d) ⟨d, rfl⟩))

end LeanGeometry.Ilmanen1995
