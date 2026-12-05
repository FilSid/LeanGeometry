module

public import LeanGeometry.Ilmanen1995.PlanarCrosscutContacts
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Actual local sectors at a straight slit T-junction -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Function Set Topology
open scoped ContDiff Topology

local notation "Plane" => ℝ × ℝ

/-- The open parameter rectangle centered at a slit contact. -/
@[expose] public def slitTJunctionBox (r : ℝ) : Set Plane :=
  Ioo (-r) r ×ˢ Ioo (-r) r

/-- An affine local model of an old slit from (u) to (v) and an incoming
slit from (p) to (q), with (p) an interior point of the old slit. -/
public structure StraightSlitTJunction (V : Set ℂ) (u v p q : ℂ) where
  chart : Plane ≃ₜ ℂ
  radius : ℝ
  radius_pos : 0 < radius
  chart_apply : ∀ z, chart z = p + z.1 • (v-u) + z.2 • (q-p)
  smooth : ContDiff ℝ 2 chart
  smooth_symm : ContDiff ℝ 2 chart.symm
  box_subset : chart '' slitTJunctionBox radius ⊆ V
  old_slit : ∀ z ∈ slitTJunctionBox radius, chart z ∈ segment ℝ u v ↔ z.2 = 0
  new_slit : ∀ z ∈ slitTJunctionBox radius, chart z ∈ segment ℝ p q ↔ z.1 = 0 ∧ 0 ≤ z.2

private theorem exists_slitTJunctionLinear {v w : ℂ} (hv : v ≠ 0)
    (hNonpar : ∀ r : ℝ, w ≠ r • v) :
    ∃ (L : Plane ≃L[ℝ] ℂ), ∀ z, L z = z.1 • v + z.2 • w := by
  have hIndep : LinearIndependent ℝ ![v,w] := by
    apply (LinearIndependent.pair_iff' hv).mpr
    intro r h
    exact hNonpar r h.symm
  let b : Module.Basis (Fin 2) ℝ ℂ := Module.Basis.mk hIndep
    (hIndep.span_eq_top_of_card_eq_finrank (by simp [Complex.finrank_real_complex])).ge
  let c := Module.Basis.finTwoProd ℝ
  let L : Plane ≃L[ℝ] ℂ := (c.equiv b (Equiv.refl _)).toContinuousLinearEquiv
  refine ⟨L, fun z ↦ ?_⟩
  have h0 : L (c 0) = v := by
    change (c.equiv b (Equiv.refl _)) (c 0) = _
    rw [Module.Basis.equiv_apply]
    simp [b]
  have h1 : L (c 1) = w := by
    change (c.equiv b (Equiv.refl _)) (c 1) = _
    rw [Module.Basis.equiv_apply]
    simp [b]
  have hZ : z.1 • c 0 + z.2 • c 1 = z := by
    apply Prod.ext <;> simp [c]
  nth_rw 1 [← hZ]
  rw [map_add,map_smul,map_smul,h0,h1]

/-- The old and new material segments themselves supply the affine
coordinates. An arbitrarily prescribed open neighborhood can be used
to exclude other traces. -/
public theorem exists_straightSlitTJunction
    {V : Set ℂ} (hV : IsOpen V) {u v p q : ℂ} (hpV : p ∈ V)
    (huv : u ≠ v) (hp : p ∈ openSegment ℝ u v)
    (hNonpar : ∀ r : ℝ, q-p ≠ r • (v-u)) :
    Nonempty (StraightSlitTJunction V u v p q) := by
  obtain ⟨s,hs,hpEq⟩ := (openSegment_eq_image_lineMap ℝ u v).subset hp
  obtain ⟨L,hL⟩ := exists_slitTJunctionLinear (sub_ne_zero.mpr huv.symm) hNonpar
  let e := L.toHomeomorph.trans (Homeomorph.addRight p)
  have he (z : Plane) : e z = p + z.1 • (v-u) + z.2 • (q-p) := by
    change L z + p = _
    rw [hL]
    abel
  have hp0 : e 0 = p := by simp [he]
  obtain ⟨d,hd,hD⟩ := Metric.mem_nhds_iff.mp
    (e.continuous.continuousAt.preimage_mem_nhds (hp0.symm ▸ hV.mem_nhds hpV))
  let r := min (min s (1-s)) (min 1 d) / 2
  have hMin : 0 < min (min s (1-s)) (min 1 d) :=
    lt_min (lt_min hs.1 (sub_pos.mpr hs.2)) (lt_min zero_lt_one hd)
  have hr : 0 < r := half_pos hMin
  have hrMin : r < min (min s (1-s)) (min 1 d) := half_lt_self hMin
  have hrs : r < s := hrMin.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hr's : r < 1-s := hrMin.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hr1 : r < 1 := hrMin.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hrd : r < d := hrMin.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have heOld (t : ℝ) : e (t-s,0) = lineMap u v t := by
    have hp' : s • (v-u) + u = p := hpEq
    rw [he, ← hp', AffineMap.lineMap_apply_module']
    simp only [zero_smul,add_zero,sub_smul]
    abel
  have heNew (t : ℝ) : e (0,t) = lineMap p q t := by
    rw [he]
    change p + (0 : ℝ) • (v-u) + t • (q-p) = t • (q-p) + p
    simp [add_comm]
  refine ⟨⟨e,r,hr,he,?_,?_,?_,?_,?_⟩⟩
  · change ContDiff ℝ 2 (fun z : Plane ↦ L z + p)
    exact L.contDiff.add contDiff_const
  · change ContDiff ℝ 2 (fun z : ℂ ↦ L.symm (z - p))
    exact L.symm.contDiff.comp (contDiff_id.sub contDiff_const)
  · rintro _ ⟨z,hz,rfl⟩
    apply hD
    change z ∈ Metric.ball ((0 : ℝ),(0 : ℝ)) d
    rw [← ball_prod_same, Real.ball_eq_Ioo,zero_sub,zero_add]
    exact ⟨⟨(neg_lt_neg hrd).trans hz.1.1,hz.1.2.trans hrd⟩,
      ⟨(neg_lt_neg hrd).trans hz.2.1,hz.2.2.trans hrd⟩⟩
  · intro z hz
    constructor
    · intro h
      obtain ⟨t,_,ht⟩ := (segment_eq_image_lineMap ℝ u v).subset h
      exact (congrArg Prod.snd (e.injective ((heOld t).trans ht))).symm
    · intro h
      have hI : s+z.1 ∈ Icc (0 : ℝ) 1 := by
        have hl := hz.1.1
        have hu := hz.1.2
        exact ⟨by linarith,by linarith⟩
      have hZ : (s+z.1-s,0) = z := Prod.ext (by ring) h.symm
      rw [← hZ, heOld]
      exact lineMap_mem_segment ℝ u v hI
  · intro z hz
    constructor
    · intro h
      obtain ⟨t,ht,hEq⟩ := (segment_eq_image_lineMap ℝ p q).subset h
      have hZ : (0,t) = z := e.injective ((heNew t).trans hEq)
      exact ⟨(congrArg Prod.fst hZ).symm,(congrArg Prod.snd hZ) ▸ ht.1⟩
    · rintro ⟨h1,h2⟩
      have hZ : (0,z.2) = z := Prod.ext h1.symm rfl
      have hI : z.2 ∈ Icc (0 : ℝ) 1 := ⟨h2,(hz.2.2.trans hr1).le⟩
      rw [← hZ,heNew]
      exact lineMap_mem_segment ℝ p q hI

/-- Open sectors, in order between the right and upper rays, between
the upper and left rays, and below the old slit. -/
@[expose] public def slitTJunctionSector (r : ℝ) (i : Fin 3) : Set Plane :=
  ![Ioo 0 r ×ˢ Ioo 0 r, Ioo (-r) 0 ×ˢ Ioo 0 r, Ioo (-r) r ×ˢ Ioo (-r) 0] i

/-- The three closed parameter rectangles. The lower one includes both
halves of the horizontal edge. -/
@[expose] public def slitTJunctionClosedSector (r : ℝ) (i : Fin 3) : Set Plane :=
  ![Icc 0 r ×ˢ Icc 0 r, Icc (-r) 0 ×ˢ Icc 0 r, Icc (-r) r ×ˢ Icc (-r) 0] i

/-- The right, upper, and left rays in counterclockwise parameter order. -/
@[expose] public def slitTJunctionRay (j : Fin 3) (t : ℝ) : Plane :=
  ![(t,0),(0,t),(-t,0)] j

/-- The three open sectors partition precisely the square minus its
horizontal diameter and the upward vertical ray. -/
public theorem slitTJunctionBox_complement_eq_iUnion_sector {r : ℝ} (hr : 0 < r) :
    {z ∈ slitTJunctionBox r | z.2 ≠ 0 ∧ ¬ (z.1 = 0 ∧ 0 ≤ z.2)} =
      ⋃ i : Fin 3, slitTJunctionSector r i := by
  ext ⟨x,y⟩
  constructor
  · rintro ⟨hz,hy,hN⟩
    rcases lt_or_gt_of_ne hy with hY | hY
    · exact mem_iUnion.mpr ⟨2,hz.1,hz.2.1,hY⟩
    · have hx : x ≠ 0 := fun h ↦ hN ⟨h,hY.le⟩
      rcases lt_or_gt_of_ne hx with hX | hX
      · exact mem_iUnion.mpr ⟨1,⟨hz.1.1,hX⟩,hY,hz.2.2⟩
      · exact mem_iUnion.mpr ⟨0,⟨hX,hz.1.2⟩,hY,hz.2.2⟩
  · intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    fin_cases i
    · exact ⟨⟨⟨(neg_neg_of_pos hr).trans hi.1.1,hi.1.2⟩,
        (neg_neg_of_pos hr).trans hi.2.1,hi.2.2⟩,hi.2.1.ne',
          fun hz ↦ hi.1.1.ne' hz.1⟩
    · exact ⟨⟨⟨hi.1.1,hi.1.2.trans hr⟩,
        (neg_neg_of_pos hr).trans hi.2.1,hi.2.2⟩,hi.2.1.ne',
          fun hz ↦ hi.1.2.ne hz.1⟩
    · exact ⟨⟨hi.1,hi.2.1,hi.2.2.trans hr⟩,hi.2.2.ne,
          fun hz ↦ (not_le_of_gt hi.2.2) hz.2⟩

/-- The open sectors are pairwise disjoint. -/
public theorem pairwise_disjoint_slitTJunctionSector (r : ℝ) :
    Pairwise (Disjoint on slitTJunctionSector r) := by
  intro i j hij
  refine disjoint_left.mpr ?_
  rintro ⟨x,y⟩ hi hj
  fin_cases i <;> fin_cases j <;> first
  | exact hij rfl
  | exact (not_lt_of_ge hi.1.1.le) hj.1.2
  | exact (not_lt_of_ge hj.1.1.le) hi.1.2
  | exact (not_lt_of_ge hi.2.1.le) hj.2.2
  | exact (not_lt_of_ge hj.2.1.le) hi.2.2

/-- Each open sector is connected. -/
public theorem isOpen_isConnected_slitTJunctionSector {r : ℝ} (hr : 0 < r) (i : Fin 3) :
    IsOpen (slitTJunctionSector r i) ∧ IsConnected (slitTJunctionSector r i) := by
  refine ⟨?_,?_⟩
  · fin_cases i <;> exact isOpen_Ioo.prod isOpen_Ioo
  · fin_cases i
    · exact (isConnected_Ioo hr).prod (isConnected_Ioo hr)
    · exact (isConnected_Ioo (neg_neg_of_pos hr)).prod (isConnected_Ioo hr)
    · exact (isConnected_Ioo ((neg_neg_of_pos hr).trans hr)).prod (isConnected_Ioo (neg_neg_of_pos hr))

/-- The closure of each sector is its closed rectangle. -/
public theorem closure_slitTJunctionSector {r : ℝ} (hr : 0 < r) (i : Fin 3) :
    closure (slitTJunctionSector r i) = slitTJunctionClosedSector r i := by
  have hneg : -r < 0 := neg_neg_of_pos hr
  fin_cases i
  · change closure (Ioo 0 r ×ˢ Ioo 0 r) = _
    rw [closure_prod_eq,closure_Ioo hr.ne]
    rfl
  · change closure (Ioo (-r) 0 ×ˢ Ioo 0 r) = _
    rw [closure_prod_eq,closure_Ioo hneg.ne,closure_Ioo hr.ne]
    rfl
  · change closure (Ioo (-r) r ×ˢ Ioo (-r) 0) = _
    rw [closure_prod_eq,closure_Ioo (hneg.trans hr).ne,closure_Ioo hneg.ne]
    rfl

/-- A nonterminal point of a ray lies in exactly the two consecutive
closed sectors incident to that ray. -/
public theorem slitTJunctionRay_mem_closure_sector {r t : ℝ} (ht : t ∈ Ioo 0 r)
    (i j : Fin 3) :
    slitTJunctionRay j t ∈ closure (slitTJunctionSector r i) ↔ j = i ∨ j = i+1 := by
  have htP : 0 < t := ht.1
  have htR : t < r := ht.2
  have hr : 0 < r := htP.trans htR
  rw [closure_slitTJunctionSector hr]
  fin_cases i <;> fin_cases j <;>
    norm_num [slitTJunctionRay,slitTJunctionClosedSector,Fin.ext_iff,mem_prod,mem_Icc,
      le_of_lt htP,le_of_lt htR,le_of_lt hr,not_le_of_gt htP,not_le_of_gt (neg_lt_zero.mpr htP)] <;> linarith

/-- The old segment is a genuine earlier cut, so its distinct endpoints
and nonparallelism at this contact come from the actual cut chain. -/
public theorem ProperPlanarCrosscutChain.exists_straightSlitTJunction_left
    {U V : Set ℂ} {before after : List (ℂ × ℂ)} {p q : ℂ}
    (h : ProperPlanarCrosscutChain U (before ++ (p,q) :: after))
    (e : ℂ × ℂ) (he : e ∈ before) (hp : p ∈ openSegment ℝ e.1 e.2)
    (hV : IsOpen V) (hpV : p ∈ V) :
    Nonempty (StraightSlitTJunction V e.1 e.2 p q) := by
  obtain ⟨l,m,heq⟩ := List.append_of_mem he
  have hEarlier : ProperPlanarCrosscutChain U (l ++ (e.1,e.2) :: (m ++ (p,q) :: after)) := by
    simpa only [heq,List.append_assoc,List.cons_append,Prod.eta] using h
  exact exists_straightSlitTJunction hV hpV hEarlier.at_step.distinct hp
    (h.nonparallel_of_earlier_open_contact e he
      ⟨left_mem_segment ℝ _ _,hp⟩)

namespace StraightSlitTJunction

variable {V : Set ℂ} {u v p q : ℂ} (J : StraightSlitTJunction V u v p q)

/-- The actual two segments split the chart rectangle into exactly
three open, pairwise disjoint connected material sectors. -/
public theorem local_complement :
    let W := J.chart '' slitTJunctionBox J.radius
    let C := fun i ↦ J.chart '' slitTJunctionSector J.radius i
    W \ (segment ℝ u v ∪ segment ℝ p q) = ⋃ i : Fin 3, C i ∧
      (∀ i, IsOpen (C i) ∧ IsConnected (C i)) ∧ Pairwise (Disjoint on C) := by
  intro W C
  refine ⟨?_,?_,?_⟩
  · change W \ (segment ℝ u v ∪ segment ℝ p q) =
      ⋃ i : Fin 3, J.chart '' slitTJunctionSector J.radius i
    rw [← image_iUnion, ← slitTJunctionBox_complement_eq_iUnion_sector J.radius_pos]
    ext y
    constructor
    · rintro ⟨⟨z,hz,rfl⟩,hN⟩
      exact ⟨z,⟨hz,
        fun hy ↦ hN (Or.inl ((J.old_slit z hz).2 hy)),
        fun hx ↦ hN (Or.inr ((J.new_slit z hz).2 hx))⟩,rfl⟩
    · rintro ⟨z,⟨hz,hy,hx⟩,rfl⟩
      exact ⟨⟨z,hz,rfl⟩,fun h ↦ h.elim
        (fun hOld ↦ hy ((J.old_slit z hz).1 hOld))
        (fun hNew ↦ hx ((J.new_slit z hz).1 hNew))⟩
  · intro i
    obtain ⟨hO,hC⟩ := isOpen_isConnected_slitTJunctionSector J.radius_pos i
    exact ⟨J.chart.isOpenMap _ hO,hC.image _ J.chart.continuous.continuousOn⟩
  · intro i j hij
    rw [Function.onFun,disjoint_left]
    rintro _ ⟨w,hw,rfl⟩ ⟨z,hz,hez⟩
    obtain rfl := J.chart.injective hez
    exact disjoint_left.mp (pairwise_disjoint_slitTJunctionSector J.radius hij) hw hz

/-- A point in the local slit complement has its entire local connected
component in the unique sector containing it. -/
public theorem connectedComponentIn_local_complement (i : Fin 3) {x : ℂ}
    (hx : x ∈ J.chart '' slitTJunctionSector J.radius i) :
    connectedComponentIn
      ((J.chart '' slitTJunctionBox J.radius) \ (segment ℝ u v ∪ segment ℝ p q)) x =
        J.chart '' slitTJunctionSector J.radius i := by
  obtain ⟨hUnion,hOC,hDis⟩ := J.local_complement
  let C (j : Fin 3) := J.chart '' slitTJunctionSector J.radius j
  let D := connectedComponentIn (⋃ j, C j) x
  let T := ⋃ j, ⋃ (_ : j ≠ i), C j
  have hT : IsOpen T := isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ (hOC j).1
  have hC : ⋃ j, C j ⊆ C i ∪ T := by
    intro z hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp hz
    by_cases hi : j = i
    · exact Or.inl (hi ▸ hj)
    · exact Or.inr (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hi,hj⟩⟩)
  have hNo (z : ℂ) (hz : z ∈ C i) (hzT : z ∈ T) : False := by
    obtain ⟨j,hj,hzj⟩ := mem_iUnion₂.mp hzT
    exact disjoint_left.mp (hDis hj) hzj hz
  have hDT : D ∩ (C i ∩ T) = ∅ := eq_empty_iff_forall_notMem.mpr
    fun z hz ↦ hNo z hz.2.1 hz.2.2
  have hPre := isPreconnected_iff_subset_of_disjoint.mp
    (isPreconnected_connectedComponentIn : IsPreconnected D) (C i) T
      (hOC i).1 hT ((connectedComponentIn_subset _ _).trans hC) hDT
  have hxD : x ∈ D := mem_connectedComponentIn (mem_iUnion.mpr ⟨i,hx⟩)
  rw [hUnion]
  exact (hPre.resolve_right (fun h ↦ hNo x hx (h hxD))).antisymm
    ((hOC i).2.isPreconnected.subset_connectedComponentIn hx (subset_iUnion C i))

/-- Each closed material patch is the closure of its corresponding
open connected sector. -/
public theorem closure_sector (i : Fin 3) :
    closure (J.chart '' slitTJunctionSector J.radius i) =
      J.chart '' slitTJunctionClosedSector J.radius i := by
  rw [← J.chart.image_closure, closure_slitTJunctionSector J.radius_pos]

/-- The material boundary rays lie on the actual old or new slit
according to the ray label, and never both away from the contact. -/
public theorem ray_on_actual_slit {t : ℝ} (ht : t ∈ Ioo 0 J.radius) (j : Fin 3) :
    let x := J.chart (slitTJunctionRay j t)
    x ∈ J.chart '' slitTJunctionBox J.radius ∧
      (x ∈ segment ℝ u v ↔ j ≠ 1) ∧ (x ∈ segment ℝ p q ↔ j = 1) := by
  intro x
  have hn : -J.radius < 0 := neg_neg_of_pos J.radius_pos
  have hz : slitTJunctionRay j t ∈ slitTJunctionBox J.radius := by
    fin_cases j
    · exact ⟨⟨hn.trans ht.1,ht.2⟩,hn,J.radius_pos⟩
    · exact ⟨⟨hn,J.radius_pos⟩,hn.trans ht.1,ht.2⟩
    · exact ⟨⟨neg_lt_neg ht.2,(neg_lt_zero.mpr ht.1).trans J.radius_pos⟩,hn,J.radius_pos⟩
  refine ⟨⟨slitTJunctionRay j t,hz,rfl⟩,?_,?_⟩
  · change J.chart (slitTJunctionRay j t) ∈ _ ↔ _
    rw [J.old_slit _ hz]
    fin_cases j <;> norm_num [slitTJunctionRay,Fin.ext_iff,ne_of_gt ht.1]
  · change J.chart (slitTJunctionRay j t) ∈ _ ↔ _
    rw [J.new_slit _ hz]
    fin_cases j <;> norm_num [slitTJunctionRay,Fin.ext_iff,ne_of_gt ht.1,le_of_lt ht.1]

/-- The incidence of the actual ray with material sector closures is
precisely the incidence in the parameter rectangle. -/
public theorem ray_mem_closure_sector {t : ℝ} (ht : t ∈ Ioo 0 J.radius) (i j : Fin 3) :
    J.chart (slitTJunctionRay j t) ∈ closure (J.chart '' slitTJunctionSector J.radius i) ↔
      j = i ∨ j = i+1 := by
  rw [← J.chart.image_closure]
  constructor
  · rintro ⟨z,hz,he⟩
    rw [J.chart.injective he] at hz
    exact (slitTJunctionRay_mem_closure_sector ht i j).mp hz
  · intro h
    exact mem_image_of_mem _ ((slitTJunctionRay_mem_closure_sector ht i j).mpr h)

end StraightSlitTJunction

private theorem mem_planarCrosscutDomain_iff_avoids {x : ℂ} (U : Set ℂ)
    (cuts : List (ℂ × ℂ)) :
    x ∈ planarCrosscutDomain U cuts ↔ x ∈ U ∧
      ∀ e ∈ cuts, x ∉ segment ℝ e.1 e.2 := by
  induction cuts generalizing U with
  | nil => simp [planarCrosscutDomain]
  | cons e es ih =>
    rw [planarCrosscutDomain, ih]
    simp [and_assoc]

private theorem exists_straightSlitTJunction_post_cut
    {U : Set ℂ} {before after : List (ℂ × ℂ)} {p q x y : ℂ}
    (h : ProperPlanarCrosscutChain U (before ++ (p,q) :: after))
    (e : ℂ × ℂ) (he : e ∈ before) (hp : x ∈ openSegment ℝ e.1 e.2)
    (hEnds : (x = p ∧ y = q) ∨ (x = q ∧ y = p))
    (hU : IsOpen U) (hOther : ∀ d ∈ before, d ≠ e → x ∉ segment ℝ d.1 d.2) :
    ∃ (V : Set ℂ) (J : StraightSlitTJunction V e.1 e.2 x y),
      let W := J.chart '' slitTJunctionBox J.radius
      V ⊆ U ∧ W ∩ planarCrosscutDomain U (before ++ [(p,q)]) =
        ⋃ i : Fin 3, J.chart '' slitTJunctionSector J.radius i := by
  classical
  let F := ⋃ d ∈ before.toFinset.erase e, segment ℝ d.1 d.2
  let V := U \ F
  have hF : IsClosed F := isClosed_biUnion_finset fun d _ ↦ by
    rw [segment_eq_image_lineMap]
    exact (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed
  have hV : IsOpen V := hU.sdiff hF
  obtain ⟨l,m,heq⟩ := List.append_of_mem he
  have hEarlier : ProperPlanarCrosscutChain U (l ++ (e.1,e.2) :: (m ++ (p,q) :: after)) := by
    simpa only [heq,List.append_assoc,List.cons_append,Prod.eta] using h
  have hpU : x ∈ U :=
    (planarCrosscutDomain_subset_avoiding U l).1 (hEarlier.at_step.inside hp)
  have hpF : x ∉ F := by
    intro hp'
    obtain ⟨d,hd,hpd⟩ := mem_iUnion₂.mp hp'
    have hde := Finset.mem_erase.mp hd
    exact hOther d (List.mem_toFinset.mp hde.2) hde.1 hpd
  have hNewSeg : segment ℝ x y = segment ℝ p q := by
    rcases hEnds with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact segment_symm ℝ _ _
  have hContact : x ∈ segment ℝ p q ∩ openSegment ℝ e.1 e.2 :=
    ⟨hNewSeg ▸ left_mem_segment ℝ x y,hp⟩
  have hNonpar : ∀ r : ℝ, y-x ≠ r • (e.2-e.1) := by
    rcases hEnds with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h.nonparallel_of_earlier_open_contact e he hContact
    · intro r hr
      apply h.nonparallel_of_earlier_open_contact e he hContact (-r)
      rw [neg_smul, ← hr, neg_sub]
  obtain ⟨J⟩ := exists_straightSlitTJunction hV ⟨hpU,hpF⟩ hEarlier.at_step.distinct hp hNonpar
  refine ⟨V,J,sdiff_subset,?_⟩
  rw [← J.local_complement.1,hNewSeg]
  ext x
  constructor
  · rintro ⟨hxW,hxD⟩
    have hAvoid := ((mem_planarCrosscutDomain_iff_avoids U _).mp hxD).2
    exact ⟨hxW,fun hx ↦ hx.elim
      (hAvoid e (List.mem_append_left _ he))
      (hAvoid (p,q) (List.mem_append_right _ (List.mem_singleton_self _)))⟩
  · rintro ⟨hxW,hxN⟩
    have hxV := J.box_subset hxW
    refine ⟨hxW,(mem_planarCrosscutDomain_iff_avoids U _).mpr ⟨hxV.1,?_⟩⟩
    intro d hd hxd
    rcases List.mem_append.mp hd with hBefore | hLast
    · by_cases hde : d = e
      · exact hxN (Or.inl (hde ▸ hxd))
      · exact hxV.2 (mem_iUnion₂.mpr ⟨d,Finset.mem_erase.mpr ⟨hde,
          List.mem_toFinset.mpr hBefore⟩,hxd⟩)
    · obtain rfl := List.mem_singleton.mp hLast
      exact hxN (Or.inr hxd)

/-- At an isolated contact with an earlier slit, the actual post-cut
chain domain has exactly the three local material sectors. The
neighborhood excludes the other earlier cuts. -/
public theorem ProperPlanarCrosscutChain.exists_straightSlitTJunction_post_cut_left
    {U : Set ℂ} {before after : List (ℂ × ℂ)} {p q : ℂ}
    (h : ProperPlanarCrosscutChain U (before ++ (p,q) :: after))
    (e : ℂ × ℂ) (he : e ∈ before) (hp : p ∈ openSegment ℝ e.1 e.2)
    (hU : IsOpen U) (hOther : ∀ d ∈ before, d ≠ e → p ∉ segment ℝ d.1 d.2) :
    ∃ (V : Set ℂ) (J : StraightSlitTJunction V e.1 e.2 p q),
      let W := J.chart '' slitTJunctionBox J.radius
      V ⊆ U ∧ W ∩ planarCrosscutDomain U (before ++ [(p,q)]) =
        ⋃ i : Fin 3, J.chart '' slitTJunctionSector J.radius i := by
  exact exists_straightSlitTJunction_post_cut h e he hp (Or.inl ⟨rfl,rfl⟩) hU hOther

/-- The same post-cut local model at the right endpoint, orienting the
new ray away from the contact while retaining the original cut order. -/
public theorem ProperPlanarCrosscutChain.exists_straightSlitTJunction_post_cut_right
    {U : Set ℂ} {before after : List (ℂ × ℂ)} {p q : ℂ}
    (h : ProperPlanarCrosscutChain U (before ++ (p,q) :: after))
    (e : ℂ × ℂ) (he : e ∈ before) (hq : q ∈ openSegment ℝ e.1 e.2)
    (hU : IsOpen U) (hOther : ∀ d ∈ before, d ≠ e → q ∉ segment ℝ d.1 d.2) :
    ∃ (V : Set ℂ) (J : StraightSlitTJunction V e.1 e.2 q p),
      let W := J.chart '' slitTJunctionBox J.radius
      V ⊆ U ∧ W ∩ planarCrosscutDomain U (before ++ [(p,q)]) =
        ⋃ i : Fin 3, J.chart '' slitTJunctionSector J.radius i := by
  exact exists_straightSlitTJunction_post_cut h e he hq (Or.inr ⟨rfl,rfl⟩) hU hOther

end LeanGeometry.Ilmanen1995
