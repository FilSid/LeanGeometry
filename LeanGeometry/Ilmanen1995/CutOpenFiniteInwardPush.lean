module

public import LeanGeometry.Ilmanen1995.CutOpenCollarPush
public import LeanGeometry.Ilmanen1995.InwardPushExterior
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Pushing a compact cut-open space inside using relative boundary charts -/

@[expose] public section

namespace LeanGeometry.Ilmanen1995

open Set Function Topology
open scoped unitInterval

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- The portion of a closed relative box away from its three artificial edges. -/
def inwardBoxCore : Set (I × I) := Ioo (0 : I) 1 ×ˢ Iio (1 : I)

private def inwardBoxDepth (time tangent : I) : I :=
  ⟨time.val * (tangent.val * (1 - tangent.val)), by
    have ht := time.property
    have hs := tangent.property
    have hnn := mul_nonneg hs.1 (sub_nonneg.mpr hs.2)
    have hle : tangent.val * (1-tangent.val) ≤ tangent.val :=
      mul_le_of_le_one_right hs.1 (sub_le_self _ hs.1)
    exact ⟨mul_nonneg ht.1 hnn, (mul_le_of_le_one_left hnn ht.2).trans (hle.trans hs.2)⟩⟩

private theorem inwardBoxDepth_lt_one (time tangent : I) : inwardBoxDepth time tangent < 1 := by
  change time.val * (tangent.val * (1-tangent.val)) < 1
  have hs := tangent.property
  have h := mul_le_of_le_one_left
    (mul_nonneg hs.1 (sub_nonneg.mpr hs.2)) time.property.2
  linarith [mul_self_nonneg (tangent.val - 1/2)]

private theorem inwardBoxDepth_pos {time tangent : I}
    (ht : 0 < time) (hs : tangent ∈ Ioo (0 : I) 1) : 0 < inwardBoxDepth time tangent := by
  change 0 < time.val * (tangent.val * (1-tangent.val))
  exact mul_pos (show 0 < time.val from ht)
    (mul_pos (show 0 < tangent.val from hs.1) (sub_pos.mpr (show tangent.val < 1 from hs.2)))

private theorem inwardBoxDepth_zero_time (tangent : I) : inwardBoxDepth 0 tangent = 0 := by
  apply Subtype.ext
  change 0 * (tangent.val * (1-tangent.val)) = 0
  ring

private theorem inwardBoxDepth_zero_end {time tangent : I}
    (h : tangent = 0 ∨ tangent = 1) : inwardBoxDepth time tangent = 0 := by
  apply Subtype.ext
  rcases h with rfl | rfl
  · change time.val * (0 * (1-0)) = 0
    ring
  · change time.val * (1 * (1-1)) = 0
    ring

private theorem continuous_inwardBoxDepth :
    Continuous (fun z : I × I ↦ inwardBoxDepth z.1 z.2) :=
  (((continuous_subtype_val.comp continuous_fst).mul
      ((continuous_subtype_val.comp continuous_snd).mul
        (continuous_const.sub (continuous_subtype_val.comp continuous_snd))))).subtype_mk _

private theorem continuous_inwardBoxHeight :
    Continuous (fun z : (I × I) × I ↦ collarHeight (inwardBoxDepth z.2 z.1.1) z.1.2) := by
  let a (z : (I × I) × I) := (inwardBoxDepth z.2 z.1.1).val
  have ha : Continuous a := continuous_subtype_val.comp <|
    continuous_inwardBoxDepth.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst))
  exact (ha.add ((continuous_const.sub ha).mul
    (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))).subtype_mk _

private theorem inwardBoxHeight_pos {a u : I} (ha : a < 1) (h : 0 < a ∨ 0 < u) :
    0 < collarHeight a u := by
  change 0 < a.val + (1-a.val)*u.val
  have hd : 0 < 1-a.val := sub_pos.mpr ha
  rcases h with h | h
  · exact add_pos_of_pos_of_nonneg h (mul_nonneg hd.le u.property.1)
  · exact add_pos_of_nonneg_of_pos a.property.1 (mul_pos hd h)

private theorem inwardBoxHeight_inj {a : I} (ha : a < 1) : Injective (collarHeight a) := by
  intro x y h
  have he : a.val + (1-a.val)*x.val = a.val + (1-a.val)*y.val := congrArg Subtype.val h
  exact Subtype.ext (mul_left_cancel₀ (sub_ne_zero.mpr (ne_of_gt ha)) (add_left_cancel he))

private theorem inwardBoxHeight_one (a : I) : collarHeight a 1 = 1 := by
  apply Subtype.ext
  change a.val + (1-a.val)*1 = 1
  ring

private theorem inwardBoxHeight_zero_depth (u : I) : collarHeight 0 u = u := by
  apply Subtype.ext
  change 0 + (1-0)*u.val = u.val
  ring

private theorem range_inwardBoxHeight {a : I} (ha : a < 1) :
    range (collarHeight a) = Ici a := by
  have hd : 0 < 1-a.val := sub_pos.mpr ha
  apply Subset.antisymm
  · rintro _ ⟨u,rfl⟩
    change a.val ≤ a.val + (1-a.val)*u.val
    exact le_add_of_nonneg_right (mul_nonneg hd.le u.property.1)
  · intro u hu
    let v := (u.val-a.val)/(1-a.val)
    have hv : v ∈ I := ⟨div_nonneg (sub_nonneg.mpr hu) hd.le,
      (div_le_one₀ hd).mpr (sub_le_sub_right u.property.2 _)⟩
    refine ⟨⟨v,hv⟩,Subtype.ext ?_⟩
    change a.val+(1-a.val)*v = u.val
    dsimp only [v]
    field_simp
    ring

private theorem depth_lt_inwardBoxHeight {a u : I} (ha : a < 1) :
    a < collarHeight a u ↔ 0 < u := by
  change a.val < a.val + (1-a.val)*u.val ↔ (0 : ℝ) < u.val
  rw [lt_add_iff_pos_right, mul_pos_iff_of_pos_left (sub_pos.mpr (show a.val < 1 from ha))]

/-- A relative box gives an ambient inward push with a continuous time parameter. The
push fixes the three artificial edges and all points off the box. It preserves the
true interior, and for positive time every point of the open box core enters it. -/
theorem exists_inward_push_of_closed_box [CompactSpace X] {V : Set X}
    (c : I × I → X) (hc : Continuous c) (hInj : Injective c)
    (hOpen : IsOpen (c '' inwardBoxCore))
    (hInterior : ∀ z, c z ∈ V ↔ 0 < z.2) :
    ∃ push : X × I → X, Continuous push ∧
      (∀ a, Injective (fun z ↦ push (z,a))) ∧
      (∀ z, push (z,0) = z) ∧
      (∀ a, MapsTo (fun z ↦ push (z,a)) V V) ∧
      (∀ a, 0 < a → MapsTo (fun z ↦ push (z,a)) (c '' inwardBoxCore) V) ∧
      (∀ z a, push (z,a) ∉ V → push (z,a) = z) ∧
      (IsOpen V → ∀ a, IsOpenMap (fun x : V ↦ push (x.val,a))) ∧
      (∀ x ∉ V, ∀ a, push (x,a) ∈ V →
        push (x,a) ∈ closure (V \ range (fun z ↦ push (z,a)))) ∧
      (∀ a, ExteriorAttached V (range (fun z ↦ push (z,a)))ᶜ) ∧
      (∀ a b, b ∉ V → ∃ C : Set X, IsConnected C ∧ b ∈ C ∧ push (b,a) ∈ C ∧
        C \ {push (b,a)} ⊆ (range (fun z ↦ push (z,a)))ᶜ) := by
  classical
  let H := (hc.isClosedEmbedding hInj).isEmbedding.toHomeomorph
  let moved (z : (I × I) × I) : I × I :=
    (z.1.1, collarHeight (inwardBoxDepth z.2 z.1.1) z.1.2)
  have hmoved : Continuous moved :=
    (continuous_fst.comp continuous_fst).prodMk continuous_inwardBoxHeight
  let p (z : X × I) := if h : z.1 ∈ range c then c (moved (H.symm ⟨z.1,h⟩,z.2)) else z.1
  have hp (z : I × I) (a : I) : p (c z,a) = c (moved (z,a)) := by
    dsimp only [p]
    rw [dite_eq_left (mem_range_self z), IsEmbedding.toHomeomorph_symm_apply]
  have haway {x : X} (hx : x ∉ range c) (a : I) : p (x,a) = x := by
    dsimp only [p]
    exact dite_eq_right hx
  have hfix {x : X} (hx : x ∉ c '' inwardBoxCore) (a : I) : p (x,a) = x := by
    by_cases hr : x ∈ range c
    · obtain ⟨⟨s,u⟩,rfl⟩ := hr
      rw [hp]
      apply congrArg c
      refine Prod.ext (by rfl) ?_
      by_cases hs : s ∈ Ioo (0 : I) 1
      · have hu : u = 1 := eq_of_le_of_not_lt u.property.2
          (fun h ↦ hx ⟨(s,u),⟨hs,h⟩,rfl⟩)
        change collarHeight (inwardBoxDepth a s) u = u
        rw [hu, inwardBoxHeight_one]
      · have he : s = 0 ∨ s = 1 := by
          by_cases h : 0 < s
          · exact Or.inr (eq_of_le_of_not_lt s.property.2 (fun h' ↦ hs ⟨h,h'⟩))
          · exact Or.inl (le_antisymm (not_lt.mp h) s.property.1)
        change collarHeight (inwardBoxDepth a s) u = u
        rw [inwardBoxDepth_zero_end he, inwardBoxHeight_zero_depth]
    · exact haway hr a
  have hpcont : Continuous p := by
    let S : Set (X × I) := (range c) ×ˢ univ
    let D : Set (X × I) := (c '' inwardBoxCore)ᶜ ×ˢ univ
    have hS : IsClosed S := (isCompact_range hc).isClosed.prod isClosed_univ
    have hD : IsClosed D := hOpen.isClosed_compl.prod isClosed_univ
    have hps : ContinuousOn p S := by
      rw [continuousOn_iff_continuous_domRestrict]
      have h1 : Continuous (fun z : S ↦ (⟨z.val.1,z.property.1⟩ : range c)) :=
        (continuous_fst.comp continuous_subtype_val).subtype_mk _
      have h2 : Continuous (fun z : S ↦ z.val.2) := continuous_snd.comp continuous_subtype_val
      apply (hc.comp (hmoved.comp ((H.symm.continuous.comp h1).prodMk h2))).congr
      intro z
      change c (moved (H.symm ⟨z.val.1,z.property.1⟩,z.val.2)) = p z.val
      symm
      dsimp only [p]
      exact dite_eq_left z.property.1
    have hpd : ContinuousOn p D := continuous_fst.continuousOn.congr
      (fun z hz ↦ hfix hz.1 z.2)
    have hcov : S ∪ D = univ := eq_univ_of_forall fun z ↦ by
      by_cases h : z.1 ∈ range c
      · exact Or.inl ⟨h,mem_univ _⟩
      · exact Or.inr ⟨fun hz ↦ h (image_subset_range _ _ hz),mem_univ _⟩
    rw [← continuousOn_univ,← hcov]
    exact hps.union_of_isClosed hpd hS hD
  have hpinj (a : I) : Injective (fun z ↦ p (z,a)) := by
    intro x y he
    change p (x,a) = p (y,a) at he
    by_cases hx : x ∈ range c
    · obtain ⟨z,rfl⟩ := hx
      rw [hp] at he
      by_cases hy : y ∈ range c
      · obtain ⟨w,rfl⟩ := hy
        rw [hp] at he
        have hm := hInj he
        have hleft := congrArg (fun p : I × I ↦ p.1) hm
        change z.1 = w.1 at hleft
        have hright := congrArg (fun p : I × I ↦ p.2) hm
        change collarHeight (inwardBoxDepth a z.1) z.2 =
          collarHeight (inwardBoxDepth a w.1) w.2 at hright
        rw [← hleft] at hright
        exact congrArg c (Prod.ext hleft (inwardBoxHeight_inj (inwardBoxDepth_lt_one a z.1) hright))
      · exact False.elim (hy ((haway hy a ▸ he) ▸ mem_range_self _))
    · rw [haway hx a] at he
      by_cases hy : y ∈ range c
      · obtain ⟨w,rfl⟩ := hy
        rw [hp] at he
        exact False.elim (hx (he.symm ▸ mem_range_self _))
      · exact he.trans (haway hy a)
  have hpzero (x : X) : p (x,0) = x := by
    by_cases hx : x ∈ range c
    · obtain ⟨⟨s,u⟩,rfl⟩ := hx
      rw [hp]
      apply congrArg c
      exact Prod.ext rfl (by
        change collarHeight (inwardBoxDepth 0 s) u = u
        rw [inwardBoxDepth_zero_time, inwardBoxHeight_zero_depth])
    · exact haway hx 0
  have hpres (a : I) : MapsTo (fun z ↦ p (z,a)) V V := by
    intro x hx
    by_cases hr : x ∈ range c
    · obtain ⟨⟨s,u⟩,rfl⟩ := hr
      change p (c (s,u),a) ∈ V
      rw [hp, hInterior]
      exact inwardBoxHeight_pos (inwardBoxDepth_lt_one a s) (Or.inr ((hInterior _).1 hx))
    · change p (x,a) ∈ V
      rwa [haway hr a]
  have hcore (a : I) (ha : 0 < a) : MapsTo (fun z ↦ p (z,a)) (c '' inwardBoxCore) V := by
    rintro _ ⟨⟨s,u⟩,hu,rfl⟩
    change p (c (s,u),a) ∈ V
    rw [hp,hInterior]
    exact inwardBoxHeight_pos (inwardBoxDepth_lt_one a s) (Or.inl (inwardBoxDepth_pos ha hu.1))
  have hpmem (z : I × I) (a : I) :
      c z ∈ range (fun x ↦ p (x,a)) ↔ inwardBoxDepth a z.1 ≤ z.2 := by
    constructor
    · rintro ⟨x,hx⟩
      change p (x,a) = c z at hx
      by_cases hxr : x ∈ range c
      · obtain ⟨w,rfl⟩ := hxr
        change p (c w,a) = c z at hx
        rw [hp] at hx
        have he := hInj hx
        have h1 := congrArg (fun w : I × I ↦ w.1) he
        have h2 := congrArg (fun w : I × I ↦ w.2) he
        change w.1 = z.1 at h1
        change collarHeight (inwardBoxDepth a w.1) w.2 = z.2 at h2
        rw [h1] at h2
        rw [← h2,← mem_Ici,← range_inwardBoxHeight (inwardBoxDepth_lt_one a z.1)]
        exact mem_range_self w.2
      · exact (hxr ((haway hxr a ▸ hx) ▸ mem_range_self z)).elim
    · intro hz
      obtain ⟨u,hu⟩ := (show z.2 ∈ range (collarHeight (inwardBoxDepth a z.1)) by
        rwa [range_inwardBoxHeight (inwardBoxDepth_lt_one a z.1)])
      exact ⟨c (z.1,u),by
        change p (c (z.1,u),a) = c z
        rw [hp]
        exact congrArg c (Prod.ext rfl hu)⟩
  refine ⟨p,hpcont,hpinj,hpzero,hpres,hcore,?_,?_,?_,?_,?_⟩
  · intro x a hx
    by_cases ha : 0 < a
    · exact hfix (fun hc' ↦ hx (hcore a ha hc')) a
    · have he : a = 0 := le_antisymm (not_lt.mp ha) a.property.1
      rw [he,hpzero]
  · intro hV a
    have hE : IsEmbedding (fun x : V ↦ p (x.val,a)) :=
      ((hpcont.comp (continuous_id.prodMk continuous_const)).isClosedEmbedding (hpinj a)).isEmbedding.comp
        IsEmbedding.subtypeVal
    refine ((isOpenEmbedding_iff _).2 ⟨hE,?_⟩).isOpenMap
    let G : Set (I × I) := {z | z.2 ≤ inwardBoxDepth a z.1}
    have hG : IsClosed G := isClosed_le continuous_snd
      (continuous_inwardBoxDepth.comp (continuous_const.prodMk continuous_fst))
    have hGc : IsClosed (c '' G) := (hG.isCompact.image hc).isClosed
    have hr : range (fun x : V ↦ p (x.val,a)) = V ∩ (c '' G)ᶜ := by
      apply Subset.antisymm
      · rintro _ ⟨⟨x,hx⟩,rfl⟩
        refine ⟨hpres a hx,?_⟩
        rintro ⟨z,hz,he⟩
        by_cases hxr : x ∈ range c
        · obtain ⟨w,rfl⟩ := hxr
          change c z = p (c w,a) at he
          rw [hp] at he
          obtain rfl := hInj he
          exact (depth_lt_inwardBoxHeight (inwardBoxDepth_lt_one a w.1)).mpr
            ((hInterior _).mp hx) |>.not_ge hz
        · change c z = p (x,a) at he
          rw [haway hxr a] at he
          exact hxr (he ▸ mem_range_self z)
      · rintro x ⟨hx,hxG⟩
        by_cases hxr : x ∈ range c
        · obtain ⟨z,rfl⟩ := hxr
          have hz : inwardBoxDepth a z.1 < z.2 :=
            lt_of_not_ge (fun h ↦ hxG ⟨z,h,rfl⟩)
          obtain ⟨u,hu⟩ := (show z.2 ∈ range (collarHeight (inwardBoxDepth a z.1)) by
            rw [range_inwardBoxHeight (inwardBoxDepth_lt_one a z.1)]
            exact hz.le)
          have hu' : 0 < u := (depth_lt_inwardBoxHeight (inwardBoxDepth_lt_one a z.1)).mp
            (hu.symm ▸ hz)
          exact ⟨⟨c (z.1,u),(hInterior _).mpr hu'⟩,by
            change p (c (z.1,u),a) = c z
            rw [hp]
            exact congrArg c (Prod.ext rfl hu)⟩
        · exact ⟨⟨x,hx⟩,haway hxr a⟩
    rw [hr]
    exact hV.inter hGc.isOpen_compl
  · intro x hx a hpv
    have hxr : x ∈ range c := by
      by_contra hn
      exact hx (haway hn a ▸ hpv)
    obtain ⟨⟨s,u⟩,rfl⟩ := hxr
    have hu : u = 0 := le_antisymm (not_lt.mp (fun h ↦ hx ((hInterior _).mpr h))) u.property.1
    subst u
    let d := inwardBoxDepth a s
    have hp0 : p (c (s,0),a) = c (s,d) := by
      rw [hp]
      exact congrArg c (Prod.ext rfl (collarHeight_zero _))
    rw [hp0] at hpv ⊢
    have hd : 0 < d := (hInterior _).mp hpv
    have hMem : d ∈ closure (Ioo (0 : I) d) := by
      rw [closure_Ioo hd.ne]
      exact ⟨hd.le,le_rfl⟩
    have hco : Continuous (fun u : I ↦ c (s,u)) :=
      hc.comp (continuous_const.prodMk continuous_id)
    apply closure_mono _ (hco.continuousAt.continuousWithinAt.mem_closure_image hMem)
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨(hInterior (s,t)).mpr ht.1,fun h ↦ ht.2.not_ge ((hpmem (s,t) a).mp h)⟩

  · intro a x hx
    have hxr : x ∈ range c := by
      by_contra hn
      exact hx ⟨x,haway hn a⟩
    obtain ⟨⟨s,u⟩,rfl⟩ := hxr
    have hu : u < inwardBoxDepth a s :=
      lt_of_not_ge (fun h ↦ hx ((hpmem (s,u) a).mpr h))
    let q (t : I) := c (s,t)
    have hq : Continuous q := hc.comp (continuous_const.prodMk continuous_id)
    let C := q '' Icc 0 u
    refine ⟨C,(isConnected_Icc (show (0 : I) ≤ u from u.property.1)).image _ hq.continuousOn,
      mem_image_of_mem q ⟨u.property.1,le_rfl⟩,?_,?_⟩
    · rintro _ ⟨t,ht,rfl⟩
      exact fun h ↦ (ht.2.trans_lt hu).not_ge ((hpmem (s,t) a).mp h)
    · exact ⟨q 0,mem_image_of_mem q ⟨le_rfl,u.property.1⟩,
        fun h ↦ (lt_irrefl (0 : I)) ((hInterior (s,0)).mp h)⟩
  · intro a x hx
    by_cases hxr : x ∈ range c
    · obtain ⟨⟨s,u⟩,rfl⟩ := hxr
      have hu : u = 0 := le_antisymm (not_lt.mp (fun h ↦ hx ((hInterior _).mpr h))) u.property.1
      subst u
      let d := inwardBoxDepth a s
      have hp0 : p (c (s,0),a) = c (s,d) := by
        rw [hp]
        exact congrArg c (Prod.ext rfl (collarHeight_zero _))
      rw [hp0]
      let q (t : I) := c (s,t)
      have hq : Continuous q := hc.comp (continuous_const.prodMk continuous_id)
      let C := q '' Icc 0 d
      refine ⟨C,(isConnected_Icc (show (0 : I) ≤ d from d.property.1)).image _ hq.continuousOn,
        mem_image_of_mem q ⟨le_rfl,d.property.1⟩,
        mem_image_of_mem q ⟨d.property.1,le_rfl⟩,?_⟩
      rintro _ ⟨⟨t,ht,rfl⟩,hne⟩ h
      have ht' : d ≤ t := (hpmem (s,t) a).mp h
      exact hne (congrArg q ((show t ≤ d from ht.2).antisymm ht'))
    · rw [haway hxr a]
      exact ⟨{x},isConnected_singleton,mem_singleton x,mem_singleton x,
        fun _ h ↦ (h.2 h.1).elim⟩

/-- Finitely many independent local pushes can be composed at the same time parameter.
Each local map may change points already inside; its outside-interior output is fixed.
Consequently no compatibility of the inward directions on overlaps is required. -/
theorem exists_global_inward_push [CompactSpace X] {V : Set X} (hV : IsOpen V)
    (hLocal : ∀ x : (↥Vᶜ), ∃ W : Set X, IsOpen W ∧ x.val ∈ W ∧
      ∃ push : X × I → X, Continuous push ∧
        (∀ a, Injective (fun z ↦ push (z,a))) ∧
        (∀ z, push (z,0) = z) ∧
        (∀ a, MapsTo (fun z ↦ push (z,a)) V V) ∧
        (∀ a, 0 < a → MapsTo (fun z ↦ push (z,a)) W V) ∧
        (∀ z a, push (z,a) ∉ V → push (z,a) = z) ∧
        (∀ a, IsOpenMap (fun x : V ↦ push (x.val,a))) ∧
        (∀ x ∉ V, ∀ a, push (x,a) ∈ V →
          push (x,a) ∈ closure (V \ range (fun z ↦ push (z,a)))) ∧
        (∀ a, ExteriorAttached V (range (fun z ↦ push (z,a)))ᶜ) ∧
        (∀ a b, b ∉ V → ∃ C : Set X, IsConnected C ∧ b ∈ C ∧ push (b,a) ∈ C ∧
          C \ {push (b,a)} ⊆ (range (fun z ↦ push (z,a)))ᶜ)) :
    ∃ F : X × I → X, Continuous F ∧
      (∀ a, IsClosedEmbedding (fun z ↦ F (z,a))) ∧
      (∀ z, F (z,0) = z) ∧
      (∀ a, MapsTo (fun z ↦ F (z,a)) V V) ∧
      (∀ a, 0 < a → range (fun z ↦ F (z,a)) ⊆ V) ∧
      (∀ a, ∃ step : InwardExteriorStep V, step.push = fun z ↦ F (z,a)) := by
  classical
  choose W hWo hWx g hg hgInj hgZero hgV hgW hgFix hgOpen hgRemoved hgAttach hgRoute using hLocal
  have hcover : Vᶜ ⊆ ⋃ x, W x := fun x hx ↦ mem_iUnion.mpr ⟨⟨x,hx⟩,hWx ⟨x,hx⟩⟩
  obtain ⟨t,ht⟩ := hV.isClosed_compl.isCompact.elim_finite_subcover W hWo hcover
  have hfinite (s : Finset (↥Vᶜ)) :
      ∃ F : X × I → X, Continuous F ∧
        (∀ a, Injective (fun z ↦ F (z,a))) ∧
        (∀ z, F (z,0) = z) ∧
        (∀ a, MapsTo (fun z ↦ F (z,a)) V V) ∧
        (∀ a, 0 < a → MapsTo (fun z ↦ F (z,a)) (⋃ i ∈ s, W i) V) ∧
        (∀ z a, F (z,a) ∉ V → F (z,a) = z) ∧
        (∀ a, ∃ step : InwardExteriorStep V, step.push = fun z ↦ F (z,a)) := by
    induction s using Finset.induction_on with
    | empty =>
        exact ⟨Prod.fst,continuous_fst,fun _ ↦ injective_id,fun _ ↦ rfl,fun _ ↦ mapsTo_id _,
          (fun _ _ _ h ↦ False.elim (by simp at h)),fun _ _ _ ↦ rfl,
          fun _ ↦ ⟨InwardExteriorStep.id V,rfl⟩⟩
    | @insert i s _ ih =>
        obtain ⟨F,hF,hFI,hF0,hFV,hFW,hFix,hFStep⟩ := ih
        let G (p : X × I) := g i (F p,p.2)
        refine ⟨G,(hg i).comp (hF.prodMk continuous_snd),fun a ↦ (hgInj i a).comp (hFI a),
          fun z ↦ ?_,fun a ↦ (hgV i a).comp (hFV a),?_,?_,?_⟩
        · change g i (F (z,0),0) = z
          rw [hF0,hgZero]
        · intro a ha x hx
          change g i (F (x,a),a) ∈ V
          by_cases h : F (x,a) ∈ V
          · exact hgV i a h
          · have hxw := mem_iUnion.mp hx
            obtain ⟨j,hj⟩ := hxw
            obtain ⟨hjs,hxj⟩ := mem_iUnion.mp hj
            rcases Finset.mem_insert.mp hjs with rfl | hj
            · rw [hFix x a h]
              exact hgW j a ha hxj
            · exact False.elim (h (hFW a ha (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hj,hxj⟩⟩)))
        · intro z a hz
          have h : F (z,a) ∉ V := fun hy ↦ hz (hgV i a hy)
          exact (hgFix i (F (z,a)) a hz).trans (hFix z a h)
        · intro a
          obtain ⟨old,he⟩ := hFStep a
          let new : InwardExteriorStep V :=
            ⟨⟨(fun x ↦ g i (x,a)),(hg i).comp (continuous_id.prodMk continuous_const),
              hgInj i a,hgV i a,
              fun _ hW hWV ↦ InwardPushStep.isOpen_image_of_isOpenMap_domRestrict (hgOpen i a) hW hWV,
              fun x hx h ↦ hgRemoved i x hx a h⟩,hgAttach i a,hgRoute i a⟩
          refine ⟨new.comp old,?_⟩
          change new.push ∘ old.push = _
          rw [he]
          rfl
  obtain ⟨F,hF,hFI,hF0,hFV,hFW,_,hFStep⟩ := hfinite t
  refine ⟨F,hF,fun a ↦ (hF.comp (continuous_id.prodMk continuous_const)).isClosedEmbedding (hFI a),
    hF0,hFV,?_,hFStep⟩
  rintro a ha _ ⟨x,rfl⟩
  by_cases hx : x ∈ V
  · exact hFV a hx
  · exact hFW a ha (ht hx)

/-- A finite-cover argument constructs an ambient embedding into the interior
from actual local relative boxes at every boundary point. -/
theorem exists_global_inward_push_of_closed_boxes [CompactSpace X] {V : Set X} (hV : IsOpen V)
    (hBoxes : ∀ x ∉ V, ∃ c : I × I → X, Continuous c ∧ Injective c ∧
      IsOpen (c '' inwardBoxCore) ∧ x ∈ c '' inwardBoxCore ∧
      (∀ z, c z ∈ V ↔ 0 < z.2)) :
    ∃ F : X × I → X, Continuous F ∧
      (∀ a, IsClosedEmbedding (fun z ↦ F (z,a))) ∧
      (∀ z, F (z,0) = z) ∧
      (∀ a, MapsTo (fun z ↦ F (z,a)) V V) ∧
      (∀ a, 0 < a → range (fun z ↦ F (z,a)) ⊆ V) ∧
      (∀ a, ∃ step : InwardExteriorStep V, step.push = fun z ↦ F (z,a)) :=
  exists_global_inward_push hV fun x ↦ by
    obtain ⟨c,hc,hi,ho,hx,hInt⟩ := hBoxes x.val x.property
    obtain ⟨push,hp,hpi,hp0,hpV,hpW,hFix,hOpen,hRemoved,hAttach,hRoute⟩ :=
      exists_inward_push_of_closed_box c hc hi ho hInt
    exact ⟨c '' inwardBoxCore,ho,hx,push,hp,hpi,hp0,hpV,hpW,hFix,hOpen hV,hRemoved,hAttach,hRoute⟩

end LeanGeometry.Ilmanen1995
