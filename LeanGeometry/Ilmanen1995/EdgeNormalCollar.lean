module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Thin collars of compact embedded arcs -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology
open scoped ContDiff

/-- A map continuous and locally injective along a compact set, and
injective on the set itself, is injective on a single open neighborhood
of that set. The compactness argument excludes collisions away from the
diagonal as well as collisions inside any one local chart. -/
public theorem exists_open_injOn_neighborhood_of_isCompact
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {C : Set X} (hC : IsCompact C) {F : X → Y}
    (hCont : ∀ p ∈ C, ContinuousAt F p) (hInj : InjOn F C)
    (hLocal : ∀ p ∈ C, ∃ N ∈ 𝓝 p, InjOn F N) :
    ∃ U : Set X, IsOpen U ∧ C ⊆ U ∧ InjOn F U := by
  let good : Set (X × X) := {q | F q.1 = F q.2 → q.1 = q.2}
  have hNear : C ×ˢ C ⊆ interior good := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    apply mem_interior_iff_mem_nhds.mpr
    by_cases heq : x = y
    · subst y
      obtain ⟨N,hN,hi⟩ := hLocal x hx
      have hNN : N ×ˢ N ∈ 𝓝 (x,x) := by
        rw [nhds_prod_eq]
        exact prod_mem_prod hN hN
      exact mem_of_superset hNN (fun _ hp ↦ hi hp.1 hp.2)
    · have hne : F x ≠ F y := fun h ↦ heq (hInj hx hy h)
      have hLeft : ContinuousAt (fun q : X × X ↦ F q.1) (x,y) :=
        (hCont x hx).comp continuousAt_fst
      have hRight : ContinuousAt (fun q : X × X ↦ F q.2) (x,y) :=
        (hCont y hy).comp continuousAt_snd
      have h' : ∀ᶠ q in 𝓝 (x,y), F q.1 ≠ F q.2 :=
        (hLeft.ne_iff_eventually_ne hRight).mp hne
      exact h'.mono fun _ hp h ↦ (hp h).elim
  obtain ⟨U,V,hU,hV,hCU,hCV,hUV⟩ := generalized_tube_lemma hC hC isOpen_interior hNear
  refine ⟨U ∩ V,hU.inter hV,fun _ hp ↦ ⟨hCU hp,hCV hp⟩,?_⟩
  intro x hx y hy
  have hxy : (x,y) ∈ good := interior_subset (hUV (show (x,y) ∈ U ×ˢ V from ⟨hx.1,hy.2⟩))
  exact hxy

/-- A compact parameter core admits a uniform product thickness inside a
prescribed open domain. The thickened parameter neighborhood stays injective. -/
public theorem exists_injOn_product_thickening
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {K : Set X} (hK : IsCompact K) {W : Set (X × ℝ)} (hW : IsOpen W)
    (hKW : K ×ˢ ({0} : Set ℝ) ⊆ W) {F : X × ℝ → Y}
    (hCont : ∀ x ∈ K, ContinuousAt F (x,0))
    (hCore : InjOn (fun x ↦ F (x,0)) K)
    (hLocal : ∀ x ∈ K, ∃ N ∈ 𝓝 (x,0), InjOn F N) :
    ∃ (U : Set X) (ε : ℝ), IsOpen U ∧ K ⊆ U ∧ 0 < ε ∧
      U ×ˢ Icc (-ε) ε ⊆ W ∧ InjOn F (U ×ˢ Icc (-ε) ε) := by
  let C := K ×ˢ ({0} : Set ℝ)
  have hC : IsCompact C := hK.prod isCompact_singleton
  have hContinuous (p : X × ℝ) (hp : p ∈ C) : ContinuousAt F p := by
    obtain ⟨x,t⟩ := p
    obtain ⟨hx,ht⟩ := hp
    have ht0 : t = 0 := ht
    subst t
    exact hCont x hx
  have hInjective : InjOn F C := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩ ⟨y,s⟩ ⟨hy,hs⟩ heq
    have ht0 : t = 0 := ht
    have hs0 : s = 0 := hs
    subst t
    subst s
    exact Prod.ext (hCore hx hy heq) rfl
  have hLoc (p : X × ℝ) (hp : p ∈ C) : ∃ N ∈ 𝓝 p, InjOn F N := by
    obtain ⟨x,t⟩ := p
    obtain ⟨hx,ht⟩ := hp
    have ht0 : t = 0 := ht
    subst t
    exact hLocal x hx
  obtain ⟨O,hO,hCO,hInj⟩ :=
    exists_open_injOn_neighborhood_of_isCompact hC hContinuous hInjective hLoc
  obtain ⟨U,V,hU,hV,hKU,h0V,hUV⟩ := generalized_tube_lemma hK isCompact_singleton
    (hO.inter hW) (fun _ hp ↦ ⟨hCO hp,hKW hp⟩)
  obtain ⟨d,hd,hdV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (h0V (mem_singleton 0)))
  let ε := d/2
  have hε : 0 < ε := half_pos hd
  have hE : Icc (-ε) ε ⊆ V := by
    intro t ht
    apply hdV
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using
      (abs_le.mpr ht).trans_lt (half_lt_self hd)
  have hSub := (prod_mono_right hE).trans hUV
  exact ⟨U,ε,hU,hKU,hε,hSub.trans inter_subset_right,hInj.mono (hSub.trans inter_subset_left)⟩

local notation "Plane" => ℝ × ℝ

/-- The oriented determinant of two vectors in planar coordinates. -/
@[expose] public def planarEdgeCross (u v : Plane) : ℝ :=
  u.1 * v.2 - u.2 * v.1

/-- The product map obtained by adding a transverse offset to the arc. -/
@[expose] public def planarEdgeOffset (γ N : ℝ → Plane) (p : Plane) : Plane :=
  γ p.1 + p.2 • N p.1

private theorem planarEdgeOffset_contDiffAt {U : Set ℝ} (hU : IsOpen U)
    {γ N : ℝ → Plane} (hγ : ContDiffOn ℝ 1 γ U) (hN : ContDiffOn ℝ 1 N U)
    {p : Plane} (hp : p.1 ∈ U) :
    ContDiffAt ℝ 1 (planarEdgeOffset γ N) p := by
  exact (((hγ p.1 hp).contDiffAt (hU.mem_nhds hp)).comp p contDiff_fst.contDiffAt).add
    (contDiff_snd.contDiffAt.smul (((hN p.1 hp).contDiffAt (hU.mem_nhds hp)).comp p contDiff_fst.contDiffAt))

private noncomputable def planarEdgeDerivative (v n : Plane) : Plane →L[ℝ] Plane :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight n

private theorem planarEdgeDerivative_apply (v n p : Plane) :
    planarEdgeDerivative v n p = p.1 • v + p.2 • n := rfl

private theorem planarEdgeDerivative_injective {v n : Plane} (h : planarEdgeCross v n ≠ 0) :
    Injective (planarEdgeDerivative v n) := by
  change Injective (planarEdgeDerivative v n).toLinearMap
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro p hp
  change planarEdgeDerivative v n p = 0 at hp
  rw [planarEdgeDerivative_apply] at hp
  have h₁ : p.1 * v.1 + p.2 * n.1 = 0 := congrArg Prod.fst hp
  have h₂ : p.1 * v.2 + p.2 * n.2 = 0 := congrArg Prod.snd hp
  have hp₁ : p.1 * planarEdgeCross v n = 0 := by
    unfold planarEdgeCross
    linear_combination n.2 * h₁ - n.1 * h₂
  have hp₂ : p.2 * planarEdgeCross v n = 0 := by
    unfold planarEdgeCross
    linear_combination v.1 * h₂ - v.2 * h₁
  exact Prod.ext ((mul_eq_zero.mp hp₁).resolve_right h) ((mul_eq_zero.mp hp₂).resolve_right h)

/-- A C¹ transverse vector field gives a genuine invertible differential
of the offset map at the central arc. -/
public theorem hasFDerivAt_planarEdgeOffset_center {γ N : ℝ → Plane} {v n : Plane} {t : ℝ}
    (hγ : HasDerivAt γ v t) (hN : HasDerivAt N n t)
    (hTrans : planarEdgeCross v (N t) ≠ 0) :
    ∃ L : Plane ≃L[ℝ] Plane, HasFDerivAt (planarEdgeOffset γ N) (L : Plane →L[ℝ] Plane) (t,0) ∧
      ∀ p : Plane, L p = p.1 • v + p.2 • N t := by
  let D := planarEdgeDerivative v (N t)
  have hinj : Injective D := planarEdgeDerivative_injective hTrans
  have hsurj : Surjective D := LinearMap.injective_iff_surjective.mp hinj
  let L : Plane ≃L[ℝ] Plane := ContinuousLinearEquiv.ofBijective D
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)
  have hLD : (L : Plane →L[ℝ] Plane) = D := ContinuousLinearEquiv.coe_ofBijective _ _ _
  refine ⟨L, ?_, fun p ↦ congrArg (fun x : Plane →L[ℝ] Plane ↦ x p) hLD⟩
  rw [hLD]
  let a := ContinuousLinearMap.fst ℝ ℝ ℝ
  let b := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hA := hγ.hasFDerivAt.comp (t, (0 : ℝ)) a.hasFDerivAt
  have hB := hN.hasFDerivAt.comp (t, (0 : ℝ)) a.hasFDerivAt
  have hh := hA.add (b.hasFDerivAt.smul hB)
  have hMap : D = ContinuousLinearMap.toSpanSingleton ℝ v ∘SL a +
      (b (t, 0) • (ContinuousLinearMap.toSpanSingleton ℝ n ∘SL a) +
        b.smulRight ((N ∘ a) (t, 0))) := by
    apply ContinuousLinearMap.ext
    intro q
    simp [D, planarEdgeDerivative_apply, a, b]
  exact hMap.symm ▸ hh

private theorem exists_planar_openPartialHomeomorph_of_injOn
    {F : Plane → Plane} {S : Set Plane} (hS : IsOpen S) (hF : ContDiffOn ℝ 1 F S)
    (hInj : InjOn F S)
    (hReg : ∀ p ∈ S, ∃ L : Plane ≃L[ℝ] Plane, HasFDerivAt F (L : Plane →L[ℝ] Plane) p) :
    ∃ e : OpenPartialHomeomorph Plane Plane, e.source = S ∧ (e : Plane → Plane) = F ∧
      ContDiffOn ℝ 1 e e.source ∧ ContDiffOn ℝ 1 e.symm e.target := by
  let equiv := hInj.toPartialEquiv F S
  have hOpenMap : IsOpenMap (S.domRestrict F) := by
    intro t ht
    obtain ⟨Q,hQ,rfl⟩ := isOpen_induced_iff.mp ht
    have hImage : (S.domRestrict F) '' (Subtype.val ⁻¹' Q) = F '' (S ∩ Q) := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨x,⟨x.property,hx⟩,rfl⟩
      · rintro ⟨x,hx,rfl⟩
        exact ⟨⟨x,hx.1⟩,hx.2,rfl⟩
    rw [hImage,isOpen_iff_mem_nhds]
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨L,hL⟩ := hReg p hp.1
    have hC := (hF p hp.1).contDiffAt (hS.mem_nhds hp.1)
    let e := hC.toOpenPartialHomeomorph F hL one_ne_zero
    have hEq : (e : Plane → Plane) = F := hC.toOpenPartialHomeomorph_coe hL one_ne_zero
    have hSrc : p ∈ e.source := hC.mem_toOpenPartialHomeomorph_source hL one_ne_zero
    have hOp : IsOpen (e '' ((S ∩ Q) ∩ e.source)) :=
      e.isOpen_image_of_subset_source ((hS.inter hQ).inter e.open_source) inter_subset_right
    rw [hEq] at hOp
    exact mem_of_superset (hOp.mem_nhds (mem_image_of_mem _ ⟨hp,hSrc⟩))
      (image_mono inter_subset_left)
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict equiv hF.continuousOn hOpenMap hS
  refine ⟨e,rfl,rfl,hF,?_⟩
  intro y hy
  have hy' : e.symm y ∈ S := e.map_target hy
  obtain ⟨L,hL⟩ := hReg (e.symm y) hy'
  exact (e.contDiffAt_symm hy hL ((hF _ hy').contDiffAt (hS.mem_nhds hy'))).contDiffWithinAt

/-- A compact embedded planar arc with a C¹ transverse field extends to
one C¹ product collar. The closed-width strip fits in a prescribed open
parameter domain, and its compact section over the original core is
a closed embedding. -/
public theorem exists_c1_planar_edge_transverse_collar
    {K U : Set ℝ} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {γ N : ℝ → Plane} (hγ : ContDiffOn ℝ 1 γ U) (hN : ContDiffOn ℝ 1 N U)
    (hInj : InjOn γ K) (hTrans : ∀ t ∈ K, planarEdgeCross (deriv γ t) (N t) ≠ 0)
    {W : Set Plane} (hW : IsOpen W) (hKW : K ×ˢ ({0} : Set ℝ) ⊆ W) :
    ∃ (J : Set ℝ) (ε : ℝ) (e : OpenPartialHomeomorph Plane Plane),
      IsOpen J ∧ K ⊆ J ∧ 0 < ε ∧ J ×ˢ Icc (-ε) ε ⊆ W ∧
      e.source = J ×ˢ Ioo (-ε) ε ∧ (e : Plane → Plane) = planarEdgeOffset γ N ∧
      ContDiffOn ℝ 1 e e.source ∧ ContDiffOn ℝ 1 e.symm e.target ∧
      IsClosedEmbedding (fun p : K ×ˢ Icc (-ε) ε ↦ planarEdgeOffset γ N p.val) := by
  let F := planarEdgeOffset γ N
  let T : Set Plane := Prod.fst ⁻¹' U
  let Reg : Set Plane :=
    {p | ∃ L : Plane ≃L[ℝ] Plane, HasFDerivAt F (L : Plane →L[ℝ] Plane) p}
  have hT : IsOpen T := hU.preimage continuous_fst
  have hC (p : Plane) (hp : p ∈ T) : ContDiffAt ℝ 1 F p :=
    planarEdgeOffset_contDiffAt hU hγ hN hp
  have hCore (t : ℝ) (ht : t ∈ K) : (t,0) ∈ Reg := by
    have hg := ((hγ t (hKU ht)).contDiffAt (hU.mem_nhds (hKU ht))).differentiableAt_one.hasDerivAt
    have hn := ((hN t (hKU ht)).contDiffAt (hU.mem_nhds (hKU ht))).differentiableAt_one.hasDerivAt
    obtain ⟨L,hL,_⟩ := hasFDerivAt_planarEdgeOffset_center hg hn (hTrans t ht)
    exact ⟨L,hL⟩
  have hReg (t : ℝ) (ht : t ∈ K) : (t,0) ∈ interior Reg := by
    obtain ⟨L,hL⟩ := hCore t ht
    have hLnear := (hC (t,0) (hKU ht)).continuousAt_fderiv one_ne_zero
      |>.preimage_mem_nhds (hL.fderiv.symm ▸ L.nhds)
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hLnear,hT.mem_nhds (hKU ht : (t,0) ∈ T)] with p hp hpT
    obtain ⟨D,hD⟩ := hp
    exact ⟨D,hD ▸ (hC p hpT).differentiableAt_one.hasFDerivAt⟩
  let W' := W ∩ (T ∩ interior Reg)
  have hW' : IsOpen W' := hW.inter (hT.inter isOpen_interior)
  have hKW' : K ×ˢ ({0} : Set ℝ) ⊆ W' := by
    rintro ⟨t,s⟩ ⟨ht,hs⟩
    have hs0 : s = 0 := hs
    subst s
    exact ⟨hKW ⟨ht,mem_singleton 0⟩,hKU ht,hReg t ht⟩
  have hLocal (t : ℝ) (ht : t ∈ K) : ∃ B ∈ 𝓝 (t,0), InjOn F B := by
    obtain ⟨L,hL⟩ := hCore t ht
    have hC' := hC (t,0) (hKU ht)
    let h := hC'.toOpenPartialHomeomorph F hL one_ne_zero
    exact ⟨h.source,h.open_source.mem_nhds (hC'.mem_toOpenPartialHomeomorph_source hL one_ne_zero),
      (hC'.toOpenPartialHomeomorph_coe hL one_ne_zero) ▸ h.injOn⟩
  have hInjCore : InjOn (fun t ↦ F (t,0)) K := by
    simpa [F, planarEdgeOffset] using hInj
  obtain ⟨J,ε,hJ,hKJ,hε,hSub,hStrip⟩ := exists_injOn_product_thickening hK hW' hKW'
    (fun t ht ↦ (hC (t,0) (hKU ht)).continuousAt) hInjCore hLocal
  let S := J ×ˢ Ioo (-ε) ε
  have hSS : S ⊆ J ×ˢ Icc (-ε) ε := prod_mono_right Ioo_subset_Icc_self
  have hS : IsOpen S := hJ.prod isOpen_Ioo
  have hC' : ContDiffOn ℝ 1 F S :=
    fun p hp ↦ (hC p (hSub (hSS hp)).2.1).contDiffWithinAt
  obtain ⟨e,heS,heF,heC,heInv⟩ := exists_planar_openPartialHomeomorph_of_injOn hS hC'
    (hStrip.mono hSS) (fun p hp ↦ (show p ∈ Reg from interior_subset (hSub (hSS hp)).2.2))
  refine ⟨J,ε,e,hJ,hKJ,hε,hSub.trans inter_subset_left,heS,heF,heC,heInv,?_⟩
  let A := K ×ˢ Icc (-ε) ε
  let : CompactSpace A := isCompact_iff_compactSpace.mp (hK.prod isCompact_Icc)
  have hAS : A ⊆ J ×ˢ Icc (-ε) ε := prod_mono_left hKJ
  have hCA : ContinuousOn F A := fun p hp ↦ (hC p (hSub (hAS hp)).2.1).continuousAt.continuousWithinAt
  exact hCA.domRestrict.isClosedEmbedding
    (fun x y h ↦ Subtype.ext (hStrip (hAS x.property) (hAS y.property) h))

/-- Positive quarter-turn in the two planar coordinates. -/
@[expose] public def planarEdgeLeftNormal (v : Plane) : Plane := (-v.2,v.1)

/-- The coordinate quarter-turn is transverse to each nonzero vector
with positive orientation. -/
public theorem planarEdgeCross_leftNormal_pos {v : Plane} (hv : v ≠ 0) :
    0 < planarEdgeCross v (planarEdgeLeftNormal v) := by
  have hp (i : ℝ) : 0 ≤ i ^ 2 := sq_nonneg _
  change 0 < v.1 * v.1 - v.2 * -v.2
  by_cases h : v.1 = 0
  · have h₂ : v.2 ≠ 0 := fun hz ↦ hv (Prod.ext h hz)
    nlinarith [sq_pos_of_ne_zero h₂]
  · nlinarith [sq_pos_of_ne_zero h,hp v.2]

/-- The exact coordinate-normal offsets of a regular embedded C² arc
give a C¹ collar with a C¹ inverse on its open image. -/
public theorem exists_c1_planar_edge_normal_collar
    {K U : Set ℝ} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {γ : ℝ → Plane} (hγ : ContDiffOn ℝ 2 γ U) (hInj : InjOn γ K)
    (hVel : ∀ t ∈ K, deriv γ t ≠ 0)
    {W : Set Plane} (hW : IsOpen W) (hKW : K ×ˢ ({0} : Set ℝ) ⊆ W) :
    let F := planarEdgeOffset γ (planarEdgeLeftNormal ∘ deriv γ)
    ∃ (J : Set ℝ) (ε : ℝ) (e : OpenPartialHomeomorph Plane Plane),
      IsOpen J ∧ K ⊆ J ∧ 0 < ε ∧ J ×ˢ Icc (-ε) ε ⊆ W ∧
      e.source = J ×ˢ Ioo (-ε) ε ∧ (e : Plane → Plane) = F ∧
      ContDiffOn ℝ 1 e e.source ∧ ContDiffOn ℝ 1 e.symm e.target ∧
      IsClosedEmbedding (fun p : K ×ˢ Icc (-ε) ε ↦ F p.val) := by
  have hγ₁ : ContDiffOn ℝ 1 γ U := hγ.of_le (by norm_num)
  have hd : ContDiffOn ℝ 1 (deriv γ) U :=
    ((contDiffOn_succ_iff_deriv_of_isOpen hU).mp hγ).2.2
  have hN : ContDiff ℝ 1 planarEdgeLeftNormal := by
    exact contDiff_snd.neg.prodMk contDiff_fst
  exact exists_c1_planar_edge_transverse_collar hK hU hKU hγ₁ (hN.comp_contDiffOn hd) hInj
    (fun t ht ↦ (planarEdgeCross_leftNormal_pos (hVel t ht)).ne') hW hKW

private theorem abs_planarEdgeCross_le (v n : Plane) :
    |planarEdgeCross v n| ≤ 2 * ‖v‖ * ‖n‖ := by
  have h₁ : |v.1| * |n.2| ≤ ‖v‖ * ‖n‖ :=
    mul_le_mul (le_max_left ..) (le_max_right ..) (abs_nonneg _) (norm_nonneg _)
  have h₂ : |v.2| * |n.1| ≤ ‖v‖ * ‖n‖ :=
    mul_le_mul (le_max_right ..) (le_max_left ..) (abs_nonneg _) (norm_nonneg _)
  calc
    |planarEdgeCross v n| ≤ |v.1| * |n.2| + |v.2| * |n.1| := by
      simpa only [planarEdgeCross, abs_mul, abs_neg, sub_eq_add_neg] using
        abs_add_le (v.1 * n.2) (-(v.2 * n.1))
    _ ≤ 2 * ‖v‖ * ‖n‖ := by linarith

private theorem norm_sq_le_planarEdgeCross_leftNormal (v : Plane) :
    ‖v‖ ^ 2 ≤ planarEdgeCross v (planarEdgeLeftNormal v) := by
  change (max |v.1| |v.2|) ^ 2 ≤ v.1 * v.1 - v.2 * -v.2
  rw [max_def]
  split
  · nlinarith [sq_abs v.2, sq_nonneg v.1]
  · nlinarith [sq_abs v.1, sq_nonneg v.2]

/-- A regular C¹ arc on a compact interval admits a globally smooth left
transverse field. Approximation of the continuous rotated velocity preserves
the positive signed determinant. -/
public theorem exists_smooth_positive_planar_edge_transverse {a b : ℝ} (hab : a ≤ b)
    {U : Set ℝ} (hU : IsOpen U) (hIU : Icc a b ⊆ U)
    {γ : ℝ → Plane} (hγ : ContDiffOn ℝ 1 γ U) (hVel : ∀ t ∈ Icc a b, deriv γ t ≠ 0) :
    ∃ N : ℝ → Plane, ContDiff ℝ ∞ N ∧ ∀ t ∈ Icc a b, 0 < planarEdgeCross (deriv γ t) (N t) := by
  let V (t : ℝ) := deriv γ ((projIcc a b hab t).val)
  let Q (t : ℝ) := planarEdgeLeftNormal (V t)
  have hVC : Continuous V :=
    ((hγ.continuousOn_deriv_of_isOpen hU le_rfl).mono hIU).domRestrict.comp continuous_projIcc
  have hQ : Continuous Q := hVC.snd.neg.prodMk hVC.fst
  have hV (t : ℝ) : V t ≠ 0 := hVel _ (projIcc a b hab t).property
  have hTol (t : ℝ) : 0 < ‖V t‖ / 4 := div_pos (norm_pos_iff.mpr (hV t)) (by norm_num)
  obtain ⟨N,hN,hNear,_⟩ :=
    hQ.exists_contDiff_approx ⊤ (hVC.norm.div_const 4) hTol
  refine ⟨N,hN,fun t ht ↦ ?_⟩
  have hEq : V t = deriv γ t := by simp [V, projIcc_of_mem hab ht]
  let v := deriv γ t
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr (hVel t ht)
  have hDist : ‖N t - planarEdgeLeftNormal v‖ < ‖v‖ / 4 := by
    simpa [Q, hEq, dist_eq_norm, v] using hNear t
  have hSmall : |planarEdgeCross v (N t - planarEdgeLeftNormal v)| < ‖v‖ ^ 2 := by
    calc
      _ ≤ 2 * ‖v‖ * ‖N t - planarEdgeLeftNormal v‖ := abs_planarEdgeCross_le _ _
      _ < 2 * ‖v‖ * (‖v‖ / 4) := mul_lt_mul_of_pos_left hDist (by positivity)
      _ < ‖v‖ ^ 2 := by nlinarith
  have hCross : planarEdgeCross v (N t) =
      planarEdgeCross v (planarEdgeLeftNormal v) + planarEdgeCross v (N t - planarEdgeLeftNormal v) := by
    simp only [planarEdgeCross, Prod.fst_sub, Prod.snd_sub]
    ring
  rw [hCross]
  have hbnd := (abs_lt.mp hSmall).1
  linarith [norm_sq_le_planarEdgeCross_leftNormal v]

/-- A regular embedded C¹ arc admits a smooth left transverse field
and a C¹ two-sided collar with that field as its offset direction. -/
public theorem exists_c1_planar_arc_collar {a b : ℝ} (hab : a ≤ b)
    {U : Set ℝ} (hU : IsOpen U) (hIU : Icc a b ⊆ U)
    {γ : ℝ → Plane} (hγ : ContDiffOn ℝ 1 γ U) (hInj : InjOn γ (Icc a b))
    (hVel : ∀ t ∈ Icc a b, deriv γ t ≠ 0)
    {W : Set Plane} (hW : IsOpen W) (hIW : Icc a b ×ˢ ({0} : Set ℝ) ⊆ W) :
    ∃ (N : ℝ → Plane) (J : Set ℝ) (ε : ℝ) (e : OpenPartialHomeomorph Plane Plane),
      ContDiff ℝ ∞ N ∧ (∀ t ∈ Icc a b, 0 < planarEdgeCross (deriv γ t) (N t)) ∧
      IsOpen J ∧ Icc a b ⊆ J ∧ 0 < ε ∧ J ×ˢ Icc (-ε) ε ⊆ W ∧
      e.source = J ×ˢ Ioo (-ε) ε ∧ (e : Plane → Plane) = planarEdgeOffset γ N ∧
      ContDiffOn ℝ 1 e e.source ∧ ContDiffOn ℝ 1 e.symm e.target ∧
      IsClosedEmbedding (fun p : Icc a b ×ˢ Icc (-ε) ε ↦ planarEdgeOffset γ N p.val) := by
  obtain ⟨N,hN,hTrans⟩ := exists_smooth_positive_planar_edge_transverse hab hU hIU hγ hVel
  obtain ⟨J,ε,e,h⟩ := exists_c1_planar_edge_transverse_collar isCompact_Icc hU hIU hγ
    ((hN.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffOn) hInj
    (fun t ht ↦ (hTrans t ht).ne') hW hIW
  exact ⟨N,J,ε,e,hN,hTrans,h⟩

end LeanGeometry.Ilmanen1995
