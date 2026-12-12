module

public import LeanGeometry.Ilmanen1995.CrossingVisitTrim
public import LeanGeometry.Ilmanen1995.EdgeNormalCollar
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import all LeanGeometry.Ilmanen1995.CrossingVisitTrim -- to expand the earlier trim endpoint
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Signed side corridors of regular material edges -/

namespace LeanGeometry.Ilmanen1995

open Set Filter Function Metric
open scoped ContDiff Topology

local notation "Plane" => ℝ × ℝ

/-- The physical sign of a material regular level. -/
@[expose] public def regularEdgePhysicalSide {X : Type*}
    (f : X → ℝ) (r : ℝ) (positive : Bool) : Set X :=
  {x | if positive then r < f x else f x < r}

/-- The open transverse coordinate range of a signed side of a strip. -/
@[expose] public def regularEdgeOffsetSide (ε : ℝ) (positive : Bool) : Set ℝ :=
  if positive then Ioo 0 ε else Ioo (-ε) 0

private theorem regularEdge_continuousOn {γ ν : ℝ → Plane} {J : Set ℝ}
    (hγ : ContinuousOn γ J) (hν : ContinuousOn ν J) :
    ContinuousOn (planarEdgeOffset γ ν) (J ×ˢ (univ : Set ℝ)) := by
  unfold planarEdgeOffset
  have hProj : MapsTo Prod.fst (J ×ˢ (univ : Set ℝ)) J := fun _ hz ↦ hz.1
  exact (hγ.comp continuous_fst.continuousOn hProj).add
    (continuous_snd.continuousOn.smul (hν.comp continuous_fst.continuousOn hProj))

private theorem rect_subset_of_tiny_thickening {a b ε : ℝ} (hε : 0 < ε) :
    Icc a b ×ˢ Icc (-(ε / 2)) (ε / 2) ⊆ thickening ε (Icc a b ×ˢ ({0} : Set ℝ)) := by
  rintro ⟨t,s⟩ ⟨ht,hs⟩
  refine mem_thickening_iff.mpr ⟨(t,0),⟨ht,rfl⟩,?_⟩
  rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, max_eq_right (abs_nonneg _)]
  exact (abs_le.mpr ⟨by linarith [hs.1],hs.2⟩).trans_lt (half_lt_self hε)

/-- On a uniform closed strip about a compact regular edge, the original
level is strictly increasing along every transverse segment. The whole
strip stays in the given open chart region and can be made arbitrarily
thin. -/
public theorem exists_signed_regularEdgeOffset_strip {a b r : ℝ} {U : Set Plane}
    (hU : IsOpen U) {Jparam : Set ℝ} (hJ : IsOpen Jparam) (hKJ : Icc a b ⊆ Jparam)
    (γ ν : ℝ → Plane) (hγ : ContinuousOn γ Jparam) (hν : ContinuousOn ν Jparam)
    (f : Plane → ℝ) (hf : ContDiffOn ℝ 1 f U)
    (hSrc : MapsTo γ (Icc a b) U)
    (hLevel : ∀ t ∈ Icc a b, f (γ t) = r)
    (hDir : ∀ t ∈ Icc a b, 0 < fderiv ℝ f (γ t) (ν t))
    {W : Set Plane} (hW : IsOpen W) (hKW : Icc a b ×ˢ ({0} : Set ℝ) ⊆ W) :
    ∃ ε : ℝ, 0 < ε ∧
      let R := Icc a b ×ˢ Icc (-ε) ε
      R ⊆ W ∧ MapsTo (planarEdgeOffset γ ν) R U ∧
      (∀ t ∈ Icc a b, StrictMonoOn (fun s ↦ f (planarEdgeOffset γ ν (t,s))) (Icc (-ε) ε)) ∧
      ∀ z ∈ R,
        (f (planarEdgeOffset γ ν z) < r ↔ z.2 < 0) ∧
        (f (planarEdgeOffset γ ν z) = r ↔ z.2 = 0) ∧
        (r < f (planarEdgeOffset γ ν z) ↔ 0 < z.2) := by
  let F := planarEdgeOffset γ ν
  let A := Jparam ×ˢ (univ : Set ℝ)
  have hAo : IsOpen A := hJ.prod isOpen_univ
  have hF : ContinuousOn F A := regularEdge_continuousOn hγ hν
  let B := A ∩ F ⁻¹' U
  have hBo : IsOpen B := hF.isOpen_inter_preimage hAo hU
  let g (z : Plane) := fderiv ℝ f (F z) (ν z.1)
  have hg : ContinuousOn g B :=
    ((hf.continuousOn_fderiv_of_isOpen hU (by simp)).comp
      (hF.mono inter_subset_left) (fun z hz ↦ hz.2)).clm_apply
      (hν.comp continuous_fst.continuousOn (fun z hz ↦ hz.1.1))
  let T := (B ∩ g ⁻¹' Ioi 0) ∩ W
  have hTo : IsOpen T := (hg.isOpen_inter_preimage hBo isOpen_Ioi).inter hW
  have hKT : Icc a b ×ˢ ({0} : Set ℝ) ⊆ T := by
    rintro ⟨t,s⟩ ⟨ht,hs⟩
    have hs0 : s = 0 := hs
    subst s
    refine ⟨⟨⟨⟨hKJ ht,mem_univ _⟩,?_⟩,?_⟩, hKW ⟨ht,rfl⟩⟩
    · change γ t + (0 : ℝ) • ν t ∈ U
      simpa only [zero_smul,add_zero] using hSrc ht
    · change 0 < fderiv ℝ f (γ t + (0 : ℝ) • ν t) (ν t)
      simpa only [zero_smul,add_zero] using hDir t ht
  obtain ⟨d,hd,hThick⟩ := (isCompact_Icc.prod isCompact_singleton).exists_thickening_subset_open hTo hKT
  let ε := d/2
  have hε : 0 < ε := half_pos hd
  let R := Icc a b ×ˢ Icc (-ε) ε
  have hRT : R ⊆ T := (rect_subset_of_tiny_thickening hd).trans hThick
  have hMap : MapsTo F R U := fun z hz ↦ (hRT hz).1.1.2
  have hM (t : ℝ) (ht : t ∈ Icc a b) :
      StrictMonoOn (fun s ↦ f (F (t,s))) (Icc (-ε) ε) := by
    have hSlice (s : ℝ) (hs : s ∈ Icc (-ε) ε) :
        HasDerivAt (fun s ↦ f (F (t,s))) (g (t,s)) s := by
      have hfu : F (t,s) ∈ U := hMap ⟨ht,hs⟩
      have hd := ((hf.contDiffAt (hU.mem_nhds hfu)).differentiableAt (by simp)).hasFDerivAt
      have hs' : HasDerivAt (fun s : ℝ ↦ γ t + s • ν t) (ν t) s := by
        simpa only [id_eq,one_smul] using ((hasDerivAt_id s).smul_const (ν t)).const_add (γ t)
      exact hd.comp_hasDerivAt s hs'
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun s ↦ g (t,s)) (convex_Icc _ _) (fun s hs ↦ (hSlice s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ ?_) ?_
    · exact (hSlice s (interior_subset hs)).hasDerivWithinAt
    · intro s hs
      exact (hRT ⟨ht, interior_subset hs⟩).1.2
  refine ⟨ε,hε,fun z hz ↦ (hRT hz).2,hMap,hM,?_⟩
  rintro ⟨t,s⟩ ⟨ht,hs⟩
  have h0 : (0 : ℝ) ∈ Icc (-ε) ε := ⟨(neg_nonpos.mpr hε.le),hε.le⟩
  have hZero : f (F (t,0)) = r := by
    change f (γ t + (0 : ℝ) • ν t) = r
    simpa only [zero_smul,add_zero] using hLevel t ht
  rw [← hZero]
  exact ⟨(hM t ht).lt_iff_lt hs h0, (hM t ht).eq_iff_eq hs h0,
    (hM t ht).lt_iff_lt h0 hs⟩

private noncomputable def scalarLevelNormal (f : Plane → ℝ) (γ : ℝ → Plane) (t : ℝ) : Plane :=
  (fderiv ℝ f (γ t) (1,0), fderiv ℝ f (γ t) (0,1))

private theorem linear_coordinate_eval (L : Plane →L[ℝ] ℝ) (x : Plane) :
    L x = x.1 * L (1,0) + x.2 * L (0,1) := by
  have hx : x = x.1 • ((1,0) : Plane) + x.2 • ((0,1) : Plane) := by
    apply Prod.ext <;> simp
  conv_lhs => rw [hx]
  rw [map_add, map_smul, map_smul]
  rfl

private theorem scalarLevelNormal_pos {f : Plane → ℝ} {γ : ℝ → Plane} {t : ℝ}
    (h : fderiv ℝ f (γ t) ≠ 0) :
    0 < fderiv ℝ f (γ t) (scalarLevelNormal f γ t) := by
  let L := fderiv ℝ f (γ t)
  have hPair : L (1,0) ≠ 0 ∨ L (0,1) ≠ 0 := by
    by_contra! hh
    apply h
    apply ContinuousLinearMap.ext
    intro x
    change L x = 0
    rw [linear_coordinate_eval,hh.1,hh.2]
    ring
  rw [linear_coordinate_eval]
  change 0 < L (1,0) * L (1,0) + L (0,1) * L (0,1)
  rcases hPair with h | h
  · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h) (mul_self_nonneg _)
  · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr h)

private theorem planarEdgeCross_ne_zero_of_covector
    (L : Plane →L[ℝ] ℝ) {v n : Plane} (hv : v ≠ 0) (hLv : L v = 0) (hLn : 0 < L n) :
    planarEdgeCross v n ≠ 0 := by
  intro hCross
  have h₁ : v.1 * L n = 0 := by
    rw [linear_coordinate_eval L v] at hLv
    rw [linear_coordinate_eval L n]
    unfold planarEdgeCross at hCross
    linear_combination n.1 * hLv + L (0,1) * hCross
  have h₂ : v.2 * L n = 0 := by
    rw [linear_coordinate_eval L v] at hLv
    rw [linear_coordinate_eval L n]
    unfold planarEdgeCross at hCross
    linear_combination n.2 * hLv - L (1,0) * hCross
  exact hv (Prod.ext ((mul_eq_zero.mp h₁).resolve_right hLn.ne')
    ((mul_eq_zero.mp h₂).resolve_right hLn.ne'))

/-- An isolated compact regular edge of an actual scalar level has a
genuine signed C¹ collar. The transverse vector uses the first derivatives
of the scalar, so the coordinate sign agrees with the original physical
side along the whole edge. -/
public theorem exists_c1_signed_planar_regularEdgeCorridor {a b r : ℝ}
    {U : Set Plane} (hU : IsOpen U) {J : Set ℝ} (hJ : IsOpen J)
    (hK : Icc a b ⊆ J) (f : Plane → ℝ) (hf : ContDiffOn ℝ 2 f U)
    (γ : ℝ → Plane) (hγ : ContDiffOn ℝ 1 γ J) (hγU : MapsTo γ J U)
    (hInj : InjOn γ (Icc a b))
    (hRegγ : ∀ t ∈ Icc a b, deriv γ t ≠ 0)
    (hLevel : ∀ t ∈ J, f (γ t) = r)
    (hReg : ∀ t ∈ Icc a b, fderiv ℝ f (γ t) ≠ 0) :
    ∃ (ε : ℝ) (d : OpenPartialHomeomorph Plane Plane), 0 < ε ∧
      let R := Icc a b ×ˢ Icc (-ε) ε
      R ⊆ d.source ∧ MapsTo d R U ∧
      ContDiffOn ℝ 1 d d.source ∧ ContDiffOn ℝ 1 d.symm d.target ∧
      (∀ t ∈ Icc a b, d (t,0) = γ t) ∧
      ∀ z ∈ R, (f (d z) < r ↔ z.2 < 0) ∧
        (f (d z) = r ↔ z.2 = 0) ∧ (r < f (d z) ↔ 0 < z.2) := by
  let ν := scalarLevelNormal f γ
  have hFd : ContDiffOn ℝ 1 (fun t ↦ fderiv ℝ f (γ t)) J :=
    (hf.fderiv_of_isOpen hU (by norm_num)).comp hγ hγU
  have hν : ContDiffOn ℝ 1 ν J :=
    (hFd.clm_apply contDiffOn_const).prodMk (hFd.clm_apply contDiffOn_const)
  have hDir (t : ℝ) (ht : t ∈ Icc a b) : 0 < fderiv ℝ f (γ t) (ν t) :=
    scalarLevelNormal_pos (hReg t ht)
  have hTrans (t : ℝ) (ht : t ∈ Icc a b) :
      planarEdgeCross (deriv γ t) (ν t) ≠ 0 := by
    apply planarEdgeCross_ne_zero_of_covector (fderiv ℝ f (γ t)) (hRegγ t ht) _ (hDir t ht)
    have htJ := hK ht
    have hEvent : ∀ᶠ s in 𝓝 t, s ∈ J := hJ.mem_nhds htJ
    have hNear : (f ∘ γ) =ᶠ[𝓝 t] fun _ ↦ r :=
      hEvent.mono (fun s hs ↦ hLevel s hs)
    have hF := ((hf.contDiffAt (hU.mem_nhds (hγU htJ))).differentiableAt (by norm_num)).hasFDerivAt
    have hG := ((hγ.contDiffAt (hJ.mem_nhds htJ)).differentiableAt (by norm_num)).hasDerivAt
    have hD := (hF.comp_hasDerivAt t hG).deriv
    change deriv (f ∘ γ) t = _ at hD
    rw [hNear.deriv_eq,deriv_const] at hD
    exact hD.symm
  obtain ⟨J',ε',d,hJo,hKJ,hε',_,hSource,hEq,hDiff,hInv,_⟩ :=
    exists_c1_planar_edge_transverse_collar isCompact_Icc hJ hK hγ hν hInj hTrans
      (W := univ) isOpen_univ (subset_univ _)
  have hCore : Icc a b ×ˢ ({0} : Set ℝ) ⊆ d.source := by
    rintro ⟨t,s⟩ ⟨ht,hs⟩
    have hs0 : s = 0 := hs
    subst s
    rw [hSource]
    exact ⟨hKJ ht,neg_lt_zero.mpr hε',hε'⟩
  obtain ⟨ε,hε,hSrc,hMap,_,hSign⟩ := exists_signed_regularEdgeOffset_strip hU hJ hK γ ν
    hγ.continuousOn hν.continuousOn f (hf.of_le (by norm_num))
    (fun t ht ↦ hγU (hK ht)) (fun t ht ↦ hLevel t (hK ht)) hDir d.open_source hCore
  refine ⟨ε,d,hε,hSrc,?_,hDiff,hInv,?_,?_⟩
  · rwa [hEq]
  · intro t _
    rw [hEq,planarEdgeOffset]
    simp
  · intro z hz
    rw [hEq]
    exact hSign z hz

private theorem offsetSide_subset {ε : ℝ} (hε : 0 < ε) (side : Bool) :
    regularEdgeOffsetSide ε side ⊆ Ioo (-ε) ε := by
  intro x hx
  cases side
  · exact ⟨hx.1,hx.2.trans hε⟩
  · exact ⟨(neg_lt_zero.mpr hε).trans hx.1,hx.2⟩

private theorem isPreconnected_offsetSide {ε : ℝ} (hε : 0 < ε) (side : Bool) :
    IsPreconnected (regularEdgeOffsetSide ε side) := by
  cases side
  · exact (isConnected_Ioo (neg_lt_zero.mpr hε)).isPreconnected
  · exact (isConnected_Ioo hε).isPreconnected

private theorem convex_offsetSide (ε : ℝ) (side : Bool) :
    Convex ℝ (regularEdgeOffsetSide ε side) := by
  cases side <;> exact convex_Ioo _ _

/-- The full signed rectangular collar lies in the face incident on its
physical side, once an interior point of the core belongs to the closure
of that face on the side. The chart identifies the actual level and the
actual graph complement in the strip. -/
public theorem signed_regularEdgeCorridor_subset_incident_face {M : Type*} [TopologicalSpace M]
    (d : OpenPartialHomeomorph Plane M) (f : M → ℝ) (r : ℝ)
    {a b ε : ℝ} (hab : a ≤ b) (hε : 0 < ε)
    (hSrc : Icc a b ×ˢ Icc (-ε) ε ⊆ d.source)
    (S : Set M)
    (hGraph : ∀ z ∈ Icc a b ×ˢ Icc (-ε) ε, d z ∈ S ↔ f (d z) ≠ r)
    (hSign : ∀ z ∈ Icc a b ×ˢ Icc (-ε) ε,
      (f (d z) < r ↔ z.2 < 0) ∧ (r < f (d z) ↔ 0 < z.2))
    (side : Bool) (seed : M) {t : ℝ} (ht : t ∈ Ioo a b)
    (hInc : d (t,0) ∈ closure (connectedComponentIn S seed ∩ regularEdgePhysicalSide f r side)) :
    d '' (Icc a b ×ˢ regularEdgeOffsetSide ε side) ⊆ connectedComponentIn S seed := by
  let Q := Icc a b ×ˢ regularEdgeOffsetSide ε side
  let B := Ioo a b ×ˢ Ioo (-ε) ε
  have hSubB : B ⊆ Icc a b ×ˢ Icc (-ε) ε :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hSubQ : Q ⊆ Icc a b ×ˢ Icc (-ε) ε :=
    prod_mono_right ((offsetSide_subset hε side).trans Ioo_subset_Icc_self)
  have hQS : d '' Q ⊆ S := by
    rintro _ ⟨z,hz,rfl⟩
    apply (hGraph z (hSubQ hz)).mpr
    cases side
    · exact ((hSign z (hSubQ hz)).1.mpr hz.2.2).ne
    · exact ((hSign z (hSubQ hz)).2.mpr hz.2.1).ne'
  have hC : IsPreconnected (d '' Q) :=
    (((isConnected_Icc hab).isPreconnected).prod (isPreconnected_offsetSide hε side)).image _
      (d.continuousOn.mono (hSubQ.trans hSrc))
  have hBo : IsOpen (d '' B) :=
    d.isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_Ioo) (hSubB.trans hSrc)
  have hB : d (t,0) ∈ d '' B :=
    ⟨(t,0),⟨ht,neg_lt_zero.mpr hε,hε⟩,rfl⟩
  obtain ⟨y,⟨z,hz,rfl⟩,hyC,hySide⟩ := mem_closure_iff.mp hInc _ hBo hB
  have hzQ : z ∈ Q := by
    refine ⟨Ioo_subset_Icc_self hz.1,?_⟩
    cases side
    · exact ⟨hz.2.1,(hSign z (hSubB hz)).1.mp hySide⟩
    · exact ⟨(hSign z (hSubB hz)).2.mp hySide,hz.2.2⟩
  rw [connectedComponentIn_eq hyC]
  exact hC.subset_connectedComponentIn (mem_image_of_mem _ hzQ) hQS

/-- The chart image of the affine parameter segment joins two exact
points on a signed side. The segment stays on that side and its
parametrization is a proper embedding of the compact interval. -/
public theorem exists_signed_regularEdgeCorridor_connector {M : Type*}
    [TopologicalSpace M] [T2Space M] (d : OpenPartialHomeomorph Plane M)
    {a b ε : ℝ} (side : Bool)
    (hSrc : Icc a b ×ˢ regularEdgeOffsetSide ε side ⊆ d.source)
    {z w : Plane} (hz : z ∈ Icc a b ×ˢ regularEdgeOffsetSide ε side)
    (hw : w ∈ Icc a b ×ˢ regularEdgeOffsetSide ε side) (hLt : z.1 < w.1) :
    ∃ A : Icc (0 : ℝ) 1 → M,
      A ⟨0,by simp⟩ = d z ∧ A ⟨1,by simp⟩ = d w ∧
      range A ⊆ d '' (Icc a b ×ˢ regularEdgeOffsetSide ε side) ∧
      Topology.IsClosedEmbedding A ∧ IsProperMap A := by
  let H := Icc a b ×ˢ regularEdgeOffsetSide ε side
  let A (t : Icc (0 : ℝ) 1) := d (AffineMap.lineMap z w t.val)
  have hMem (t : Icc (0 : ℝ) 1) : AffineMap.lineMap z w t.val ∈ H :=
    ((convex_Icc a b).prod (convex_offsetSide ε side)).lineMap_mem hz hw t.property
  let : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hCont : Continuous A :=
    d.continuousOn.comp_continuous (AffineMap.lineMap_continuous.comp continuous_subtype_val)
      (fun t ↦ hSrc (hMem t))
  have hEmb : Topology.IsClosedEmbedding A := hCont.isClosedEmbedding (fun s t hh ↦
    Subtype.ext ((AffineMap.lineMap_injective ℝ (ne_of_apply_ne Prod.fst hLt.ne))
      (d.injOn (hSrc (hMem s)) (hSrc (hMem t)) hh)))
  refine ⟨A,?_,?_,?_,hEmb,hEmb.isProperMap⟩
  · exact congrArg d (AffineMap.lineMap_apply_zero z w)
  · exact congrArg d (AffineMap.lineMap_apply_one z w)
  · rintro _ ⟨t,rfl⟩
    exact mem_image_of_mem _ (hMem t)

/-- Endpoint germs on the same physical side of a signed collar can be
joined for every sufficiently small positive offset. The finite connector
uses the actual endpoint values, rather than independent replacements. -/
public theorem eventually_signed_regularEdgeCorridor_connector_germs {M : Type*}
    [TopologicalSpace M] [T2Space M] (d : OpenPartialHomeomorph Plane M)
    {l a b u ε : ℝ} (hla : l < a) (hab : a < b) (hbu : b < u) (hε : 0 < ε)
    (side : Bool) (hSrc : Icc l u ×ˢ Icc (-ε) ε ⊆ d.source)
    (Q : Set M) (hSign : ∀ z ∈ Icc l u ×ˢ Icc (-ε) ε,
      d z ∈ Q ↔ if side then 0 < z.2 else z.2 < 0)
    (p q : ℝ → M) (hp : ContinuousAt p 0) (hq : ContinuousAt q 0)
    (hp0 : p 0 = d (a,0)) (hq0 : q 0 = d (b,0))
    (hpQ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), p δ ∈ Q)
    (hqQ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), q δ ∈ Q) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ A : Icc (0 : ℝ) 1 → M,
      A ⟨0,by simp⟩ = p δ ∧ A ⟨1,by simp⟩ = q δ ∧
      range A ⊆ d '' (Icc l u ×ˢ regularEdgeOffsetSide ε side) ∧
      Topology.IsClosedEmbedding A ∧ IsProperMap A := by
  let m := (a+b)/2
  have ham : a < m := by dsimp [m]; linarith
  have hmb : m < b := by dsimp [m]; linarith
  let L := Ioo l m ×ˢ Ioo (-ε) ε
  let R := Ioo m u ×ˢ Ioo (-ε) ε
  let B := Icc l u ×ˢ Icc (-ε) ε
  have hLB : L ⊆ B :=
    prod_mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (hmb.trans hbu).le)) Ioo_subset_Icc_self
  have hRB : R ⊆ B :=
    prod_mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left (hla.trans ham).le)) Ioo_subset_Icc_self
  have hLo : IsOpen (d '' L) :=
    d.isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_Ioo) (hLB.trans hSrc)
  have hRo : IsOpen (d '' R) :=
    d.isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_Ioo) (hRB.trans hSrc)
  have hpL : p 0 ∈ d '' L := hp0.symm ▸ mem_image_of_mem d ⟨⟨hla,ham⟩,neg_lt_zero.mpr hε,hε⟩
  have hqR : q 0 ∈ d '' R := hq0.symm ▸ mem_image_of_mem d ⟨⟨hmb,hbu⟩,neg_lt_zero.mpr hε,hε⟩
  have hpA : ∀ᶠ δ in 𝓝 (0 : ℝ), p δ ∈ d '' L := hp (hLo.mem_nhds hpL)
  have hpN : ∀ᶠ δ in 𝓝[>] (0 : ℝ), p δ ∈ d '' L := hpA.filter_mono nhdsWithin_le_nhds
  have hqA : ∀ᶠ δ in 𝓝 (0 : ℝ), q δ ∈ d '' R := hq (hRo.mem_nhds hqR)
  have hqN : ∀ᶠ δ in 𝓝[>] (0 : ℝ), q δ ∈ d '' R := hqA.filter_mono nhdsWithin_le_nhds
  filter_upwards [hpN,hqN,hpQ,hqQ] with δ hLeft hRight hPQ hQQ
  obtain ⟨z,hz,hpd⟩ := hLeft
  obtain ⟨w,hw,hqd⟩ := hRight
  have hSide' (x : Plane) (hx : x ∈ B) (hxI : x.2 ∈ Ioo (-ε) ε) (hxQ : d x ∈ Q) :
      x ∈ Icc l u ×ˢ regularEdgeOffsetSide ε side := by
    refine ⟨hx.1,?_⟩
    have h := (hSign x hx).mp hxQ
    cases side
    · exact ⟨hxI.1,h⟩
    · exact ⟨h,hxI.2⟩
  obtain ⟨A,hA₀,hA₁,hRange,hEmb,hProp⟩ :=
    exists_signed_regularEdgeCorridor_connector d side
      ((prod_mono_right ((offsetSide_subset hε side).trans Ioo_subset_Icc_self)).trans hSrc)
      (hSide' z (hLB hz) hz.2 (hpd.symm ▸ hPQ)) (hSide' w (hRB hw) hw.2 (hqd.symm ▸ hQQ))
      (hz.1.2.trans hw.1.1)
  exact ⟨A,hA₀.trans hpd,hA₁.trans hqd,hRange,hEmb,hProp⟩

/-- The longitudinal coordinate of the actual crossing offset stays fixed,
and its transverse coordinate is the prescribed signed offset. -/
public theorem crossingOffsetRayPoint_eq_coordinates (r δ : ℝ) (ray : Bool × Bool) (side : Bool) :
    let longitudinal := if ray.2 then r else -r
    let transverse := if side then δ else -δ
    crossingOffsetRayPoint r δ ray side =
      (if ray.1 then (transverse,longitudinal) else (longitudinal,transverse)) := by
  rcases ray with ⟨axis,positive⟩
  cases axis <;> cases positive <;> cases side <;>
    unfold crossingOffsetRayPoint crossingChartAxisPoint <;> simp [signedCoordinate]

/-- Actual inset endpoints from the crossing chart are continuous germs
in the offset width. They enter the physical side selected by the
corner at every sufficiently small positive width. -/
public theorem crossingOffsetRayPoint_materialSide_germ
    {ι M : Type*} [TopologicalSpace M] {B : ι → Set M} {S : Set M} {Q : ι → Bool → Set M}
    {v : M} {owner : Bool → ι} (chart : MaterialGraphCrossingChart B S Q v owner)
    {r : ℝ} (hr : 0 < r) (hrR : r < chart.radius) (ray : Bool × Bool) (side : Bool) :
    let p (δ : ℝ) := chart.chart.symm (crossingOffsetRayPoint r δ ray side)
    ContinuousAt p 0 ∧ (∀ᶠ δ in 𝓝[>] (0 : ℝ), p δ ∈ Q (owner ray.1) side) := by
  intro p
  have hCoordinate (s : Bool) {t : ℝ} (ht : 0 ≤ t) (hR : t < chart.radius) :
      (if s then t else -t) ∈ Ioo (-chart.radius) chart.radius := by
    cases s
    · exact ⟨neg_lt_neg hR, (neg_nonpos.mpr ht).trans_lt chart.radius_pos⟩
    · exact ⟨(neg_lt_zero.mpr chart.radius_pos).trans_le ht,hR⟩
  have hBox (δ : ℝ) (hδ : 0 ≤ δ) (hδR : δ < chart.radius) :
      crossingOffsetRayPoint r δ ray side ∈ Ioo (-chart.radius) chart.radius ×ˢ Ioo (-chart.radius) chart.radius := by
    rw [crossingOffsetRayPoint_eq_coordinates]
    have hLong := hCoordinate ray.2 hr.le hrR
    have hTrans := hCoordinate side hδ hδR
    cases ray.1
    · exact ⟨hLong,hTrans⟩
    · exact ⟨hTrans,hLong⟩
  have hCont : Continuous (fun δ : ℝ ↦ crossingOffsetRayPoint r δ ray side) := by
    simp_rw [crossingOffsetRayPoint_eq_coordinates]
    cases ray.1 <;> cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  have hTarget (δ : ℝ) (hδ : 0 ≤ δ) (hδR : δ < chart.radius) :
      crossingOffsetRayPoint r δ ray side ∈ chart.chart.target :=
    chart.target_eq.symm ▸ hBox δ hδ hδR
  have hInner : ContinuousAt (fun δ : ℝ ↦ crossingOffsetRayPoint r δ ray side) 0 :=
    hCont.continuousAt
  have hOuter : ContinuousAt (fun y : Plane ↦ chart.chart.symm y)
      (crossingOffsetRayPoint r 0 ray side) :=
    chart.chart.continuousOn_symm.continuousAt
      (chart.chart.open_target.mem_nhds (hTarget 0 le_rfl chart.radius_pos))
  refine ⟨ContinuousAt.comp (f := fun δ : ℝ ↦ crossingOffsetRayPoint r δ ray side)
    (x := 0) hOuter hInner,?_⟩
  filter_upwards [Ioo_mem_nhdsGT chart.radius_pos] with δ hδ
  apply (chart.side ray.1 side _ (hBox δ hδ.1.le hδ.2)).mpr
  rw [crossingOffsetRayPoint_eq_coordinates]
  cases ray.1 <;> cases side
  · exact ⟨neg_lt_neg hδ.2, neg_lt_zero.mpr hδ.1⟩
  · exact hδ
  · exact ⟨neg_lt_neg hδ.2, neg_lt_zero.mpr hδ.1⟩
  · exact hδ

/-- Two actual crossing trims on the same physical side of a regular
edge can be joined within its signed collar. The original ray points
at radius `r₀` and `r₁` are the two core anchors. For every sufficiently
small common positive width, the proper connector meets exactly the
two prescribed offset endpoint values. -/
public theorem eventually_regularEdgeCorridor_connector_crossingOffsets
    {ι M : Type*} [TopologicalSpace M] [T2Space M]
    {B : ι → Set M} {S : Set M} {Q : ι → Bool → Set M} {v₀ v₁ : M} {owner₀ owner₁ : Bool → ι}
    (left : MaterialGraphCrossingChart B S Q v₀ owner₀)
    (right : MaterialGraphCrossingChart B S Q v₁ owner₁)
    (ray₀ ray₁ : Bool × Bool) (side : Bool) (hOwner : owner₀ ray₀.1 = owner₁ ray₁.1)
    {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hr₀R : r₀ < left.radius) (hr₁R : r₁ < right.radius)
    (d : OpenPartialHomeomorph Plane M)
    {l a b u ε : ℝ} (hla : l < a) (hab : a < b) (hbu : b < u) (hε : 0 < ε)
    (hSrc : Icc l u ×ˢ Icc (-ε) ε ⊆ d.source)
    (hSign : ∀ z ∈ Icc l u ×ˢ Icc (-ε) ε,
      d z ∈ Q (owner₀ ray₀.1) side ↔ if side then 0 < z.2 else z.2 < 0)
    (hLeft : left.chart.symm (crossingOffsetRayPoint r₀ 0 ray₀ side) = d (a,0))
    (hRight : right.chart.symm (crossingOffsetRayPoint r₁ 0 ray₁ side) = d (b,0)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ A : Icc (0 : ℝ) 1 → M,
      A ⟨0,by simp⟩ = left.chart.symm (crossingOffsetRayPoint r₀ δ ray₀ side) ∧
      A ⟨1,by simp⟩ = right.chart.symm (crossingOffsetRayPoint r₁ δ ray₁ side) ∧
      range A ⊆ d '' (Icc l u ×ˢ regularEdgeOffsetSide ε side) ∧
      Topology.IsClosedEmbedding A ∧ IsProperMap A := by
  let p (δ : ℝ) := left.chart.symm (crossingOffsetRayPoint r₀ δ ray₀ side)
  let q (δ : ℝ) := right.chart.symm (crossingOffsetRayPoint r₁ δ ray₁ side)
  obtain ⟨hp,hpQ⟩ := crossingOffsetRayPoint_materialSide_germ left hr₀ hr₀R ray₀ side
  obtain ⟨hq,hqQ⟩ := crossingOffsetRayPoint_materialSide_germ right hr₁ hr₁R ray₁ side
  exact eventually_signed_regularEdgeCorridor_connector_germs d hla hab hbu hε side hSrc
    (Q (owner₀ ray₀.1) side) hSign p q hp hq hLeft hRight hpQ (hOwner.symm ▸ hqQ)

/-- Transport the signed regular collar into the material chart. An open
neighborhood of the compact edge disjoint from the remaining closed graph
suffices to put the entire selected side in the actual complementary face. -/
public theorem exists_signed_material_regularEdgeCorridor {M : Type*} [TopologicalSpace M]
    (e : OpenPartialHomeomorph M Plane) {a b r : ℝ} (hab : a ≤ b)
    {U H : Set M} (hU : IsOpen U) (hH : IsClosed H) (f : M → ℝ)
    (hf : ContDiffOn ℝ 2 (f ∘ e.symm) e.target)
    {J : Set ℝ} (hJ : IsOpen J) (hK : Icc a b ⊆ J)
    (γ : ℝ → Plane) (hγ : ContDiffOn ℝ 1 γ J)
    (hγU : MapsTo γ J (e.target ∩ e.symm ⁻¹' (U \ H)))
    (hInj : InjOn γ (Icc a b)) (hRegγ : ∀ t ∈ Icc a b, deriv γ t ≠ 0)
    (hLevel : ∀ t ∈ J, f (e.symm (γ t)) = r)
    (hReg : ∀ t ∈ Icc a b, fderiv ℝ (f ∘ e.symm) (γ t) ≠ 0) :
    ∃ (ε : ℝ) (d : OpenPartialHomeomorph Plane M), 0 < ε ∧
      let R := Icc a b ×ˢ Icc (-ε) ε
      let S := U \ ({x | f x = r} ∪ H)
      R ⊆ d.source ∧ MapsTo d R (U \ H) ∧
      (∀ t ∈ Icc a b, d (t,0) = e.symm (γ t)) ∧
      (∀ z ∈ R, (f (d z) < r ↔ z.2 < 0) ∧
        (f (d z) = r ↔ z.2 = 0) ∧ (r < f (d z) ↔ 0 < z.2)) ∧
      ∀ (side : Bool) (seed : M) (t : ℝ), t ∈ Ioo a b →
        d (t,0) ∈ closure (connectedComponentIn S seed ∩ regularEdgePhysicalSide f r side) →
        d '' (Icc a b ×ˢ regularEdgeOffsetSide ε side) ⊆ connectedComponentIn S seed := by
  have hV := e.isOpen_inter_preimage_symm (hU.sdiff hH)
  obtain ⟨ε,E,hε,hSource,hMap,_,_,hAnchor,hSign⟩ :=
    exists_c1_signed_planar_regularEdgeCorridor hV hJ hK (f ∘ e.symm)
      (hf.mono inter_subset_left) γ hγ hγU hInj hRegγ hLevel hReg
  let d := E.trans e.symm
  have hSrc : Icc a b ×ˢ Icc (-ε) ε ⊆ d.source :=
    fun z hz ↦ ⟨hSource hz,(hMap hz).1⟩
  refine ⟨ε,d,hε,hSrc,fun z hz ↦ (hMap hz).2,fun t ht ↦ congrArg e.symm (hAnchor t ht),
    hSign,?_⟩
  intro side seed t ht hInc
  apply signed_regularEdgeCorridor_subset_incident_face d f r hab hε hSrc _ _ _ side seed ht hInc
  · intro z hz
    have hh : d z ∈ U \ H := (hMap hz).2
    simp [hh.1,hh.2]
  · intro z hz
    exact ⟨(hSign z hz).1,(hSign z hz).2.2⟩

end LeanGeometry.Ilmanen1995
