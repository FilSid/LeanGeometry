module

public import LeanGeometry.Ilmanen1995.ActualPolygonChordTracks
import LeanGeometry.Ilmanen1995.RegularForwardTrackChart
import Mathlib.Topology.MetricSpace.Thickening

/-! # Injectivity of the physical forward chart up to the original shore -/

namespace LeanGeometry.Ilmanen1995

open Function Metric Set Topology Schoenflies
open scoped ContDiff

local notation "Plane" => ℝ × ℝ
local notation "S¹" => AddCircle (1 : ℝ)
local notation "Q" => Schoenflies.Plane
local notation "J" => Icc (0 : ℝ) 1

private theorem exists_uniform_zeroTrack_short_injOn
    {W : Set Plane} (hW : IsOpen W) (P : Plane → ℂ)
    (hCore : J ×ˢ ({0} : Set ℝ) ⊆ W)
    (hP : ContDiffOn ℝ 2 P W) (hReg : ∀ z ∈ W, Bijective (fderiv ℝ P z)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ J, ∀ y ∈ J, dist x y < ε →
      P (x,0) = P (y,0) → x = y := by
  let g (t : ℝ) := P (t,0)
  let BadFree : Set Plane :=
    ⋃ U : {U : Set ℝ // IsOpen U ∧ InjOn g U}, U.val ×ˢ U.val
  have hOpen : IsOpen BadFree := isOpen_iUnion fun U ↦ U.property.1.prod U.property.1
  let K : Set Plane := (fun x : ℝ ↦ (x,x)) '' J
  have hK : IsCompact K := isCompact_Icc.image (continuous_id.prodMk continuous_id)
  have hKW : K ⊆ BadFree := by
    rintro _ ⟨t,ht,rfl⟩
    have hSingleton : ({t} : Set ℝ) ×ˢ ({0} : Set ℝ) ⊆ W :=
      (prod_mono_left (singleton_subset_iff.mpr ht)).trans hCore
    obtain ⟨e,U,d,hU,htU,hd,hTarget,_,hRead,_,_⟩ :=
      exists_smooth_chart_of_regular_forward_track isCompact_singleton hW hSingleton hP hReg
        (injOn_singleton _ _)
    have hI : InjOn g U := by
      intro x hx y hy hEq
      have hxT : (x,(0 : ℝ)) ∈ e.target := by
        rw [hTarget]
        exact ⟨hx,neg_lt_zero.mpr hd,hd⟩
      have hyT : (y,(0 : ℝ)) ∈ e.target := by
        rw [hTarget]
        exact ⟨hy,neg_lt_zero.mpr hd,hd⟩
      have hg : e.symm (x,0) = e.symm (y,0) := by
        rw [hRead]
        exact hEq
      exact congrArg Prod.fst (e.symm.injOn hxT hyT hg)
    exact mem_iUnion.mpr ⟨⟨U,hU,hI⟩,htU rfl,htU rfl⟩
  obtain ⟨ε,hε,hNear⟩ := hK.exists_cthickening_subset_open hOpen hKW
  refine ⟨ε,hε,fun x hx y _ hxy he ↦ ?_⟩
  have hDist : dist (x,y) (x,x) ≤ ε := by
    rw [Prod.dist_eq,dist_self,dist_comm y x]
    exact max_le hε.le hxy.le
  have hNear' : (x,y) ∈ cthickening ε K :=
    mem_cthickening_of_dist_le _ _ _ _ ⟨x,hx,rfl⟩ hDist
  obtain ⟨U,hxU,hyU⟩ := mem_iUnion.mp (hNear hNear')
  exact U.property.2 hxU hyU he

private theorem injOn_materialVisitPhase_of_short {n : ℕ} (i : Fin n) {l r : ℝ}
    (hShort : r-l < 1) : InjOn (materialVisitPhase i) (Icc l r) := by
  let a := ((i.val : ℝ)+l)/(n : ℝ)
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hOne : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt))
  have hLoc {x : ℝ} (hx : x ∈ Icc l r) : ((i.val : ℝ)+x)/(n : ℝ) ∈ Ico a (a+1) := by
    refine ⟨div_le_div_of_nonneg_right (by linarith [hx.1]) hn.le,?_⟩
    apply (div_lt_iff₀ hn).mpr
    have ha : a*(n : ℝ) = (i.val : ℝ)+l := by
      dsimp [a]
      rw [div_mul_cancel₀ _ hn.ne']
    rw [add_mul,ha,one_mul]
    linarith [hx.2]
  intro x hx y hy he
  have h := (AddCircle.coe_eq_coe_iff_of_mem_Ico (hLoc hx) (hLoc hy)).mp he
  have hh := (div_left_inj' hn.ne').mp h
  linarith

private theorem injOn_forwardPanelStrip_of_material_readout
    {n : ℕ} (i : Fin n) {l r a η : ℝ} (bound : ℝ → ℝ)
    (hlr : Icc l r ⊆ J) (hShort : r-l < 1)
    (hη : 0 < η) (hd : ∀ t ∈ Icc l r, bound t < η)
    (e : OpenPartialHomeomorph Q (S¹ × ℝ))
    (hTarget : e.target = (univ : Set S¹) ×ˢ Ioo (a-1) a)
    (P : Plane → ℂ) (Z : Set Q)
    (hPos : ∀ t ∈ Icc l r, ∀ s ∈ Ioc 0 (bound t),
      e.symm (materialVisitPhase i t,a-s/η) ∈ Z)
    (hZero : ∀ t ∈ J, complexToSchoenfliesPlane (P (t,0)) ∉ Z)
    (hRead : ∀ (t s : ℝ), t ∈ J → (materialVisitPhase i t,a-s/η) ∈ e.target →
      complexToSchoenfliesPlane (P (t,s)) = e.symm (materialVisitPhase i t,a-s/η))
    (hZeroInj : InjOn (fun t : ℝ ↦ P (t,0)) (Icc l r)) :
    InjOn P {z | z.1 ∈ Icc l r ∧ z.2 ∈ Icc 0 (bound z.1)} := by
  have hTargetPos {t s : ℝ} (ht : t ∈ Icc l r) (hs : s ∈ Icc 0 (bound t)) (hS : s ≠ 0) :
      (materialVisitPhase i t,a-s/η) ∈ e.target := by
    rw [hTarget]
    have hS0 : 0 < s := lt_of_le_of_ne hs.1 hS.symm
    exact ⟨mem_univ _,by linarith [(div_lt_one hη).mpr (hs.2.trans_lt (hd t ht))],
      by linarith [div_pos hS0 hη]⟩
  rintro ⟨x,s⟩ ⟨hx,hs⟩ ⟨y,t⟩ ⟨hy,ht⟩ he
  by_cases hs0 : s = 0
  · subst s
    by_cases ht0 : t = 0
    · subst t
      exact Prod.ext (hZeroInj hx hy he) rfl
    · have hPosT := hTargetPos hy ht ht0
      have hEq := (congrArg complexToSchoenfliesPlane he).trans (hRead y t (hlr hy) hPosT)
      exact (hZero x (hlr hx) (hEq.symm ▸ hPos y hy t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0),ht.2⟩)).elim
  · by_cases ht0 : t = 0
    · subst t
      have hPosS := hTargetPos hx hs hs0
      have hEq := (congrArg complexToSchoenfliesPlane he).symm.trans (hRead x s (hlr hx) hPosS)
      exact (hZero y (hlr hy) (hEq.symm ▸ hPos x hx s ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0),hs.2⟩)).elim
    · have hPosS := hTargetPos hx hs hs0
      have hPosT := hTargetPos hy ht ht0
      have hEq := e.symm.injOn hPosS hPosT ((hRead x s (hlr hx) hPosS).symm.trans
        ((congrArg complexToSchoenfliesPlane he).trans (hRead y t (hlr hy) hPosT)))
      have hX := injOn_materialVisitPhase_of_short i hShort hx hy (congrArg Prod.fst hEq)
      have hSTr : a-s/η = a-t/η := congrArg Prod.snd hEq
      have hDiv : s/η = t/η := by linarith
      have hST : s = t := (div_left_inj' hη.ne').mp hDiv
      exact Prod.ext hX hST

namespace RegularBallCoordinateArrangement

variable {M : Type*} [TopologicalSpace M] {U : Set M}
  (F : MaterialFaceSlitFamily U) (f : ConnectedComponents ↥U)

/-- All sufficiently short physical panels are injective on the closed
parameter box, including the genuine original boundary edge. The one
common cutoff works simultaneously on the finite stored edges and
all positive depths below the physical collar scale. -/
public theorem exists_uniform_injOn_native_forwardPanel_boxes
    (hA : IsOpen (F.finalFace f))
    (phase : S¹ ≃ₜ ↥(MaterialCutOpen.boundary (F.finalFace f)))
    {n : ℕ} {a η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (e : OpenPartialHomeomorph Q (S¹ × ℝ))
    (hTarget : e.target = (univ : Set S¹) ×ˢ Ioo (a-1) a)
    (P : Fin n → Plane → ℂ)
    (hP : ∀ i, let W := Ioo (-δ) (1+δ) ×ˢ Ioo (-δ) δ
      ContDiffOn ℝ 2 (P i) W ∧ ∀ z ∈ W, Bijective (fderiv ℝ (P i) z))
    (hZero : ∀ i (t : ℝ), t ∈ J → P i (t,0) =
      F.chart f (phase (materialVisitPhase i t)).val.project.val)
    (hRead : ∀ i (t s : ℝ), t ∈ J → (materialVisitPhase i t,a-s/η) ∈ e.target →
      complexToSchoenfliesPlane (P i (t,s)) = e.symm (materialVisitPhase i t,a-s/η))
    (hPositive : ∀ z ∈ e.target, e.symm z ∈
      (fun x : MaterialCutOpen (F.finalFace f) ↦ complexToSchoenfliesPlane (F.chart f x.project.val)) ''
        {x | x.project.val ∈ F.finalFace f}) :
    ∃ cutoff : ℕ, ∀ k ≥ cutoff, ∀ (i : Fin n) (j : Fin k) {d : ℝ}, d < η →
      InjOn (P i) (Icc ((j.val : ℝ)/(k : ℝ)) (((j.val : ℝ)+1)/(k : ℝ)) ×ˢ Icc 0 d) := by
  classical
  let W := Ioo (-δ) (1+δ) ×ˢ Ioo (-δ) δ
  have hW : IsOpen W := isOpen_Ioo.prod isOpen_Ioo
  have hCore : J ×ˢ ({0} : Set ℝ) ⊆ W := by
    rintro ⟨t,s⟩ ⟨ht,hs⟩
    obtain rfl : s = 0 := hs
    exact ⟨⟨(neg_lt_zero.mpr hδ).trans_le ht.1,by linarith [ht.2]⟩,neg_lt_zero.mpr hδ,hδ⟩
  choose ε hε hShort using fun i ↦
    exists_uniform_zeroTrack_short_injOn hW (P i) hCore (hP i).1 (hP i).2
  choose k₀ hk₀ using fun i ↦ exists_nat_one_div_lt (hε i)
  let Z := (fun x : MaterialCutOpen (F.finalFace f) ↦ complexToSchoenfliesPlane (F.chart f x.project.val)) ''
    {x | x.project.val ∈ F.finalFace f}
  have hSource : closure (F.finalFace f) ⊆ (F.chart f).source :=
    (closure_mono (sdiff_subset : F.finalFace f ⊆ connectedComponentIn U (F.representative f).val)).trans
      (F.closure_source f)
  have hOutside (i : Fin n) (t : ℝ) (ht : t ∈ J) :
      complexToSchoenfliesPlane (P i (t,0)) ∉ Z := by
    rw [hZero i t ht]
    let z := phase (materialVisitPhase i t)
    rintro ⟨x,hx,he⟩
    have hz : z.val.project.val ∈ frontier (F.finalFace f) := z.property
    have hEq := (F.chart f).injOn (hSource x.project.property) (hSource z.val.project.property)
      (complexToSchoenfliesPlane.injective he)
    exact ((hA.frontier_eq ▸ hz).2) (hEq ▸ hx)
  let cutoff := max 2 (Finset.univ.sup k₀ + 1)
  refine ⟨cutoff,fun k hk i j d hd ↦ ?_⟩
  let l := (j.val : ℝ)/(k : ℝ)
  let r := ((j.val : ℝ)+1)/(k : ℝ)
  have hk₂ : 2 ≤ k := (le_max_left _ _).trans hk
  have hkPos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hj : (j.val : ℝ)+1 ≤ (k : ℝ) := by exact_mod_cast j.isLt
  have hl : l ∈ J :=
    ⟨div_nonneg (Nat.cast_nonneg _) hkPos.le,(div_le_one hkPos).mpr (by linarith)⟩
  have hr : r ∈ J := ⟨by dsimp [r]; positivity,(div_le_one hkPos).mpr hj⟩
  have hWidth : r-l = 1/(k : ℝ) := by dsimp [r,l]; rw [← sub_div]; ring
  have hShort₁ : r-l < 1 := by
    rw [hWidth]
    exact (div_lt_one hkPos).mpr (by exact_mod_cast (show 1 < k by omega))
  have hKbound : k₀ i + 1 ≤ k :=
    (Nat.succ_le_succ (Finset.le_sup (f := k₀) (Finset.mem_univ i))).trans
      ((le_max_right _ _).trans hk)
  have hShortε : r-l < ε i := by
    rw [hWidth]
    exact (one_div_le_one_div_of_le (by positivity : 0 < (k₀ i : ℝ)+1)
      (by exact_mod_cast hKbound)).trans_lt (hk₀ i)
  have hI : Icc l r ⊆ J := Icc_subset_Icc hl.1 hr.2
  have hEdge : InjOn (fun t : ℝ ↦ P i (t,0)) (Icc l r) := by
    intro x hx y hy he
    have hxy : dist x y ≤ r-l := by
      rw [Real.dist_eq,abs_le]
      exact ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩
    exact hShort i x (hI hx) y (hI hy) (hxy.trans_lt hShortε) he
  exact injOn_forwardPanelStrip_of_material_readout i (fun _ ↦ d) hI hShort₁ hη
    (fun _ _ ↦ hd) e hTarget (P i) Z
    (fun x _ s hs ↦ hPositive _ (by
      rw [hTarget]
      exact ⟨mem_univ _,by linarith [(div_lt_one hη).mpr (hs.2.trans_lt hd)],
        by linarith [div_pos hs.1 hη]⟩))
    (hOutside i) (hRead i) hEdge

end RegularBallCoordinateArrangement

namespace RegularBallCoordinateArrangement

variable {M ι : Type*} [TopologicalSpace M] {U : Set M}
  (F : MaterialFaceSlitFamily U) (f : ConnectedComponents ↥U)

/-- A directed version of an actual member of the native subdivision
is injective on the original closed parameter interval. -/
private theorem directed_common_subedge_injective
    {α : ι → ℝ → M} {V : Set M} {n : ι ⊕ F.Cut → ℕ}
    {q : ∀ i, Fin (n i+1) → ℝ}
    (data : MaterialIntervalSubdivision (Sum.elim α F.path) V n q)
    (d : (Σ i, Fin (n i)) × Bool) :
    Injective (slitDirectedEdgePath (materialSlitEdgePath (Sum.elim α F.path) q) d) := by
  rcases d with ⟨e,s⟩
  cases s
  · exact (data.embed e).injective
  · exact (data.embed e).injective.comp unitInterval.symmHomeomorph.injective

/-- The actual variable-height polygon panel is physically injective
on its entire closed strip. Its outer boundary uses the prescribed
closed physical subedge, its positive heights use the signed collar,
and the two kinds of point cannot project to the same material point.
This uses the very same annulus, forward chart, and chord readout. -/
public theorem injective_native_closed_forwardPanel
    (hA : IsOpen (F.finalFace f))
    (phase : S¹ ≃ₜ ↥(MaterialCutOpen.boundary (F.finalFace f)))
    {n k m : ℕ} (hk : 2 ≤ k) {a η δ R h : ℝ} (ha : 0 < a) (hη : 0 < η)
    (e : OpenPartialHomeomorph Q (S¹ × ℝ))
    (hTarget : e.target = (univ : Set S¹) ×ˢ Ioo (a-1) a)
    (P : Fin n → Plane → ℂ) (mesh : PiecewiseCollarPolygon e R h m)
    (A : S¹ × unitInterval → MaterialCutOpen (F.finalFace f)) (hAInj : Injective A)
    (hAZero : ∀ t, A (t,0) = (phase t).val)
    (hAPos : ∀ (t : S¹) (u : unitInterval), 0 < u →
      complexToSchoenfliesPlane (F.chart f (A (t,u)).project.val) =
        e.symm (t,a-u.val*(a-mesh.height t)))
    (hPZero : ∀ i (t : unitInterval), P i (t.val,0) =
      F.chart f (phase (materialVisitPhase i t.val)).val.project.val)
    (hRead : ∀ i (t s : ℝ), t ∈ J → (materialVisitPhase i t,a-s/η) ∈ e.target →
      complexToSchoenfliesPlane (P i (t,s)) = e.symm (materialVisitPhase i t,a-s/η))
    (hChords : mesh.HasRefinedChordTracks P k a η δ)
    {α : ι → ℝ → M} {V : Set M} {N : ι ⊕ F.Cut → ℕ}
    {q : ∀ i, Fin (N i+1) → ℝ}
    (data : MaterialIntervalSubdivision (Sum.elim α F.path) V N q)
    (edge : Fin n → (Σ i, Fin (N i)) × Bool)
    (hEdge : ∀ i (t : unitInterval), (phase (materialVisitPhase i t.val)).val.project.val =
      slitDirectedEdgePath (materialSlitEdgePath (Sum.elim α F.path) q) (edge i) t)
    (i : Fin n) (j : Fin k) :
    let l := (j.val : ℝ)/(k : ℝ)
    let r := ((j.val : ℝ)+1)/(k : ℝ)
    InjOn (P i) {z | z.1 ∈ Icc l r ∧ z.2 ∈ Icc 0 (η*(a-mesh.height (materialVisitPhase i z.1)))} := by
  intro l r
  let D (t : ℝ) := η*(a-mesh.height (materialVisitPhase i t))
  have hK : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hj : (j.val : ℝ)+1 ≤ (k : ℝ) := by exact_mod_cast j.isLt
  have hl : l ∈ J :=
    ⟨div_nonneg (Nat.cast_nonneg _) hK.le,(div_le_one hK).mpr (by linarith)⟩
  have hr : r ∈ J := ⟨by dsimp [r]; positivity,(div_le_one hK).mpr hj⟩
  have hSub : Icc l r ⊆ J := Icc_subset_Icc hl.1 hr.2
  have hWidth : r-l = 1/(k : ℝ) := by dsimp [r,l]; rw [← sub_div]; ring
  have hShort : r-l < 1 := by
    rw [hWidth]
    exact (div_lt_one hK).mpr (by exact_mod_cast (show 1 < k by omega))
  have hDpos (x : ℝ) : 0 < D x :=
    mul_pos hη (sub_pos.mpr ((mesh.height_mem _).2.trans ha))
  obtain ⟨f0,d0,hR,hf0,hf1,hDepth⟩ := hChords i j
  have hCont : ContinuousOn f0 J := fun t ht ↦ (hR t ht).1.continuousAt.continuousWithinAt
  have hOnto : Icc l r ⊆ f0 '' J := by
    have hImg := intermediate_value_Icc (show (0 : ℝ) ≤ 1 from zero_le_one) hCont
    rwa [hf0,hf1] at hImg
  have hBound (x : ℝ) (hx : x ∈ Icc l r) : D x < η := by
    obtain ⟨t,ht,rfl⟩ := hOnto hx
    have hh := (hDepth t ht).2.2.2.2
    change d0 t = D (f0 t) at hh
    rw [← hh]
    exact ((hDepth t ht).2.2.1).trans_le (min_le_right _ _)
  let Z := (fun x : MaterialCutOpen (F.finalFace f) ↦ complexToSchoenfliesPlane (F.chart f x.project.val)) ''
    {x | x.project.val ∈ F.finalFace f}
  have hANative (t : S¹) (u : unitInterval) (hu : 0 < u) :
      (A (t,u)).project.val ∈ F.finalFace f := by
    by_contra hOut
    have hBoundary : A (t,u) ∈ MaterialCutOpen.boundary (F.finalFace f) := by
      change (A (t,u)).project.val ∈ frontier (F.finalFace f)
      rw [hA.frontier_eq]
      exact ⟨(A (t,u)).project.property,hOut⟩
    obtain ⟨s,hs⟩ := phase.surjective ⟨A (t,u),hBoundary⟩
    have he : A (s,0) = A (t,u) := (hAZero s).trans (congrArg Subtype.val hs)
    exact hu.ne' (congrArg Prod.snd (hAInj he)).symm
  have hPos (x : ℝ) (_ : x ∈ Icc l r) (s : ℝ) (hs : s ∈ Ioc 0 (D x)) :
      e.symm (materialVisitPhase i x,a-s/η) ∈ Z := by
    let t := materialVisitPhase i x
    let u : unitInterval :=
      ⟨s/D x,div_nonneg hs.1.le (hDpos x).le,(div_le_one (hDpos x)).mpr hs.2⟩
    have hu : 0 < u := div_pos hs.1 (hDpos x)
    refine ⟨A (t,u),hANative t u hu,?_⟩
    change complexToSchoenfliesPlane (F.chart f (A (t,u)).project.val) = _
    rw [hAPos t u hu]
    have hDiv : u.val*(a-mesh.height t) = s/η := by
      change (s/(η*(a-mesh.height t)))*(a-mesh.height t) = s/η
      have hh : a-mesh.height t ≠ 0 := (sub_pos.mpr ((mesh.height_mem t).2.trans ha)).ne'
      field_simp [hη.ne',hh]
    rw [hDiv]
  have hSource : closure (F.finalFace f) ⊆ (F.chart f).source :=
    (closure_mono (sdiff_subset : F.finalFace f ⊆ connectedComponentIn U (F.representative f).val)).trans
      (F.closure_source f)
  have hOutside (t : ℝ) (ht : t ∈ J) : complexToSchoenfliesPlane (P i (t,0)) ∉ Z := by
    rw [hPZero i ⟨t,ht⟩]
    let z := phase (materialVisitPhase i t)
    rintro ⟨x,hx,he⟩
    have hz : z.val.project.val ∈ frontier (F.finalFace f) := z.property
    have hEq := (F.chart f).injOn (hSource x.project.property) (hSource z.val.project.property)
      (complexToSchoenfliesPlane.injective he)
    exact ((hA.frontier_eq ▸ hz).2) (hEq ▸ hx)
  have hZeroInj : InjOn (fun t : ℝ ↦ P i (t,0)) (Icc l r) := by
    intro x hx y hy he
    let u : unitInterval := ⟨x,hSub hx⟩
    let v : unitInterval := ⟨y,hSub hy⟩
    have he' : P i (u.val,0) = P i (v.val,0) := he
    rw [hPZero i u,hPZero i v] at he'
    have hEq := (F.chart f).injOn
      (hSource (phase (materialVisitPhase i u.val)).val.project.property)
      (hSource (phase (materialVisitPhase i v.val)).val.project.property) he'
    rw [hEdge i u,hEdge i v] at hEq
    exact congrArg Subtype.val (directed_common_subedge_injective F data (edge i) hEq)
  exact injOn_forwardPanelStrip_of_material_readout i D hSub hShort hη hBound e hTarget
    (P i) Z hPos hOutside (hRead i) hZeroInj

end RegularBallCoordinateArrangement

end LeanGeometry.Ilmanen1995
