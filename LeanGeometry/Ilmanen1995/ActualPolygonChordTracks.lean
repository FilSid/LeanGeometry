module

public import LeanGeometry.Ilmanen1995.MaterialPhasePolygonAnnulus
public import LeanGeometry.Ilmanen1995.CommonPolygonShoreSubdivision
public import LeanGeometry.Ilmanen1995.MaterialChordPhaseAgreement
import LeanGeometry.Ilmanen1995.PositiveTrackChordCoordinates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Smooth readouts of the chords of the actual regular-cut polygons -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Function Set Topology Schoenflies
open scoped ContDiff unitInterval

local notation "S¹" => AddCircle (1 : ℝ)
local notation "Q" => Schoenflies.Plane
local notation "Plane" => ℝ × ℝ

/-- The common phase of one closed original visit, evaluated at its real
unit coordinate. -/
@[expose] public noncomputable def materialVisitPhase {n : ℕ} (i : Fin n) (t : ℝ) : S¹ :=
  ((((i.val : ℝ)+t)/(n : ℝ) : ℝ) : S¹)

/-- The closed unit parameters of the affine chords of one subdivision,
read by the matching native forward charts at their actual depth. -/
@[expose] public def PiecewiseCollarPolygon.HasRefinedChordTracks
    {e : OpenPartialHomeomorph Q (S¹ × ℝ)} {R h : ℝ} {m n : ℕ}
    (mesh : PiecewiseCollarPolygon e R h m) (P : Fin n → Plane → ℂ)
    (k : ℕ) (a η δ : ℝ) : Prop :=
  ∀ (i : Fin n) (j : Fin k),
        let l := (j.val : ℝ)/(k : ℝ)
        let r := ((j.val : ℝ)+1)/(k : ℝ)
        let γ := lineMap (P i (l,η*(a-h))) (P i (r,η*(a-h)))
        ∃ (q D : ℝ → ℝ),
          (∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 q t ∧ ContDiffAt ℝ 2 D t ∧ 0 < deriv q t) ∧
          q 0 = l ∧ q 1 = r ∧
          (∀ t ∈ Icc (0 : ℝ) 1, q t ∈ Icc l r ∧ 0 < D t ∧ D t < min δ η ∧
            γ t = P i (q t,D t) ∧ D t = η*(a-mesh.height (materialVisitPhase i (q t))))

/-- On a sufficiently fine common polygon mesh, the closed affine
chords are read by the same (C^2) material rectangles that start at
the original visits. Both readings identify the depth of the chosen
polygon wall, including the chord endpoints. -/
public theorem PiecewiseCollarPolygon.exists_smooth_refinedChordReadout
    {n : ℕ} {a η δ R h : ℝ} (ha : 0 < a) (ha' : a < 1) (hη : 0 < η)
    (hδ : 0 < δ) (hR : 0 < R) (hh : h ∈ Ioo (-R) 0)
    (hSmall : η*(a+R) < δ)
    (e : OpenPartialHomeomorph Q (S¹ × ℝ))
    (hTarget : e.target = (univ : Set S¹) ×ˢ Ioo (a-1) a)
    (hBand : (univ : Set S¹) ×ˢ Ioo (-R) R ⊆ e.target)
    (P : Fin n → Plane → ℂ)
    (hP : ∀ i,
      let W := Ioo (-δ) (1+δ) ×ˢ Ioo (-δ) δ
      ContDiffOn ℝ 2 (P i) W ∧ ∀ z ∈ W, Bijective (fderiv ℝ (P i) z))
    (hTrack : ∀ i (x s : ℝ), x ∈ Icc 0 1 → (materialVisitPhase i x,a-s/η) ∈ e.target →
      complexToSchoenfliesPlane (P i (x,s)) = e.symm (materialVisitPhase i x,a-s/η)) :
    ∃ cutoff : ℕ, ∀ k ≥ cutoff, 0 < k →
      ∀ m : ℕ, m+3 = n*k → ∀ mesh : PiecewiseCollarPolygon e R h m,
      mesh.HasRefinedChordTracks P k a η δ := by
  classical
  let W := Ioo (-δ) (1+δ) ×ˢ Ioo 0 (min δ η)
  let s := η*(a-h)
  have hW : IsOpen W := isOpen_Ioo.prod isOpen_Ioo
  have hSub : W ⊆ Ioo (-δ) (1+δ) ×ˢ Ioo (-δ) δ := by
    intro z hz
    exact ⟨hz.1,(neg_lt_zero.mpr hδ).trans hz.2.1,hz.2.2.trans_le (min_le_left _ _)⟩
  have hs : 0 < s := mul_pos hη (sub_pos.mpr (hh.2.trans ha))
  have hsη : s < η := by
    have hm : (((0 : ℝ) : S¹),h) ∈ e.target := hBand ⟨mem_univ _,hh.1,hh.2.trans hR⟩
    rw [hTarget] at hm
    simpa only [s,mul_one] using mul_lt_mul_of_pos_left (show a-h < 1 by linarith [hm.2.1]) hη
  have hsδ : s < δ := (mul_lt_mul_of_pos_left (by linarith [hh.1] : a-h < a+R) hη).trans hSmall
  have hKW : Icc (0 : ℝ) 1 ×ˢ ({s} : Set ℝ) ⊆ W := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    obtain rfl : y = s := hy
    exact ⟨⟨(neg_lt_zero.mpr hδ).trans_le hx.1,hx.2.trans_lt (by linarith)⟩,hs,lt_min hsδ hsη⟩
  have hLocal (i : Fin n) := exists_uniform_short_chords_in_regular_forward_track_at_height
    isCompact_Icc hW hKW hs ((hP i).1.mono hSub) (fun z hz ↦ (hP i).2 z (hSub hz))
  choose d hd hChords using hLocal
  have hk₀ (i : Fin n) := exists_nat_one_div_lt (hd i)
  choose k₀ hk₀ using hk₀
  let cutoff := Finset.univ.sup k₀ + 1
  refine ⟨cutoff,fun k hk hkPos m hmk mesh i j ↦ ?_⟩
  intro l r γ
  have hkR : (0 : ℝ) < k := by exact_mod_cast hkPos
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hj : (j.val : ℝ)+1 ≤ (k : ℝ) := by exact_mod_cast j.isLt
  have hl : l ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hkR.le,(div_le_one hkR).mpr (by linarith)⟩
  have hr : r ∈ Icc (0 : ℝ) 1 := ⟨by dsimp [r]; positivity,(div_le_one hkR).mpr hj⟩
  have hWidth : r-l = 1/(k : ℝ) := by dsimp [r,l]; rw [← sub_div]; ring
  have hlr : l < r := by linarith [one_div_pos.mpr hkR, hWidth]
  have hkbound : k₀ i + 1 ≤ k :=
    (Nat.succ_le_succ (Finset.le_sup (f := k₀) (Finset.mem_univ i))).trans hk
  have hShort : r-l < d i := by
    rw [hWidth]
    exact (one_div_le_one_div_of_le (by positivity : 0 < (k₀ i : ℝ)+1)
      (by exact_mod_cast hkbound)).trans_lt (hk₀ i)
  obtain ⟨E,hE,hEInv,hERead,⟨hLeft,hRight⟩,hG,hDeriv,hChord⟩ :=
    hChords i l hl r hr hlr hShort
  let q (t : ℝ) := (E (γ t)).1
  let D (t : ℝ) := s+(E (γ t)).2
  have hGammaSmooth : ContDiff ℝ 2 γ := by
    change ContDiff ℝ 2 (fun t : ℝ ↦ lineMap (P i (l,s)) (P i (r,s)) t)
    simp only [lineMap_apply_module]
    exact ((contDiff_const.sub contDiff_id).smul contDiff_const).add
      (contDiff_id.smul contDiff_const)
  have hA (t : ℝ) (ht : t ∈ Icc 0 1) : ContDiffAt ℝ 2 (E ∘ γ) t :=
    ((hE (γ t) (hG ht)).contDiffAt (E.open_source.mem_nhds (hG ht))).comp t hGammaSmooth.contDiffAt
  have hLeft' : q 0 = l := by
    unfold q γ
    rw [lineMap_apply_zero,hLeft]
  have hRight' : q 1 = r := by
    unfold q γ
    rw [lineMap_apply_one,hRight]
  refine ⟨q,D,fun t ht ↦ ⟨(hA t ht).fst, contDiffAt_const.add (hA t ht).snd,hDeriv t ht⟩,
    hLeft',hRight',?_⟩
  intro t ht
  obtain ⟨hq,hD,hDW,hRead⟩ := hChord t ht
  have hQ : q t ∈ Icc (0 : ℝ) 1 := Icc_subset_Icc hl.1 hr.2 hq
  have hDη : D t < η := hDW.2.2.trans_le (min_le_right _ _)
  have hTargetD (x d : ℝ) (hd0 : 0 < d) (hd1 : d < η) :
      (materialVisitPhase i x,a-d/η) ∈ e.target := by
    rw [hTarget]
    refine ⟨mem_univ _,?_,?_⟩
    · linarith [(div_lt_one hη).mpr hd1]
    · linarith [div_pos hd0 hη]
  let index : Fin (m+3) := Fin.cast hmk.symm (finProdFinEquiv (i,j))
  have hVal : index.val = j.val + k*i.val := rfl
  have hLeftPhase : materialVisitPhase i l =
      ((((index.val : ℝ)/((m+3 : ℕ) : ℝ)) : ℝ) : S¹) := by
    unfold materialVisitPhase l
    rw [hVal,hmk,Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
    congr 1
    field_simp
    ring
  have hRightPhase : materialVisitPhase i r =
      ((((((index.val+1 : ℕ) : ℝ)/((m+3 : ℕ) : ℝ)) : ℝ)) : S¹) := by
    unfold materialVisitPhase r
    rw [hVal,hmk,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_one]
    congr 1
    field_simp
    ring
  have hSample (x : ℝ) (hx : x ∈ Icc 0 1) :
      complexToSchoenfliesPlane (P i (x,s)) = e.symm (materialVisitPhase i x,h) := by
    have he : a-s/η = h := by dsimp [s]; field_simp; ring
    exact hTrack i x s hx (he ▸ hTargetD x s hs hsη) |>.trans (by rw [he])
  have hLine : complexToSchoenfliesPlane (γ t) =
      lineMap (e.symm (((index.val : ℝ)/((m+3 : ℕ) : ℝ) : S¹),h))
        (e.symm (((((index.val+1 : ℕ) : ℝ)/((m+3 : ℕ) : ℝ) : ℝ) : S¹),h)) t := by
    unfold γ
    rw [← hLeftPhase,← hRightPhase,← hSample l hl,← hSample r hr]
    simp only [lineMap_apply_module,map_add,map_smul,s]
  obtain ⟨_,_,_,hExact⟩ := mesh.chord_track_agreement hBand hη.ne' hR
    (fun z ↦ complexToSchoenfliesPlane (P i z)) index t ht (q t) (D t)
    (hTargetD _ _ hD hDη) (hTrack i (q t) (D t) hQ (hTargetD _ _ hD hDη))
    (hLine.symm.trans (congrArg complexToSchoenfliesPlane hRead))
  exact ⟨hq,hD,hDW.2.2,hRead,hExact⟩

namespace RegularBallCoordinateArrangement

/-- Native regular forward rectangles and chord coordinates at a fixed
shared subdivision size. Each chord coordinate reads the same signed
collar as the polygon. -/
@[expose] public def HasNativeRefinedChordTracks {M : Type*} [TopologicalSpace M]
    {U : Set M} {F : MaterialFaceSlitFamily U} {f : ConnectedComponents ↥U}
    (phase : S¹ ≃ₜ ↥(MaterialCutOpen.boundary (F.finalFace f)))
    {n : ℕ} (γ : Fin n → ℝ → ℂ) (k m : ℕ) : Prop :=
  let X := MaterialCutOpen (F.finalFace f)
  let p (x : X) := complexToSchoenfliesPlane (F.chart f x.project.val)
  ∃ (a η δ R h : ℝ) (e : OpenPartialHomeomorph Q (S¹ × ℝ))
    (P : Fin n → Plane → ℂ) (mesh : PiecewiseCollarPolygon e R h m)
    (A : S¹ × I → X) (Core : Set X),
        m+3 = n*k ∧ 0 < a ∧ a < 1 ∧ 0 < η ∧ 0 < δ ∧
        e.target = (univ : Set S¹) ×ˢ Ioo (a-1) a ∧
        IsClosedEmbedding A ∧ (∀ t, A (t,0) = (phase t).val) ∧
        (∀ (t : S¹) (u : I), 0 < u →
          p (A (t,u)) = e.symm (t,a-u.val*(a-mesh.height t))) ∧
        p '' Core = mesh.triangulation.space ∧
        Core ∩ range A = range (fun t : S¹ ↦ A (t,1)) ∧ Core ∪ range A = univ ∧
        (∀ i,
          let W := Ioo (-δ) (1+δ) ×ˢ Ioo (-δ) δ
          ContDiffOn ℝ 2 (P i) W ∧ (∀ z ∈ W, Bijective (fderiv ℝ (P i) z)) ∧
          ∀ t : I, P i (t.val,0) = γ i t.val) ∧
        (∀ i (x s : ℝ), x ∈ Icc 0 1 → (materialVisitPhase i x,a-s/η) ∈ e.target →
          complexToSchoenfliesPlane (P i (x,s)) = e.symm (materialVisitPhase i x,a-s/η)) ∧
        mesh.HasRefinedChordTracks P k a η δ

/-- The chosen forward charts, sampled height and full material annulus
of one native refinement. The signed source lies on the open material
side, and the vertical parameter keeps its original affine meaning. -/
public structure NativeRefinedChordTrackData {M : Type*} [TopologicalSpace M]
    {U : Set M} {F : MaterialFaceSlitFamily U} {f : ConnectedComponents ↥U}
    (phase : S¹ ≃ₜ ↥(MaterialCutOpen.boundary (F.finalFace f)))
    {n : ℕ} (γ : Fin n → ℝ → ℂ) (k m : ℕ) where
  a : ℝ
  η : ℝ
  δ : ℝ
  R : ℝ
  h : ℝ
  e : OpenPartialHomeomorph Q (S¹ × ℝ)
  P : Fin n → Plane → ℂ
  mesh : PiecewiseCollarPolygon e R h m
  annulus : S¹ × I → MaterialCutOpen (F.finalFace f)
  core : Set (MaterialCutOpen (F.finalFace f))
  size : m+3 = n*k
  trim_pos : 0 < a
  trim_lt_one : a < 1
  step_pos : 0 < η
  width_pos : 0 < δ
  target : e.target = (univ : Set S¹) ×ˢ Ioo (a-1) a
  embedded : IsClosedEmbedding annulus
  outer : ∀ t, annulus (t,0) = (phase t).val
  positive : ∀ (t : S¹) (u : I), 0 < u →
    complexToSchoenfliesPlane (F.chart f (annulus (t,u)).project.val) =
      e.symm (t,a-u.val*(a-mesh.height t))
  core_image : (fun (x : MaterialCutOpen (F.finalFace f)) ↦
    complexToSchoenfliesPlane (F.chart f x.project.val)) '' core = mesh.triangulation.space
  meet : core ∩ range annulus = range (fun t : S¹ ↦ annulus (t,1))
  cover : core ∪ range annulus = univ
  forward : ∀ i,
    let W := Ioo (-δ) (1+δ) ×ˢ Ioo (-δ) δ
    ContDiffOn ℝ 2 (P i) W ∧ (∀ z ∈ W, Bijective (fderiv ℝ (P i) z)) ∧
      ∀ t : I, P i (t.val,0) = γ i t.val
  signed : ∀ i (x s : ℝ), x ∈ Icc 0 1 → (materialVisitPhase i x,a-s/η) ∈ e.target →
    complexToSchoenfliesPlane (P i (x,s)) = e.symm (materialVisitPhase i x,a-s/η)
  chord : mesh.HasRefinedChordTracks P k a η δ
  sample : h ∈ Ioo (a-1) a
  positive_source : e.source ⊆ (fun (x : MaterialCutOpen (F.finalFace f)) ↦
    complexToSchoenfliesPlane (F.chart f x.project.val)) ''
      {x | x.project.val ∈ F.finalFace f}
  vertical : ∀ i (t : I), ∃ v : ℂ, ∀ s : ℝ, P i (t.val,s) = γ i t.val + s • v

/-- From the actual phase-polygon data of a regular cut face, produce
the native (C^2) chord readouts on every sufficiently fine multiple
of the original visit subdivision. The smooth inverse is taken only
at positive depth. -/
public theorem HasParametrizedPhasePolygonsFrom.exists_native_refinedChordTracks_withSamples
    {M : Type*} [TopologicalSpace M] [T2Space M] {U : Set M}
    {F : MaterialFaceSlitFamily U} {f : ConnectedComponents ↥U}
    {phase : S¹ ≃ₜ ↥(MaterialCutOpen.boundary (F.finalFace f))}
    {n m₀ : ℕ} (hn : 0 < n) {γ : Fin n → ℝ → ℂ}
    (data : HasParametrizedPhasePolygonsFrom F f phase γ m₀)
    (hA : IsOpen (F.finalFace f))
    (hRead : ∀ (i : Fin n) (t : I), γ i t.val =
      F.chart f (phase (materialVisitPhase i t.val)).val.project.val) :
    ∃ cutoff : ℕ, ∀ k ≥ cutoff, 0 < k →
      ∃ m : ℕ, Nonempty (NativeRefinedChordTrackData phase γ k m) := by
  unfold HasParametrizedPhasePolygonsFrom at data
  obtain ⟨a,η,c,v,ha,ha₁,hη,hC,hZero,hProject,hInj,hTrimOpen,hInterior,hMove,hTrim,
    δ,R,h,e,hδ,hR,hh,hBound,hTarget,hBand,hTrack,hK,P,hP,hMeshes⟩ := data
  have hAgree (i : Fin n) (x s : ℝ) (hx : x ∈ Icc 0 1)
      (ht : (materialVisitPhase i x,a.val-s/η.val) ∈ e.target) :
      complexToSchoenfliesPlane (P i (x,s)) = e.symm (materialVisitPhase i x,a.val-s/η.val) := by
    let t : I := ⟨x,hx⟩
    have hη' : η.val ≠ 0 := ne_of_gt hη
    rw [(hP i).2.2 t s,hRead i t,hTrack _ ht]
    have hScale : η.val*(a.val-(a.val-s/η.val)) = s := by field_simp; ring
    change complexToSchoenfliesPlane (_ + s • v (materialVisitPhase i x)) =
      complexToSchoenfliesPlane (_ + _ • v (materialVisitPhase i x))
    rw [hScale]
  obtain ⟨cutoff,hChords⟩ := PiecewiseCollarPolygon.exists_smooth_refinedChordReadout
    ha ha₁ hη hδ hR hh hBound e hTarget hBand P
    (fun i ↦ ⟨(hP i).1,(hP i).2.1⟩) hAgree
  refine ⟨max cutoff (m₀+3),fun k hk hk' ↦ ?_⟩
  obtain ⟨m,hm,⟨mesh⟩⟩ := exists_collarPolygon_with_visit_multiplier e R h hn
    ((le_max_right _ _).trans hk) hMeshes
  let X := MaterialCutOpen (F.finalFace f)
  let V : Set X := {z | z.project.val ∈ F.finalFace f}
  let p (x : X) := complexToSchoenfliesPlane (F.chart f x.project.val)
  let Core := (V \ c '' ((univ : Set S¹) ×ˢ Iio a)) ∩ p ⁻¹' mesh.triangulation.space
  let : T2Space X := MaterialCutOpen.t2Space
  have hAllZero : ∀ x ∉ V, ∃ t, c (t,0) = x := by
    intro x hx
    have hxB : x ∈ MaterialCutOpen.boundary (F.finalFace f) := by
      change x.project.val ∈ frontier (F.finalFace f)
      rw [hA.frontier_eq]
      exact ⟨x.project.property,hx⟩
    obtain ⟨t,ht⟩ := phase.surjective ⟨x,hxB⟩
    exact ⟨t,(hZero t).trans (congrArg Subtype.val ht)⟩
  have hReadDepth (t : S¹) (u : I) (hu : 0 < u) (hu₁ : u < 1) :
      p (c (t,u)) = e.symm (t,a.val-u.val) := by
    have ht : (t,a.val-u.val) ∈ e.target := by
      rw [hTarget]
      exact ⟨mem_univ _,by linarith [show u.val < 1 from hu₁],
        by linarith [show 0 < u.val from hu]⟩
    rw [hTrack _ ht]
    simpa only [Prod.fst,Prod.snd,sub_sub_cancel] using hMove t u
  obtain ⟨A,hEmbed,hHeight,hOrigin,hOne,hTrim,hRing,hProjCore,hMeet,hCover⟩ :=
    exists_materialPhaseAnnulus_of_collarPolygon p hInj c hC hInterior hAllZero ha e mesh
      hBand hTarget hReadDepth hK
  refine ⟨m,⟨⟨a.val,η.val,δ,R,h,e,P,mesh,A,Core,hm,ha,ha₁,hη,hδ,hTarget,hEmbed,
    fun t ↦ (hOrigin t).trans (hZero t),?_,hProjCore,hMeet,hCover,?_,hAgree,
    hChords k ((le_max_left _ _).trans hk) hk' m hm mesh,?_,?_,?_⟩⟩⟩
  · intro t u hu
    obtain ⟨d,hd,hAu⟩ := hHeight t u
    have hWall : (t,mesh.height t) ∈ e.target :=
      hBand ⟨mem_univ _,(mesh.height_mem t).1,(mesh.height_mem t).2.trans hR⟩
    rw [hTarget] at hWall
    have hDepth : 0 < a.val-mesh.height t := sub_pos.mpr hWall.2.2
    have hd0 : 0 < d := show 0 < d.val from hd ▸ mul_pos (show 0 < u.val from hu) hDepth
    have hd1 : d < 1 := show d.val < 1 from hd.symm ▸
      (mul_le_of_le_one_left hDepth.le u.property.2).trans_lt (by linarith [hWall.2.1])
    change p (A (t,u)) = e.symm (t,a.val-u.val*(a.val-mesh.height t))
    rw [hAu,hReadDepth t d hd0 hd1,hd]
  · intro i
    refine ⟨(hP i).1,(hP i).2.1,fun t ↦ ?_⟩
    rw [(hP i).2.2 t 0,zero_smul,add_zero]

  · have hmem : (((0 : ℝ) : S¹),h) ∈ e.target := hBand
      ⟨mem_univ _,hh.1,hh.2.trans hR⟩
    rw [hTarget] at hmem
    exact hmem.2
  · intro z hz
    have ht := e.map_source hz
    have hdepth : a.val - (e z).2 ∈ Ioo (0 : ℝ) 1 := by
      rw [hTarget] at ht
      exact ⟨sub_pos.mpr ht.2.2, by linarith [ht.2.1]⟩
    let u : I := ⟨a.val-(e z).2,hdepth.1.le,hdepth.2.le⟩
    refine ⟨c ((e z).1,u),(hInterior _ _).mpr hdepth.1,?_⟩
    change p (c ((e z).1,u)) = z
    rw [hReadDepth _ u hdepth.1 hdepth.2]
    change e.symm ((e z).1,a.val-(a.val-(e z).2)) = z
    rw [sub_sub_cancel,Prod.eta,e.left_inv hz]
  · intro i t
    exact ⟨v (materialVisitPhase i t.val),(hP i).2.2 t⟩

/-- The original native polygon data are obtained by forgetting the
sample-height and source membership certificates. -/
public theorem HasParametrizedPhasePolygonsFrom.exists_native_refinedChordTracks
    {M : Type*} [TopologicalSpace M] [T2Space M] {U : Set M}
    {F : MaterialFaceSlitFamily U} {f : ConnectedComponents ↥U}
    {phase : S¹ ≃ₜ ↥(MaterialCutOpen.boundary (F.finalFace f))}
    {n m₀ : ℕ} (hn : 0 < n) {γ : Fin n → ℝ → ℂ}
    (data : HasParametrizedPhasePolygonsFrom F f phase γ m₀)
    (hA : IsOpen (F.finalFace f))
    (hRead : ∀ (i : Fin n) (t : I), γ i t.val =
      F.chart f (phase (materialVisitPhase i t.val)).val.project.val) :
    ∃ cutoff : ℕ, ∀ k ≥ cutoff, 0 < k →
      ∃ m : ℕ, HasNativeRefinedChordTracks phase γ k m := by
  obtain ⟨bound,hBound⟩ := data.exists_native_refinedChordTracks_withSamples hn hA hRead
  refine ⟨bound,fun k hk hk' ↦ ?_⟩
  obtain ⟨m,⟨d⟩⟩ := hBound k hk hk'
  exact ⟨m,d.a,d.η,d.δ,d.R,d.h,d.e,d.P,d.mesh,d.annulus,d.core,d.size,d.trim_pos,d.trim_lt_one,
    d.step_pos,d.width_pos,d.target,d.embedded,d.outer,d.positive,d.core_image,d.meet,d.cover,d.forward,
    d.signed,d.chord⟩

end RegularBallCoordinateArrangement

end LeanGeometry.Ilmanen1995
