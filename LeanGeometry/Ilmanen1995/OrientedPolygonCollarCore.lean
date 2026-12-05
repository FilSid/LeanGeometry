module

public import LeanGeometry.Ilmanen1995.CollarPolygonExterior
public import LeanGeometry.Ilmanen1995.PolygonChordRefinement
import all LeanGeometry.Ilmanen1995.InscribedPolygonCollar -- for uniform interval coverage

/-! # Actual finite collar triangles attached to the refined polygonal core -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Function Set Topology Geometry Schoenflies
open scoped ContDiff

local notation "Plane" => Schoenflies.Plane
local notation "Param" => ℝ × ℝ
local notation "S¹" => AddCircle (1 : ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "π₁" => ((↑) : ℝ → S¹)

private theorem real_periodic_chord_angular_lift
    (e : OpenPartialHomeomorph Plane (S¹ × ℝ)) (c : ℝ) (u v : Plane)
    (hChord : MapsTo (lineMap u v) I (realPeriodicCollar e c).source)
    (hLong : ∀ t ∈ I, 0 < deriv (fun t' ↦ (realPeriodicCollar e c (lineMap u v t')).1) t)
    {a b : ℝ} (hab : a < b) (hSmall : b-a < 1)
    (ha : (e u).1 = (a : S¹)) (hb : (e v).1 = (b : S¹)) :
    ∃ q : Plane → ℝ, ContinuousOn (q ∘ lineMap u v) I ∧ StrictMonoOn (q ∘ lineMap u v) I ∧
      q u = a ∧ q v = b ∧
      ∀ t ∈ I, (q (lineMap u v t) : S¹) = (e (lineMap u v t)).1 := by
  let d := realPeriodicCollar e c
  let f (t : ℝ) := (d (lineMap u v t)).1
  have h₀ : (0 : ℝ) ∈ I := ⟨le_rfl,zero_le_one⟩
  have h₁ : (1 : ℝ) ∈ I := ⟨zero_le_one,le_rfl⟩
  have hfC : ContinuousOn f I := fun t ht ↦
    (differentiableAt_of_deriv_ne_zero (hLong t ht).ne').continuousAt.continuousWithinAt
  have hfM : StrictMonoOn f I := strictMonoOn_of_deriv_pos (convex_Icc _ _) hfC
    (fun t ht ↦ hLong t (interior_subset ht))
  have hfL (t : ℝ) (ht : t ∈ I) : (f t : S¹) = (e (lineMap u v t)).1 :=
    congrArg Prod.fst (realPeriodicCollar_read e c (hChord ht))
  have hLo : (f 0 : S¹) = a := by simpa only [lineMap_apply_zero,ha] using hfL 0 h₀
  have hHi : (f 1 : S¹) = b := by simpa only [lineMap_apply_one,hb] using hfL 1 h₁
  have hS0 : f 0 ∈ Ioo c (c+1) := realPeriodicCollar_longitudinal_mem e c (hChord h₀)
  have hS1 : f 1 ∈ Ioo c (c+1) := realPeriodicCollar_longitudinal_mem e c (hChord h₁)
  have hDiff0 : f 1-f 0 ∈ Ico (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (hfM h₀ h₁ zero_lt_one).le,by linarith [hS0.1,hS1.2]⟩
  have hDiff1 : b-a ∈ Ico (0 : ℝ) 1 := ⟨sub_nonneg.mpr hab.le,hSmall⟩
  have hEq : f 1-f 0 = b-a := by
    apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0)
      (by simpa only [zero_add] using hDiff0) (by simpa only [zero_add] using hDiff1)).mp
    rw [AddCircle.coe_sub,AddCircle.coe_sub,hLo,hHi]
  let q (y : Plane) := (d y).1 - f 0 + a
  refine ⟨q,(hfC.sub continuousOn_const).add continuousOn_const,?_,?_,?_,?_⟩
  · intro x hx y hy hxy
    change f x-f 0+a < f y-f 0+a
    linarith [hfM hx hy hxy]
  · change (d u).1-f 0+a = a
    simp only [f,lineMap_apply_zero,sub_self,zero_add]
  · change (d v).1-f 0+a = b
    have hv : (d v).1 = f 1 := by simp only [f,lineMap_apply_one]
    rw [hv,hEq,sub_add_cancel]
  · intro t ht
    change ((f t-f 0+a : ℝ) : S¹) = _
    rw [AddCircle.coe_add,AddCircle.coe_sub,hLo,sub_add_cancel,hfL t ht]

/-- Each actual refined chord band meets the closed polygonal core
precisely along its original straight chord. This uses the exact
particular annulus seam, with heights read from the same graph. -/
public theorem periodicCollarChordBandRegion_inter_core_eq_chord
    (d : OpenPartialHomeomorph Plane (S¹ × ℝ)) {R : ℝ} (hR : 0 < R)
    (hT : (univ : Set S¹) ×ˢ Ioo (-R) R ⊆ d.target)
    (g : S¹ → ℝ) (hg : ∀ θ, g θ ∈ Ioo (-R) 0)
    {P K : Set Plane} (hP : P = range (fun θ ↦ d.symm (θ,g θ)))
    (hAttach : collarGraphStrip d g ∩ K = P)
    (u v : Plane) (hChord : segment ℝ u v ⊆ P) :
    periodicCollarChordBandRegion d u v ∩ K = segment ℝ u v := by
  have hTarget (θ : S¹) : (θ,g θ) ∈ d.target := hT ⟨mem_univ _,(hg θ).1,(hg θ).2.trans hR⟩
  have hGraph (y : Plane) (hy : y ∈ P) : y ∈ d.source ∧ (d y).2 = g (d y).1 :=
    collarGraphHeight_eq_of_inner_wall d g hTarget (hP ▸ hy)
  have hRegion := periodicCollarChordBandRegion_eq_stripOver d g u v
    (fun t ht ↦ (hGraph _ (hChord (lineMap_mem_segment ℝ u v ht))).2)
  rw [hRegion]
  apply subset_antisymm
  · rintro y ⟨⟨hy,hproj⟩,hyK⟩
    have hyP : y ∈ P := hAttach ▸ ⟨hy,hyK⟩
    obtain ⟨z,hz,he⟩ := hproj
    have hzG := hGraph z (hChord hz)
    have hyG := hGraph y hyP
    have hFirst : (d z).1 = (d y).1 := he
    have heq : d z = d y := Prod.ext hFirst (hzG.2.trans ((congrArg g hFirst).trans hyG.2.symm))
    exact d.injOn hzG.1 hyG.1 heq ▸ hz
  · intro y hy
    have hyP := hChord hy
    have hyGraph := hGraph y hyP
    have hyK : y ∈ K := (hAttach.symm ▸ hyP : y ∈ collarGraphStrip d g ∩ K).2
    refine ⟨⟨⟨hyGraph.1,?_⟩,mem_image_of_mem _ hy⟩,hyK⟩
    rw [hyGraph.2]
    exact ⟨le_rfl,(hg (d y).1).2.le⟩

private theorem uniform_level_inherited_smoothness
    {n : ℕ∞ω} (hn : 1 ≤ n)
    (e : OpenPartialHomeomorph Plane (S¹ × ℝ)) {R : ℝ}
    (hT : (univ : Set S¹) ×ˢ Ioo (-R) R ⊆ e.target)
    (hInverse : ContDiffOn ℝ n (fun z : Param ↦ e.symm ((z.1 : S¹),z.2))
      {z : Param | ((z.1 : S¹),z.2) ∈ e.target})
    {h : ℝ} (hh : h ∈ Ioo (-R) R) :
    ContDiff ℝ 1 (fun t : ℝ ↦ e.symm ((t : S¹),h)) := by
  apply contDiffOn_univ.mp
  have hLine : ContDiff ℝ 1 (fun t : ℝ ↦ ((t,h) : Param)) := contDiff_id.prodMk contDiff_const
  exact (hInverse.of_le hn).comp hLine.contDiffOn (fun _ _ ↦ hT ⟨mem_univ _,hh⟩)

/-- Uniformly fine meshes of an actual smooth periodic collar yield
one consistently selected normal, a finite simplicial core with actual
refined chord faces, and a pair of embedded collar triangles over every
refined chord. The triangle carriers cover the exact common annular
strip, and each band meets the core in precisely its own straight chord. -/
public theorem exists_uniform_oriented_periodicCollar_refined_core
    {k : ℕ∞ω} (hk : 1 ≤ k)
    (e : OpenPartialHomeomorph Plane (S¹ × ℝ)) {R h : ℝ} (hR : 0 < R)
    (hT : (univ : Set S¹) ×ˢ Ioo (-R) R ⊆ e.target) (hh : h ∈ Ioo (-R) 0)
    (hAngle : ContDiffOn ℝ k
      (fun y ↦ (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
        (e y).1 : ℂ)) e.source)
    (hHeight : ContDiffOn ℝ k (fun y ↦ (e y).2) e.source)
    (hInverse : ContDiffOn ℝ k (fun z : Param ↦ e.symm ((z.1 : S¹),z.2))
      {z : Param | ((z.1 : S¹),z.2) ∈ e.target}) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ m : ℕ, N₀ ≤ m+3 →
      ∃ (d : OpenPartialHomeomorph Plane (S¹ × ℝ)) (P : PrePolygon m) (g : S¹ → ℝ)
        (K : SimplicialComplex ℝ Plane) (n : ZMod (m+3) → ℕ)
        (p : ∀ i, Fin (n i+1) → ℝ) (c : ZMod (m+3) → ℝ)
        (q : ZMod (m+3) → Plane → ℝ),
        let N := m+3
        let A (i : ZMod N) : ℝ := (i.val : ℝ)/(N : ℝ)
        let B (i : ZMod N) : ℝ := ((i.val+1 : ℕ) : ℝ)/(N : ℝ)
        let L (i : ZMod N) : ℝ →ᵃ[ℝ] Plane := lineMap (P.vertex i) (P.vertex (i+1))
        let u (f : Σ i, Fin (n i)) := L f.1 (p f.1 f.2.castSucc)
        let v (f : Σ i, Fin (n i)) := L f.1 (p f.1 f.2.succ)
        let originalRegion := collarGraphStrip d g
        let region (f : Σ i, Fin (n i)) := periodicCollarChordBandRegion d (u f) (v f)
        let F (f : Σ i, Fin (n i)) := periodicCollarChordBand d (u f) (v f)
        let G (f : Σ i, Fin (n i)) := F f ∘ radialWedgeFlip
        let Δ := standardCoordinateTriangle
        let arc (f : Σ i, Fin (n i)) := π₁ '' Icc (q f.1 (u f)) (q f.1 (v f))
        (d = e ∨ d = reversePeriodicCollarNormal e) ∧
        (∀ i, P.vertex i = d.symm ((A i : S¹),h) ∧ P.vertex (i+1) = d.symm ((B i : S¹),h)) ∧
        Continuous g ∧ (∀ θ, g θ ∈ Ioo (-R) 0) ∧ P.carrier = range (fun θ ↦ d.symm (θ,g θ)) ∧
        (∀ θ : S¹, d.symm (θ,0) ∈ outside P.carrier) ∧
        K.faces.Finite ∧ K.space = closure (inside P.carrier) ∧ frontier K.space = P.carrier ∧
        (∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3) ∧
        originalRegion ∩ K.space = P.carrier ∧
        (∀ i, 0 < n i ∧ StrictMono (p i) ∧ p i 0 = 0 ∧ p i (Fin.last (n i)) = 1 ∧
          Set.range (p i) = {t ∈ I | L i t ∈ K.vertices} ∧
          P.edge i = ⋃ j : Fin (n i), segment ℝ (u ⟨i,j⟩) (v ⟨i,j⟩)) ∧
        (∀ f, ({u f,v f} : Finset Plane) ∈ K.faces) ∧
        (∀ i, let d' := realPeriodicCollar d (c i)
          ContDiffOn ℝ k d' d'.source ∧ ContDiffOn ℝ k d'.symm d'.target ∧
          MapsTo (L i) I d'.source ∧ (∀ t ∈ I, 0 < deriv (fun s ↦ (d' (L i s)).1) t) ∧
          (∀ t ∈ I, (d' (L i t)).2 < 0) ∧
          ∀ t ∈ I, {(d' (L i t)).1} ×ˢ Icc (d' (L i t)).2 0 ⊆ d'.target) ∧
        (∀ i, ContinuousOn (q i ∘ L i) I ∧ StrictMonoOn (q i ∘ L i) I ∧
          q i (P.vertex i) = A i ∧ q i (P.vertex (i+1)) = B i ∧
          ∀ t ∈ I, (q i (L i t) : S¹) = (d (L i t)).1) ∧
        (∀ f, region f = collarGraphStripOver d g (arc f) ∧
          region f ∩ K.space = segment ℝ (u f) (v f)) ∧
        (∀ f, (∀ H ∈ ({F f,G f} : Set (Param → Plane)), ∃ U : Set Param,
          IsOpen U ∧ Δ ⊆ U ∧ ContDiffOn ℝ k H U ∧
          IsClosedEmbedding (fun z : Δ ↦ H z.val) ∧
          ∀ z ∈ Δ, Injective (fderiv ℝ H z)) ∧
          F f '' Δ ∪ G f '' Δ = region f ∧
          F f '' Δ ∩ G f '' Δ = (fun t : ℝ ↦ F f (t,1-t)) '' I ∧
          ∀ t ∈ I, F f (1-t,t) = G f (t,1-t)) ∧
        (⋃ f, F f '' Δ ∪ G f '' Δ) = originalRegion := by
  let rev := reversePeriodicCollarNormal e
  have hk₀ : k ≠ 0 := fun he ↦ by rw [he] at hk; exact (not_le_of_gt zero_lt_one hk).elim
  have hTr : (univ : Set S¹) ×ˢ Ioo (-R) R ⊆ rev.target := reversePeriodicCollarNormal_band e hT
  have hAngleR : ContDiffOn ℝ k (fun y ↦ (AddCircle.homeomorphCircle
      (show (1 : ℝ) ≠ 0 from one_ne_zero) (rev y).1 : ℂ)) rev.source := hAngle
  have hHeightR : ContDiffOn ℝ k (fun y ↦ (rev y).2) rev.source := hHeight.neg
  have hInverseR : ContDiffOn ℝ k (fun z : Param ↦ rev.symm ((z.1 : S¹),z.2))
      {z : Param | ((z.1 : S¹),z.2) ∈ rev.target} := by
    let S (z : Param) : Param := (z.1,-z.2)
    have hS : ContDiff ℝ k S := contDiff_fst.prodMk contDiff_snd.neg
    exact hInverse.comp hS.contDiffOn (fun _ hz ↦ hz)
  let γ (d : OpenPartialHomeomorph Plane (S¹ × ℝ)) (t : ℝ) := d.symm ((t : S¹),h)
  have hhn : h ∈ Ioo (-R) R := ⟨hh.1,hh.2.trans hR⟩
  have hhp : -h ∈ Ioo (-R) R :=
    ⟨(neg_lt_zero.mpr hR).trans (neg_pos.mpr hh.2),by linarith [hh.1]⟩
  obtain ⟨M,hM,hExterior⟩ := exists_oriented_inscribed_polygon_collar_attachment e hR hT hh
    (hAngle.of_le hk) (uniform_level_inherited_smoothness hk e hT hInverse hhn)
    (uniform_level_inherited_smoothness hk e hT hInverse hhp)
  obtain ⟨δ₀,hδ₀,hMesh₀⟩ :=
    exists_uniform_realPeriodicCollar_chord_mesh hk e hR hT hh hAngle hHeight hInverse
  obtain ⟨δ₁,hδ₁,hMesh₁⟩ :=
    exists_uniform_realPeriodicCollar_chord_mesh hk rev hR hTr hh hAngleR hHeightR hInverseR
  let δ := min δ₀ δ₁
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  obtain ⟨M',hM'⟩ := exists_nat_one_div_lt hδ
  refine ⟨max M (M'+3),hM.trans (le_max_left _ _),fun m hm ↦ ?_⟩
  let N := m+3
  have hN : 0 < N := by dsimp [N]; omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hN₁ : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by dsimp [N]; omega)
  have hStep : 1 / (N : ℝ) < δ := by
    have hcmpN : M'+1 ≤ N := by have := (le_max_right M (M'+3)).trans hm; omega
    have hcmp : (M' : ℝ)+1 ≤ (N : ℝ) := by exact_mod_cast hcmpN
    exact (one_div_le_one_div_of_le (by positivity : 0 < (M' : ℝ)+1) hcmp).trans_lt hM'
  obtain ⟨d,P,g,hd,hVertex,hgC,hg,hGraph,hOutside,hAttach⟩ :=
    hExterior m ((le_max_left M (M'+3)).trans hm)
  have hdT : (univ : Set S¹) ×ˢ Ioo (-R) R ⊆ d.target := hd.elim (fun he ↦ he.symm ▸ hT) (fun he ↦ he.symm ▸ hTr)
  obtain ⟨K,hKF,hKS,hKFro,hPure,hOrdered⟩ := exists_inside_simplicial_complex_with_ordered_polygon_chords P
  choose n p hn hp hp₀ hp₁ hpV hEdge hChordCover using hOrdered
  let A (i : ZMod N) : ℝ := (i.val : ℝ)/(N : ℝ)
  let B (i : ZMod N) : ℝ := ((i.val+1 : ℕ) : ℝ)/(N : ℝ)
  let L (i : ZMod N) : ℝ →ᵃ[ℝ] Plane := lineMap (P.vertex i) (P.vertex (i+1))
  have hALt (i : ZMod N) : A i < B i :=
    div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self i.val) hNr
  have hAI (i : ZMod N) : A i ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) hNr.le,(div_le_iff₀ hNr).mpr ?_⟩
    rw [one_mul]
    exact_mod_cast (ZMod.val_lt i).le
  have hBI (i : ZMod N) : B i ∈ Icc (0 : ℝ) 1 := by
    refine ⟨(hAI i).1.trans (hALt i).le,(div_le_iff₀ hNr).mpr ?_⟩
    rw [one_mul]
    exact_mod_cast (ZMod.val_lt i)
  have hWidth (i : ZMod N) : B i - A i = 1/(N : ℝ) := by
    dsimp [A,B]
    rw [Nat.cast_add,Nat.cast_one,← sub_div,add_sub_cancel_left]
  have hBsmall (i : ZMod N) : B i - A i < 1 := by
    rw [hWidth]
    exact (div_lt_iff₀ hNr).mpr (by simpa only [one_mul] using hN₁)
  have hVEnd (i : ZMod N) : P.vertex (i+1) = γ d (B i) := by
    have hval : (i + 1).val = (i.val+1) % N := by
      rw [ZMod.val_add,ZMod.val_one'' (by dsimp [N]; omega)]
    have he := hVertex (i+1)
    change P.vertex (i+1) = γ d (A (i+1)) at he
    rw [he]
    dsimp [A,B]
    rw [hval]
    by_cases hi : i.val+1 < N
    · rw [Nat.mod_eq_of_lt hi]
    · have hnEq : i.val+1 = N := by have := ZMod.val_lt i; omega
      rw [hnEq,Nat.mod_self, Nat.cast_zero,zero_div,div_self hNr.ne']
      change d.symm (((0 : ℝ) : S¹),h) = d.symm (((1 : ℝ) : S¹),h)
      rw [AddCircle.coe_zero,AddCircle.coe_period]
  have hVStart (i : ZMod N) : P.vertex i = γ d (A i) := hVertex i
  have hLongBranch (i : ZMod N) : ∃ c : ℝ,
      let d' := realPeriodicCollar d c
      ContDiffOn ℝ k d' d'.source ∧ ContDiffOn ℝ k d'.symm d'.target ∧
      MapsTo (L i) I d'.source ∧ (∀ t ∈ I, 0 < deriv (fun s ↦ (d' (L i s)).1) t) ∧
      (∀ t ∈ I, (d' (L i t)).2 < 0) ∧
      ∀ t ∈ I, {(d' (L i t)).1} ×ˢ Icc (d' (L i t)).2 0 ⊆ d'.target := by
    have hEq : L i = lineMap (γ d (A i)) (γ d (B i)) := by
      dsimp [L]
      rw [hVStart,hVEnd]
    rw [hEq]
    have hShort : B i-A i < δ := (hWidth i).trans_lt hStep
    rcases hd with rfl | he
    · exact hMesh₀ (A i) (hAI i) (B i) (hBI i) (hALt i) (hShort.trans_le (min_le_left _ _))
    · subst d
      exact hMesh₁ (A i) (hAI i) (B i) (hBI i) (hALt i) (hShort.trans_le (min_le_right _ _))
  choose c hc1 hc2 hcChord hcLong hcHeight hcFiber using hLongBranch
  have hRead (x : ℝ) : (d (γ d x)).1 = (x : S¹) :=
    congrArg Prod.fst (d.right_inv (hdT ⟨mem_univ _,hhn⟩))
  choose q hqC hqM hq₀ hq₁ hqProject using fun i ↦ real_periodic_chord_angular_lift
    d (c i) (P.vertex i) (P.vertex (i+1)) (hcChord i) (hcLong i) (hALt i) (hBsmall i)
      (by rw [hVStart,hRead]) (by rw [hVEnd,hRead])
  let u (f : Σ i, Fin (n i)) := L f.1 (p f.1 f.2.castSucc)
  let v (f : Σ i, Fin (n i)) := L f.1 (p f.1 f.2.succ)
  let region (f : Σ i, Fin (n i)) := periodicCollarChordBandRegion d (u f) (v f)
  let F (f : Σ i, Fin (n i)) := periodicCollarChordBand d (u f) (v f)
  let G (f : Σ i, Fin (n i)) := F f ∘ radialWedgeFlip
  let arc (f : Σ i, Fin (n i)) := π₁ '' Icc (q f.1 (u f)) (q f.1 (v f))
  have hI (i : ZMod N) (j : Fin (n i+1)) : p i j ∈ I :=
    ⟨hp₀ i ▸ (hp i).monotone (Fin.zero_le _),hp₁ i ▸ (hp i).monotone (Fin.le_last _)⟩
  have hCell : I ⊆ ⋃ i, Icc (A i) (B i) := by
    intro t ht
    obtain ⟨i,hi⟩ := unitMesh_interval_cover hN ht
    have hiVal : (ZMod.finEquiv N i).val = i.val := rfl
    exact mem_iUnion.mpr ⟨ZMod.finEquiv N i,by
      simpa only [A,B,hiVal,Nat.cast_add,Nat.cast_one] using hi⟩
  have hOrder (i j : ZMod N) (hne : i ≠ j) : B i ≤ A j ∨ B j ≤ A i := by
    have hv : i.val ≠ j.val := fun he ↦ hne (ZMod.val_injective N he)
    rcases lt_or_gt_of_ne hv with hlt | hgt
    · exact Or.inl (div_le_div_of_nonneg_right (by exact_mod_cast hlt) hNr.le)
    · exact Or.inr (div_le_div_of_nonneg_right (by exact_mod_cast hgt) hNr.le)
  obtain ⟨hAngImg,hBands,_⟩ := collarGraphStrip_over_refined_chords d g hR hdT hg
    P.vertex (fun i ↦ P.vertex (i+1)) A B (fun i ↦ ⟨(hAI i).1,(hBI i).2⟩)
    hCell hOrder q hqProject hqC hqM hq₀ hq₁ n hn p hp hp₀ hp₁
  have hCh (f : Σ i, Fin (n i)) : segment ℝ (u f) (v f) ⊆ P.carrier := by
    intro x hx
    have hi : x ∈ P.edge f.1 := (hChordCover f.1).symm ▸ mem_iUnion.mpr ⟨f.2,hx⟩
    exact mem_iUnion.mpr ⟨f.1,hi⟩
  have hTarget (θ : S¹) : (θ,g θ) ∈ d.target := hdT ⟨mem_univ _,(hg θ).1,(hg θ).2.trans hR⟩
  have hAttachK : collarGraphStrip d g ∩ K.space = P.carrier := by rwa [hKS]
  have hRegEq (f : Σ i, Fin (n i)) : region f = collarGraphStripOver d g (arc f) := by
    have hArc : (Prod.fst ∘ d) '' segment ℝ (u f) (v f) = arc f := hAngImg f
    rw [← hArc]
    exact periodicCollarChordBandRegion_eq_stripOver d g _ _
      (fun t ht ↦ (collarGraphHeight_eq_of_inner_wall d g hTarget
        (hGraph ▸ hCh f (lineMap_mem_segment ℝ _ _ ht))).2)
  have hFaces (f : Σ i, Fin (n i)) :=
    materialChordBand_refined_geometric_data (realPeriodicCollar d (c f.1))
      (P.vertex f.1) (P.vertex (f.1+1)) (hcChord f.1) (hcLong f.1) (hcHeight f.1) (hcFiber f.1)
      (hI f.1 f.2.castSucc) (hI f.1 f.2.succ) (hp f.1 Fin.castSucc_lt_succ)
  have hTwo (f : Σ i, Fin (n i)) := periodicCollarChordBand_two_triangles_of_lift hk₀ d (c f.1)
    (u f) (v f) (hc1 f.1) (hc2 f.1) (hFaces f).1 (hFaces f).2.1
    (hFaces f).2.2.1 (hFaces f).2.2.2
  refine ⟨d,P,g,K,n,p,c,q,hd,fun i ↦ ⟨hVStart i,hVEnd i⟩,hgC,hg,hGraph,hOutside,hKF,hKS,
    hKFro,hPure,hAttachK,fun i ↦ ⟨hn i,hp i,hp₀ i,hp₁ i,hpV i,hChordCover i⟩,
    fun f ↦ hEdge f.1 f.2,fun i ↦ ⟨hc1 i,hc2 i,hcChord i,hcLong i,hcHeight i,hcFiber i⟩,
    fun i ↦ ⟨hqC i,hqM i,hq₀ i,hq₁ i,hqProject i⟩,
    fun f ↦ ⟨hRegEq f,periodicCollarChordBandRegion_inter_core_eq_chord d hR hdT g hg
      hGraph hAttachK _ _ (hCh f)⟩,hTwo,?_⟩
  change (⋃ f, F f '' standardCoordinateTriangle ∪ G f '' standardCoordinateTriangle) = _
  calc
    _ = ⋃ f, region f := iUnion_congr (fun f ↦ (hTwo f).2.1)
    _ = ⋃ f, collarGraphStripOver d g (arc f) := iUnion_congr hRegEq
    _ = _ := hBands

end LeanGeometry.Ilmanen1995
