module

public import LeanGeometry.Ilmanen1995.OrientedPolygonCollarCore
public import LeanGeometry.Ilmanen1995.PeriodicChordBandIncidence
public import LeanGeometry.Ilmanen1995.RefinedCyclicSuccessor
public import LeanGeometry.Ilmanen1995.PeriodicCollarBandOrientation
import all LeanGeometry.Ilmanen1995.PeriodicChordBandBranches
import Mathlib.Tactic.Linarith

/-! # The finite, side-paired collar of the inscribed polygon -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Function Geometry Set Schoenflies Topology
open scoped ContDiff Topology

local notation "Plane" => Schoenflies.Plane
local notation "Param" => ℝ × ℝ
local notation "Circle₁" => AddCircle (1 : ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "Δ" => standardCoordinateTriangle

set_option maxHeartbeats 1200000 in
/-- The true finite collar of the simplicial core has a cyclically
paired family of smooth triangles. The pairing and all intersections
come from the same actual polygon refinement, including its wrap. -/
public theorem exists_side_paired_periodicPolygon_collar
    {k : ℕ∞ω} (hk : 1 ≤ k) (o : Plane ≃L[ℝ] Param)
    (e : OpenPartialHomeomorph Plane (Circle₁ × ℝ)) {R h : ℝ} (hR : 0 < R)
    (hT : (univ : Set Circle₁) ×ˢ Ioo (-R) R ⊆ e.target) (hh : h ∈ Ioo (-R) 0)
    (hAngle : ContDiffOn ℝ k
      (fun y ↦ (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
        (e y).1 : ℂ)) e.source)
    (hHeight : ContDiffOn ℝ k (fun y ↦ (e y).2) e.source)
    (hInverse : ContDiffOn ℝ k (fun z : Param ↦ e.symm ((z.1 : Circle₁),z.2))
      {z : Param | ((z.1 : Circle₁),z.2) ∈ e.target}) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ m : ℕ, N₀ ≤ m+3 →
      ∃ (d : OpenPartialHomeomorph Plane (Circle₁ × ℝ)) (P : PrePolygon m) (g : Circle₁ → ℝ)
        (K : SimplicialComplex ℝ Plane) (n : ZMod (m+3) → ℕ)
        (hn : ∀ i, 0 < n i) (p : ∀ i, Fin (n i+1) → ℝ),
        let ι := Σ i, Fin (n i)
        let L (i : ZMod (m+3)) : ℝ →ᵃ[ℝ] Plane := lineMap (P.vertex i) (P.vertex (i+1))
        let u (f : ι) := L f.1 (p f.1 f.2.castSucc)
        let v (f : ι) := L f.1 (p f.1 f.2.succ)
        let next := polygonRefinedChordSuccessor n hn
        let region (f : ι) := periodicCollarChordBandRegion d (u f) (v f)
        let F (f : ι) := periodicCollarChordBand d (u f) (v f)
        let face (a : ι × Bool) := periodicCollarBandFace d (u a.1) (v a.1) a.2
        let piece (f : ι) (upper : Bool) := face (f,upper) '' Δ
        let side (a : (ι × Bool) × Fin 3) := face a.1 ∘ coordinateTriangleEdge a.2
        let seam (label : ι ⊕ ι) (t : ℝ) := match label with
          | .inl f => F f (1-t,t)
          | .inr f => d.symm ((d (v f)).1,(1-t)*(d (v f)).2)
        let boundary (a : ι × Bool) (t : ℝ) :=
          if a.2 then d.symm ((d (lineMap (u a.1) (v a.1) (1-t))).1,0)
          else lineMap (u a.1) (v a.1) t
        let orientedFace (a : ι × Bool) := orientPeriodicCollarChart o d (face a)
        let orientedSide (a : (ι × Bool) × Fin 3) := orientedFace a.1 ∘ coordinateTriangleEdge a.2
        let orientedPairing := (Equiv.prodCongr (Equiv.refl (ι × Bool))
          (periodicCollarOrientationSidePerm o d)).trans (periodicCollarSidePairing next)
        let parameter := periodicCollarOrientationSideParameter o d
        (d = e ∨ d = reversePeriodicCollarNormal e) ∧
        Continuous g ∧ (∀ θ, g θ ∈ Ioo (-R) 0) ∧
        P.carrier = range (fun θ ↦ d.symm (θ,g θ)) ∧
        K.faces.Finite ∧ K.space = closure (inside P.carrier) ∧ frontier K.space = P.carrier ∧
        (∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3) ∧
        K.space ∩ collarGraphStrip d g = P.carrier ∧
        (∀ i, StrictMono (p i) ∧ p i 0 = 0 ∧ p i (Fin.last (n i)) = 1 ∧
          range (p i) = {t ∈ I | L i t ∈ K.vertices}) ∧
        (∀ f, ({u f,v f} : Finset Plane) ∈ K.faces ∧ v f = u (next f)) ∧
        (∀ a, ∃ U : Set Param, IsOpen U ∧ Δ ⊆ U ∧ ContDiffOn ℝ k (face a) U ∧
          IsClosedEmbedding (fun z : Δ ↦ face a z.val) ∧ ∀ z ∈ Δ, Injective (fderiv ℝ (face a) z)) ∧
        (⋃ f, piece f false ∪ piece f true) = collarGraphStrip d g ∧
        (∀ f, piece f false ∪ piece f true = region f ∧
          piece f false ∩ piece f true = (fun t : ℝ ↦ F f (t,1-t)) '' I) ∧
        (∀ f s, s ∈ K.faces →
          piece f false ∩ convexHull ℝ (s : Set Plane) =
            convexHull ℝ (({u f,v f} ∩ s : Finset Plane) : Set Plane) ∧
          piece f true ∩ convexHull ℝ (s : Set Plane) =
            convexHull ℝ (({v f} ∩ s : Finset Plane) : Set Plane)) ∧
        ((∀ f, region f ∩ region (next f) = periodicCollarNormalFiber d g (d (v f)).1 ∧
          piece f false ∩ piece (next f) false = {v f} ∧
          piece f true ∩ piece (next f) false = periodicCollarNormalFiber d g (d (v f)).1 ∧
          piece f false ∩ piece (next f) true = ∅ ∧
          piece f true ∩ piece (next f) true = {d.symm ((d (v f)).1,0)}) ∧
         ∀ f j, f ≠ j → next f ≠ j → next j ≠ f →
           region f ∩ region j = ∅ ∧ ∀ a b, Disjoint (piece f a) (piece j b)) ∧
        (∀ z : (ι ⊕ ι) × Fin 2, EqOn (side ((periodicCollarSidePairing next).symm (.inl z)))
          (fun t ↦ seam z.1 (if z.2 = 0 then t else 1-t)) I) ∧
        (∀ z : ι × Bool, EqOn (side ((periodicCollarSidePairing next).symm (.inr z))) (boundary z) I) ∧
        (∀ a, orientedFace a '' Δ = face a '' Δ ∧
          (∃ U : Set Param, IsOpen U ∧ Δ ⊆ U ∧ ContDiffOn ℝ k (orientedFace a) U ∧
            IsClosedEmbedding (fun z : Δ ↦ orientedFace a z.val) ∧
            ∀ z ∈ Δ, Injective (fderiv ℝ (orientedFace a) z)) ∧
          ∀ z ∈ Δ, 0 < orientedPlaneJacobian o (orientedFace a) z) ∧
        (∀ z : (ι ⊕ ι) × Fin 2, EqOn (orientedSide (orientedPairing.symm (.inl z)))
          (fun t ↦ seam z.1 (if z.2 = 0 then parameter t else 1-parameter t)) I) ∧
        ∀ z : ι × Bool, EqOn (orientedSide (orientedPairing.symm (.inr z))) (boundary z ∘ parameter) I := by
  obtain ⟨N,hN,hAll⟩ := exists_uniform_oriented_periodicCollar_refined_core hk e hR hT hh
    hAngle hHeight hInverse
  refine ⟨N,hN,fun m hm ↦ ?_⟩
  obtain ⟨d,P,g,K,n,p,c,q,hd,_hVertex,hgC,hNeg,hGraph,_hOutside,hKF,hKS,hFro,hPure,hAttach,
    hFrac,hEdges,hLocal,hLift,_hReg,hFace,hCover⟩ := hAll m hm
  let ι := Σ i, Fin (n i)
  let L (i : ZMod (m+3)) : ℝ →ᵃ[ℝ] Plane := lineMap (P.vertex i) (P.vertex (i+1))
  let u (f : ι) := L f.1 (p f.1 f.2.castSucc)
  let v (f : ι) := L f.1 (p f.1 f.2.succ)
  let hn (i : ZMod (m+3)) : 0 < n i := (hFrac i).1
  have hp (i : ZMod (m+3)) : StrictMono (p i) := (hFrac i).2.1
  have hp₀ (i : ZMod (m+3)) : p i 0 = 0 := (hFrac i).2.2.1
  have hp₁ (i : ZMod (m+3)) : p i (Fin.last (n i)) = 1 := (hFrac i).2.2.2.1
  let next := polygonRefinedChordSuccessor n hn
  obtain ⟨hNext,hCycle⟩ := polygonRefinedChordSuccessor_geometry P.vertex n hn p hp₀ hp₁
  have hdT : (univ : Set Circle₁) ×ˢ Ioo (-R) R ⊆ d.target :=
    hd.elim (fun hEq ↦ hEq.symm ▸ hT)
      (fun hEq ↦ hEq.symm ▸ reversePeriodicCollarNormal_band e hT)
  have hI (i : ZMod (m+3)) (j : Fin (n i+1)) : p i j ∈ I :=
    ⟨hp₀ i ▸ (hp i).monotone (Fin.zero_le _),hp₁ i ▸ (hp i).monotone (Fin.le_last _)⟩
  have hRefined (f : ι) :=
    materialChordBand_refined_geometric_data (realPeriodicCollar d (c f.1))
      (P.vertex f.1) (P.vertex (f.1+1)) (hLocal f.1).2.2.1 (hLocal f.1).2.2.2.1
      (hLocal f.1).2.2.2.2.1 (hLocal f.1).2.2.2.2.2
      (hI f.1 f.2.castSucc) (hI f.1 f.2.succ) (hp f.1 Fin.castSucc_lt_succ)
  have hSource (f : ι) : MapsTo (lineMap (u f) (v f)) I d.source := fun t ht ↦
    ((hRefined f).1 ht).1
  have hInj (f : ι) : InjOn (fun t ↦ (d (lineMap (u f) (v f) t)).1) I :=
    injective_periodicChord_angle_of_lift d (c f.1) _ _ (hRefined f).1 (hRefined f).2.1
  have hdBand (θ : Circle₁) : (θ,g θ) ∈ d.target := hdT ⟨mem_univ _,(hNeg θ).1,(hNeg θ).2.trans hR⟩
  have hGraphRead (f : ι) (t : ℝ) (ht : t ∈ I) :
      (d (lineMap (u f) (v f) t)).2 = g (d (lineMap (u f) (v f) t)).1 := by
    have hc : lineMap (u f) (v f) t ∈ P.edge f.1 :=
      (hFrac f.1).2.2.2.2.2.symm ▸ mem_iUnion.mpr ⟨f.2,lineMap_mem_segment ℝ _ _ ht⟩
    have hP : lineMap (u f) (v f) t ∈ P.carrier := mem_iUnion.mpr ⟨f.1,hc⟩
    exact (collarGraphHeight_eq_of_inner_wall d g hdBand (hGraph ▸ hP)).2
  let start (f : ι) := q f.1 (u f)
  let stop (f : ι) := q f.1 (v f)
  let A (i : ZMod (m+3)) : ℝ := (i.val : ℝ)/(m+3 : ℕ)
  let B (i : ZMod (m+3)) : ℝ := ((i.val+1 : ℕ) : ℝ)/(m+3 : ℕ)
  have hReal : (0 : ℝ) < ((m+3 : ℕ) : ℝ) := by positivity
  have hALe (i : ZMod (m+3)) : 0 ≤ A i := div_nonneg (Nat.cast_nonneg _) hReal.le
  have hBLe (i : ZMod (m+3)) : B i ≤ 1 := by
    dsimp [B]
    apply (div_le_iff₀ hReal).mpr
    rw [one_mul]
    exact_mod_cast ZMod.val_lt i
  have hMono (i : ZMod (m+3)) : StrictMono (fun j : Fin (n i+1) ↦ q i (L i (p i j))) :=
    fun j j' hlt ↦ (hLift i).2.1 (hI i j) (hI i j') (hp i hlt)
  have hBounds (f : ι) : A f.1 ≤ start f ∧ stop f ≤ B f.1 := by
    refine ⟨?_,?_⟩
    · have h := (hMono f.1).monotone (Fin.zero_le f.2.castSucc)
      simpa only [hp₀,lineMap_apply_zero,(hLift f.1).2.2.1,L,A,start,u] using h
    · have h := (hMono f.1).monotone (Fin.le_last f.2.succ)
      simpa only [hp₁,lineMap_apply_one,(hLift f.1).2.2.2.1,L,B,stop,v] using h
  have hRange (f : ι) : 0 ≤ start f ∧ start f < stop f ∧ stop f ≤ 1 :=
    ⟨(hALe f.1).trans (hBounds f).1, hMono f.1 Fin.castSucc_lt_succ,
      (hBounds f).2.trans (hBLe f.1)⟩
  have hOrder (f j : ι) (hne : f ≠ j) : stop f ≤ start j ∨ stop j ≤ start f := by
    rcases f with ⟨i,f⟩
    rcases j with ⟨j,k'⟩
    by_cases he : i = j
    · subst j
      have hf : f ≠ k' := fun h ↦ hne (congrArg (Sigma.mk i) h)
      rcases lt_or_gt_of_ne hf with hl | hr
      · exact Or.inl ((hMono i).monotone (show f.succ ≤ k'.castSucc from hl))
      · exact Or.inr ((hMono i).monotone (show k'.succ ≤ f.castSucc from hr))
    · have hv : i.val ≠ j.val := fun h ↦ he (ZMod.val_injective _ h)
      have hBelow {i j : ZMod (m+3)} (h : i.val < j.val) : B i ≤ A j :=
        div_le_div_of_nonneg_right (by exact_mod_cast h) hReal.le
      rcases lt_or_gt_of_ne hv with hl | hr
      · exact Or.inl ((hBounds ⟨i,f⟩).2.trans ((hBelow hl).trans (hBounds ⟨j,k'⟩).1))
      · exact Or.inr ((hBounds ⟨j,k'⟩).2.trans ((hBelow hr).trans (hBounds ⟨i,f⟩).1))
  have hEnd (f : ι) : (d (u f)).1 = (start f : Circle₁) ∧ (d (v f)).1 = (stop f : Circle₁) :=
    ⟨((hLift f.1).2.2.2.2 _ (hI f.1 f.2.castSucc)).symm,
      ((hLift f.1).2.2.2.2 _ (hI f.1 f.2.succ)).symm⟩
  have hArcs (f : ι) : (Prod.fst ∘ d) '' segment ℝ (u f) (v f) =
      ((↑) : ℝ → Circle₁) '' Icc (start f) (stop f) :=
    angular_image_of_refined_collar_chord d (P.vertex f.1) (P.vertex (f.1+1)) (q f.1)
      (hLift f.1).2.2.2.2 (hLift f.1).1 (hLift f.1).2.1.monotoneOn
      (hI f.1 f.2.castSucc) (hI f.1 f.2.succ) (hp f.1 Fin.castSucc_lt_succ).le
  have hk₀ : k ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hk)
  have hZero (θ : Circle₁) : (θ,0) ∈ d.target := hdT ⟨mem_univ _,neg_lt_zero.mpr hR,hR⟩
  let angle (d : OpenPartialHomeomorph Plane (Circle₁ × ℝ)) :=
    fun y ↦ (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero) (d y).1 : ℂ)
  have hAngleD : ContDiffOn ℝ 1 (angle d) d.source := by
    rcases hd with he | hr
    · rw [he]
      exact hAngle.of_le hk
    · rw [hr]
      exact hAngle.of_le hk
  have hHeightD : ContDiffOn ℝ 1 (fun y ↦ (d y).2) d.source := by
    rcases hd with he | hr
    · rw [he]
      exact hHeight.of_le hk
    · rw [hr]
      exact (hHeight.of_le hk).neg
  let inv (d : OpenPartialHomeomorph Plane (Circle₁ × ℝ)) := fun z : Param ↦
    d.symm ((z.1 : Circle₁),z.2)
  have hInverseD : ContDiffOn ℝ 1 (inv d) {z : Param | ((z.1 : Circle₁),z.2) ∈ d.target} := by
    rcases hd with he | hr
    · rw [he]
      exact hInverse.of_le hk
    · rw [hr]
      let S (z : Param) : Param := (z.1,-z.2)
      have hS : ContDiff ℝ 1 S := contDiff_fst.prodMk contDiff_snd.neg
      exact (hInverse.of_le hk).comp hS.contDiffOn (fun _ hz ↦ hz)
  have hReadout := periodicCollarSidePairing_readout d u v next hNext hSource
  refine ⟨d,P,g,K,n,hn,p,hd,hgC,hNeg,hGraph,hKF,hKS,hFro,hPure,inter_comm _ _ ▸ hAttach,
    fun i ↦ ⟨hp i,hp₀ i,hp₁ i,(hFrac i).2.2.2.2.1⟩,fun f ↦ ⟨hEdges f,hNext f⟩,
    ?_,?_,?_,?_,?_,hReadout.1,hReadout.2,?_,?_,?_⟩
  · rintro ⟨f,_|_⟩
    · exact (hFace f).1 _ (Or.inl rfl)
    · exact (hFace f).1 _ (Or.inr rfl)
  · exact hCover
  · exact fun f ↦ ⟨(hFace f).2.1,(hFace f).2.2.1⟩
  · intro f s hs
    have hCore : K.space ∩ collarGraphStrip d g = range (fun θ ↦ d.symm (θ,g θ)) := by
      rw [inter_comm,hAttach,hGraph]
    exact periodicChordTriangles_inter_coreSimplex d g hR hdT hNeg
      (u f) (v f) (hSource f) (hGraphRead f) K (hEdges f) hCore s hs
  · exact periodicCollarBandFamily_intersections d g hR hdT hNeg u v next
      hNext hCycle hSource hGraphRead hInj start stop hRange hOrder hEnd hArcs
  · rintro ⟨f,upper⟩
    have hMem : periodicCollarBandFace d (u f) (v f) upper ∈
        ({periodicCollarChordBand d (u f) (v f),
          periodicCollarChordBand d (u f) (v f) ∘ radialWedgeFlip} : Set (Param → Plane)) := by
      cases upper
      · exact Or.inl rfl
      · exact Or.inr rfl
    exact ⟨orientPeriodicCollarChart_image_triangle o d _,
      orientPeriodicCollarChart_preserves_triangle_chart o d hk₀ ((hFace f).1 _ hMem),
      oriented_periodicCollarChordBand_two_triangles_positive o d hZero
        hAngleD hHeightD hInverseD (c f.1) (u f) (v f) (hRefined f).1 (hRefined f).2.1
        (hRefined f).2.2.1 (hRefined f).2.2.2 _ hMem⟩
  · intro z t ht
    let old := (periodicCollarSidePairing next).symm (Sum.inl z)
    let time := periodicCollarOrientationSideParameter o d t
    change orientPeriodicCollarChart o d
      (periodicCollarBandFace d (u old.1.1) (v old.1.1) old.1.2)
      (coordinateTriangleEdge ((periodicCollarOrientationSidePerm o d).symm old.2) t) = _
    rw [orientPeriodicCollarChart_side_readout,Equiv.apply_symm_apply]
    have hTime : time ∈ I := by
      dsimp only [time,periodicCollarOrientationSideParameter]
      split
      · exact ht
      · exact ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
    exact hReadout.1 z hTime
  · intro z t ht
    let old := (periodicCollarSidePairing next).symm (Sum.inr z)
    let time := periodicCollarOrientationSideParameter o d t
    change orientPeriodicCollarChart o d
      (periodicCollarBandFace d (u old.1.1) (v old.1.1) old.1.2)
      (coordinateTriangleEdge ((periodicCollarOrientationSidePerm o d).symm old.2) t) = _
    rw [orientPeriodicCollarChart_side_readout,Equiv.apply_symm_apply]
    have hTime : time ∈ I := by
      dsimp only [time,periodicCollarOrientationSideParameter]
      split
      · exact ht
      · exact ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
    exact hReadout.2 z hTime

end LeanGeometry.Ilmanen1995
