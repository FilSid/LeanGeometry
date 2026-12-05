module

public import LeanGeometry.Ilmanen1995.RegularBallCommonChordNodes
public import LeanGeometry.Ilmanen1995.NativeMarkedSubchordTriangles
public import LeanGeometry.Ilmanen1995.MaterialSubchordSides
import Mathlib.Tactic.Linarith

/-! # Actual panel triangles from the common physical subdivision -/

namespace LeanGeometry.Ilmanen1995.RegularBallSharedChordData

open AffineMap Function Set Topology
open scoped ContDiff unitInterval

local notation "Plane" => ℝ × ℝ
local notation "Δ" => standardCoordinateTriangle
local notation "J" => Icc (0 : ℝ) 1

variable {M E : Type*} [TopologicalSpace M] {U : Set M} {F : MaterialFaceSlitFamily U}
  {k : ℕ} {path : E → I → M} (d : RegularBallSharedChordData F k path)

local notation "Visits" => (Σ f, Fin (d.length f) × Fin k)
/-- The physical subedge shared by every occurrence over the same
ordered physical parameter interval. -/
public abbrev physicalKey (v : Visits) : E × Fin k :=
  physicalRefinedEdge (d.dart v.1 v.2.1) v.2.2

/-- Whether the material visit reads its edge backwards. -/
@[expose] public def shoreReversed (v : Visits) : Bool := (d.dart v.1 v.2.1).2

/-- Read the true outer projection of a refined panel in its local
increasing phase. -/
@[expose] public noncomputable def outerChild (v : Visits)
    (j : Fin (d.nodes.count (d.physicalKey v))) (t : I) : M :=
  let arc := (d.C v.1).chord v.2.1 v.2.2
  let l := arc.q (d.nodes.inner v j.castSucc).val
  let r := arc.q (d.nodes.inner v j.succ).val
  ((d.C v.1).track.annulus (materialVisitPhase v.2.1 (lineMap l r t.val),0)).project.val

/-- Express a physical subedge simultaneously in the local coordinates
of any of its visits. Reversed visits have both the reversed child
index and the reflected parameter in this formula. -/
public theorem outerChild_canonical (v : Visits) (j : Fin (d.nodes.count (d.physicalKey v))) (t : I) :
    d.outerChild v (if d.shoreReversed v then j.rev else j) (shoreParameter (d.shoreReversed v) t) =
      path (d.physicalKey v).1 (refinedUnitEdgeParameter (d.physicalKey v).2
        (unitAffine (d.nodes.physical (d.physicalKey v) j.castSucc)
          (d.nodes.physical (d.physicalKey v) j.succ) t)) := by
  let b := d.shoreReversed v
  let i : Fin (d.nodes.count (d.physicalKey v)) := if b then j.rev else j
  let i' : Fin (d.nodes.count (d.physicalKey v)) := if b then i.rev else i
  have h := d.outer_child_readout v i (shoreParameter b t)
  change d.outerChild v i (shoreParameter b t) =
    path (d.physicalKey v).1 (refinedUnitEdgeParameter (d.physicalKey v).2
      (unitAffine (d.nodes.physical (d.physicalKey v) i'.castSucc)
        (d.nodes.physical (d.physicalKey v) i'.succ) (shoreParameter b (shoreParameter b t)))) at h
  have hIdx : i' = j := by
    dsimp only [i',i]
    cases b <;> simp
  rw [hIdx,shoreParameter_involutive b t] at h
  exact h

/-- The actual two visit paths coincide at every physical affine
parameter. In the opposite-orientation case this identifies the
reversed child and reflected local parameter on the other shore. -/
public theorem outerChild_opposite (v w : Visits) (hKey : d.physicalKey v = d.physicalKey w)
    (hOpp : d.shoreReversed w = !d.shoreReversed v) (j : Fin (d.nodes.count (d.physicalKey v))) (t : I) :
    let j' := Fin.cast (congrArg d.nodes.count hKey) j.rev
    d.outerChild v j t = d.outerChild w j' (unitInterval.symm t) := by
  intro j'
  let idx := if d.shoreReversed v then j.rev else j
  let t₀ := shoreParameter (d.shoreReversed v) t
  let idx' := Fin.cast (congrArg d.nodes.count hKey) idx
  have hV := d.outerChild_canonical v idx t₀
  have hW := d.outerChild_canonical w idx' t₀
  let hFace (e : E × Fin k) (s : Fin (d.nodes.count e)) :=
    path e.1 (refinedUnitEdgeParameter e.2
      (unitAffine (d.nodes.physical e s.castSucc) (d.nodes.physical e s.succ) t₀))
  have hCanonical : hFace (d.physicalKey v) idx = hFace (d.physicalKey w) idx' :=
    Eq.recOn hKey (motive := fun e he ↦
      hFace (d.physicalKey v) idx = hFace e (Fin.cast (congrArg d.nodes.count he) idx)) rfl
  have hRankV : (if d.shoreReversed v then idx.rev else idx) = j := by cases hb : d.shoreReversed v <;> simp [hb,idx]
  have hRankW : (if d.shoreReversed w then idx'.rev else idx') = j' := by
    cases hv : d.shoreReversed v <;> simp [hOpp,hv,idx,idx',j',← Fin.cast_rev]
  have hTimeW : shoreParameter (d.shoreReversed w) t₀ = unitInterval.symm t := by
    cases hv : d.shoreReversed v <;> simp [hOpp,hv,t₀,shoreParameter]
  rw [hRankV,show shoreParameter (d.shoreReversed v) t₀ = t from shoreParameter_involutive _ _] at hV
  rw [hRankW,hTimeW] at hW
  exact hV.trans (hCanonical.trans hW.symm)

/-- Each final child of a selected physical chord has two actual
nondegenerate (C^2) triangle charts. Both its straight inner edge
and its affine outer phase use the final shared-node endpoints. -/
public theorem exists_refinedPanel_triangles [T2Space M] (v : Visits)
    (j : Fin (d.nodes.count (d.physicalKey v))) :
    let track := (d.C v.1).track
    let arc := (d.C v.1).chord v.2.1 v.2.2
    let P := track.P v.2.1
    let l := (v.2.2.val : ℝ)/(k : ℝ)
    let r := ((v.2.2.val : ℝ)+1)/(k : ℝ)
    let s := track.η*(track.a-track.h)
    let c := lineMap (P (l,s)) (P (r,s))
    let a := (d.nodes.inner v j.castSucc).val
    let b := (d.nodes.inner v j.succ).val
    let Z : Set Plane := {w | ∃ t ∈ Icc a b, w.1 = arc.q t ∧ w.2 ∈ Icc 0 (arc.depth t)}
    ∃ K : Plane → Plane,
      let H := P ∘ K
      let G := H ∘ radialWedgeFlip
      let charts : Fin 2 → Plane → ℂ := ![H,G]
      (∀ u, ∃ V : Set Plane, IsOpen V ∧ Δ ⊆ V ∧ ContDiffOn ℝ 2 (charts u) V ∧
        IsClosedEmbedding (fun z : Δ ↦ charts u z.val) ∧
        ∀ z ∈ Δ, Injective (fderiv ℝ (charts u) z)) ∧
      H '' Δ ∪ G '' Δ = P '' Z ∧
      H '' Δ ∩ G '' Δ = (fun t : ℝ ↦ H (t,1-t)) '' J ∧
      (∀ t : ℝ, H (1-t,t) = G (t,1-t)) ∧
      (∀ t ∈ J, H (t,0) = lineMap (c a) (c b) t ∧
        G (t,0) = P (lineMap (arc.q a) (arc.q b) (1-t),0)) ∧
      (∀ t : ℝ, H (0,t) = P (arc.q a,(1-t)*arc.depth a) ∧ G (0,t) = P (arc.q b,t*arc.depth b)) ∧
      ∃ L : Fin 2 → Δ → MaterialCutOpen (F.finalFace v.1),
        (∀ u, IsClosedEmbedding (L u)) ∧
        (⋃ u, range (L u)) = materialAnnulusOver track.annulus
          (materialVisitPhase v.2.1 '' Icc (arc.q a) (arc.q b)) ∧
        (∀ u z, F.chart v.1 (L u z).project.val = charts u z.val) ∧
        (∀ u w z z', L u z = L w z' ↔ charts u z.val = charts w z'.val) ∧
        (∀ u z t, t ∈ Icc a b → ∀ s : I,
          charts u z.val = P (arc.q t,s.val*arc.depth t) ↔
            L u z = track.annulus (materialVisitPhase v.2.1 (arc.q t),s)) ∧
        ∀ t : I,
          L 0 (closedCoordinateTriangleSide 0 t) =
            track.annulus (materialVisitPhase v.2.1 (arc.q (lineMap a b t.val)),1) ∧
          (L 1 (closedCoordinateTriangleSide 0 t)).project.val =
            d.outerChild v j (unitInterval.symm t) ∧
          L 0 (closedCoordinateTriangleSide 2 t) =
            track.annulus (materialVisitPhase v.2.1 (arc.q a),t) ∧
          L 1 (closedCoordinateTriangleSide 2 t) =
            track.annulus (materialVisitPhase v.2.1 (arc.q b),unitInterval.symm t) ∧
          L 0 (closedCoordinateTriangleSide 1 t) =
            L 1 (closedCoordinateTriangleSide 1 (unitInterval.symm t)) := by
  intro track arc P l r s c a b Z
  have ha : a ∈ J := (d.nodes.inner v j.castSucc).property
  have hb : b ∈ J := (d.nodes.inner v j.succ).property
  have hab : a < b := d.nodes.inner_increasing v (Fin.castSucc_lt_succ (i := j))
  have hSub : Icc a b ⊆ J := Icc_subset_Icc ha.1 hb.2
  have hInj : InjOn P Z := by
    apply (d.forward_inj v.1 v.2.1 v.2.2).mono
    rintro ⟨x,y⟩ ⟨t,ht,he,hd⟩
    change x = arc.q t at he
    subst x
    have hv := arc.chord_read t (hSub ht)
    exact ⟨hv.1,⟨hd.1,hd.2.trans_eq hv.2.2.2.2⟩⟩
  obtain ⟨K,hAll,hUnion,hInter,hDiag,hEdges,hVert,L,hEmbed,hCover,hProj,hEq,hDepth⟩ :=
    track.exists_smoothLifted_markedSubchord_twoTriangles d.fineness (d.readout_native v.1)
      v.2.1 v.2.2 arc ha hb hab hInj
  let H := P ∘ K
  let G := H ∘ radialWedgeFlip
  let charts : Fin 2 → Plane → ℂ := ![H,G]
  have hC : ContinuousOn arc.q (Icc a b) :=
    fun t ht ↦ (arc.regular t (hSub ht)).1.continuousAt.continuousWithinAt
  have hMono : MonotoneOn arc.q (Icc a b) :=
    (strictMonoOn_of_deriv_pos (convex_Icc a b) hC
      (fun t ht ↦ (arc.regular t (hSub (interior_subset ht))).2.2)).monotoneOn
  have hSides :=
    materialSubchord_triangleSides_readout track.annulus (materialVisitPhase v.2.1)
      hab.le hC hMono P c (fun t ht ↦ (arc.chord_read t (hSub ht)).2.2.2.1)
      charts L hEq hDepth hDiag hEdges hVert
  refine ⟨K,hAll,hUnion,hInter,hDiag,hEdges,hVert,L,hEmbed,hCover,hProj,hEq,hDepth,?_⟩
  intro t
  obtain ⟨h0,h1,h2,h3,h4⟩ := hSides t
  exact ⟨h0,congrArg (fun x : MaterialCutOpen (F.finalFace v.1) ↦ x.project.val) h1,h2,h3,h4⟩

end LeanGeometry.Ilmanen1995.RegularBallSharedChordData
