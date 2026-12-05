module

public import LeanGeometry.Ilmanen1995.CartesianCollarCoreSeam
import all LeanGeometry.Ilmanen1995.PeriodicChordBandBranches

/-! # A single family of actual, oriented core and collar triangle sides -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Function Geometry Set
open scoped ContDiff

local notation "Plane" => Schoenflies.Plane
local notation "Param" => ℝ × ℝ
local notation "Circle₁" => AddCircle (1 : ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "Δ" => standardCoordinateTriangle

/-- Use the native positive order on the core and the common collar
orientation on each band, all in a single Cartesian material plane. -/
@[expose] public noncomputable def cartesianMeshCollarFace {Chord : Type*}
    (o : Plane ≃L[ℝ] Param) (d : OpenPartialHomeomorph Plane (Circle₁ × ℝ))
    (J : SimplicialComplex ℝ Param) (u v : Chord → Plane) :
    PlanarMeshFace J ⊕ (Chord × Bool) → Param → Param
  | .inl f => planarMeshTriangle (fun i ↦ (planarMeshPositiveVertices J f i).val)
  | .inr (f,b) => o ∘ orientPeriodicCollarChart o d (periodicCollarBandFace d (u f) (v f) b)

private def meshCollarRelabelSides {T Chord : Type*} (σ : Equiv.Perm (Fin 3)) :
    (T ⊕ (Chord × Bool)) × Fin 3 ≃ (T ⊕ (Chord × Bool)) × Fin 3 :=
  let e := Equiv.sumProdDistrib T (Chord × Bool) (Fin 3)
  e.trans ((Equiv.sumCongr (Equiv.refl (T × Fin 3)) (Equiv.prodCongr (Equiv.refl _) σ)).trans e.symm)

private theorem meshCollarPairing_collar_readout
    {Core IE BE Chord : Type*}
    (core : (Core × Fin 3) ≃ ((IE × Fin 2) ⊕ BE)) (refined : Chord ≃ BE)
    (next : Equiv.Perm Chord) (a : Chord ⊕ Chord) (k : Fin 2) :
    let b := (periodicCollarSidePairing next).symm (.inl (a,k))
    (meshCollarSidePairing core refined next).symm (.inl (.inr (.inl a),k)) =
      (.inr b.1,b.2) := by
  rfl

/-- The positive core triangles and the actual positive collar
triangles have paired sides with exactly reversed parameters in
Cartesian material coordinates. The external sides are exactly
the upper collar arcs, with their prescribed common orientation. -/
public theorem exists_positive_refined_meshCollarSidePairing
    {m : ℕ} (o : Plane ≃L[ℝ] Param) (d : OpenPartialHomeomorph Plane (Circle₁ × ℝ))
    (g : Circle₁ → ℝ) {R : ℝ} (hR : 0 < R)
    (hTarget : (univ : Set Circle₁) ×ˢ Ioo (-R) R ⊆ d.target)
    (hNeg : ∀ θ, g θ ∈ Ioo (-R) 0)
    (hAngle : ContDiffOn ℝ 1
      (fun x ↦ (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero) (d x).1 : ℂ))
      d.source)
    (hHeight : ContDiffOn ℝ 1 (fun x ↦ (d x).2) d.source)
    (hInverse : ContDiffOn ℝ 1 (fun z : Param ↦ d.symm ((z.1 : Circle₁),z.2))
      {z : Param | ((z.1 : Circle₁),z.2) ∈ d.target})
    (P : Schoenflies.PrePolygon m) (K : SimplicialComplex ℝ Plane)
    [DecidableEq Plane] [DecidableEq Param]
    (hFin : K.faces.Finite) (hPure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3)
    (hFrontier : frontier K.space = P.carrier)
    (hCore : K.space ∩ collarGraphStrip d g = range (fun θ ↦ d.symm (θ,g θ)))
    (n : ZMod (m+3) → ℕ) (hn : ∀ i, 0 < n i) (p : ∀ i, Fin (n i+1) → ℝ)
    (hp : ∀ i, StrictMono (p i)) (hp₀ : ∀ i, p i 0 = 0) (hp₁ : ∀ i, p i (Fin.last (n i)) = 1)
    (hEdge : ∀ (i : ZMod (m+3)) (j : Fin (n i)),
      ({lineMap (P.vertex i) (P.vertex (i+1)) (p i j.castSucc),
        lineMap (P.vertex i) (P.vertex (i+1)) (p i j.succ)} : Finset Plane) ∈ K.faces)
    (hCover : ∀ i, P.edge i = ⋃ j : Fin (n i),
      segment ℝ (lineMap (P.vertex i) (P.vertex (i+1)) (p i j.castSucc))
        (lineMap (P.vertex i) (P.vertex (i+1)) (p i j.succ))) :
    let Chord := Σ i : ZMod (m+3), Fin (n i)
    let u (f : Chord) := lineMap (P.vertex f.1) (P.vertex (f.1+1)) (p f.1 f.2.castSucc)
    let v (f : Chord) := lineMap (P.vertex f.1) (P.vertex (f.1+1)) (p f.1 f.2.succ)
    let J := transportMeshToCartesian o K
    let T := PlanarMeshFace J ⊕ (Chord × Bool)
    let EI := MeshInteriorEdge J ⊕ ((Chord ⊕ Chord) ⊕ Chord)
    let chart := cartesianMeshCollarFace o d J u v
    let edge (s : T × Fin 3) := chart s.1 ∘ coordinateTriangleEdge s.2
    (∀ f : Chord, ∃ a : ℝ,
      MapsTo (lineMap (u f) (v f)) I (realPeriodicCollar d a).source ∧
      (∀ t ∈ I, 0 < deriv (fun w ↦ (realPeriodicCollar d a (lineMap (u f) (v f) w)).1) t) ∧
      (∀ t ∈ I, (realPeriodicCollar d a (lineMap (u f) (v f) t)).2 < 0) ∧
      (∀ t ∈ I, {(realPeriodicCollar d a (lineMap (u f) (v f) t)).1} ×ˢ
        Icc (realPeriodicCollar d a (lineMap (u f) (v f) t)).2 0 ⊆ (realPeriodicCollar d a).target) ∧
      (∀ t ∈ I, (d (lineMap (u f) (v f) t)).2 = g (d (lineMap (u f) (v f) t)).1)) →
    Finite T ∧ Finite EI ∧
      ∃ sides : (T × Fin 3) ≃ ((EI × Fin 2) ⊕ Chord),
        (∀ a : EI, EqOn (edge (sides.symm (.inl (a,1))))
          (fun t ↦ edge (sides.symm (.inl (a,0))) (1-t)) I) ∧
        ∀ f, sides.symm (.inr f) = (.inr (f,true),(periodicCollarOrientationSidePerm o d).symm 0) := by
  intro Chord u v J T EI chart edge hLifts
  obtain ⟨β,hβ,-⟩ := exists_refined_polygon_boundary_edge_equiv P K hFrontier n p hp hp₀ hp₁ hEdge hCover
  obtain ⟨hJFin,hJPure,γ,hγ⟩ := transportMeshToCartesian_frontier_data o K hFin hPure
  let : Finite J.faces := hJFin
  let refined := β.trans γ
  obtain ⟨core,hCoreI,hCoreB⟩ := exists_planarMeshCoreSidePairing J hJPure
  let next := polygonRefinedChordSuccessor n hn
  let rawPair := meshCollarSidePairing core refined next
  let σ := periodicCollarOrientationSidePerm o d
  let sides := (meshCollarRelabelSides (T := PlanarMeshFace J) (Chord := Chord) σ).trans rawPair
  have hNext : ∀ f, v f = u (next f) :=
    (polygonRefinedChordSuccessor_geometry P.vertex n hn p hp₀ hp₁).1
  have hSources (f : Chord) : MapsTo (lineMap (u f) (v f)) I d.source := by
    obtain ⟨a,hChord,-⟩ := hLifts f
    exact fun t ht ↦ (hChord ht).1
  have hRaw := (periodicCollarSidePairing_readout d u v next hNext hSources).1
  have hFaces : Finite (PlanarMeshFace J) := Finite.of_injective
    (fun s : PlanarMeshFace J ↦ (⟨s.val,s.property.1⟩ : J.faces))
    (fun _ _ he ↦ Subtype.ext (congrArg (fun z : J.faces ↦ z.val) he))
  have hInterior : Finite (MeshInteriorEdge J) := Finite.of_injective
    (fun s : MeshInteriorEdge J ↦ (⟨s.val,s.property.1⟩ : J.faces))
    (fun _ _ he ↦ Subtype.ext (congrArg (fun z : J.faces ↦ z.val) he))
  let : Finite (PlanarMeshFace J) := hFaces
  let : Finite (MeshInteriorEdge J) := hInterior
  refine ⟨inferInstance,inferInstance,sides,?_,?_⟩
  · rintro (i|a|f)
    · intro t _
      change planarMeshSidePath J (core.symm (.inl (i,1))) t =
        planarMeshSidePath J (core.symm (.inl (i,0))) (1-t)
      have h := planarMeshCoreSidePairing_paths_reverse J core hCoreI i (1-t)
      simpa only [sub_sub_cancel] using h.symm
    · let cd (k : Fin 2) := (periodicCollarSidePairing next).symm (.inl (a,k))
      let B (k : Fin 2) := periodicCollarBandFace d (u (cd k).1.1) (v (cd k).1.1) (cd k).1.2
      have hRawReversal : ∀ t ∈ I, B 1 (coordinateTriangleEdge (cd 1).2 t) =
          B 0 (coordinateTriangleEdge (cd 0).2 (1-t)) := by
        intro t ht
        have h1 := hRaw (a,1) ht
        have h0 := hRaw (a,0) (show 1-t ∈ I from ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩)
        simpa only [B,cd,Function.comp_apply] using h1.trans h0.symm
      intro t ht
      have h0 := meshCollarPairing_collar_readout core refined next a 0
      have h1 := meshCollarPairing_collar_readout core refined next a 1
      change chart (((meshCollarRelabelSides σ).symm (rawPair.symm (.inl (.inr (.inl a),1)))).1)
          (coordinateTriangleEdge (((meshCollarRelabelSides σ).symm
            (rawPair.symm (.inl (.inr (.inl a),1)))).2) t) =
        chart (((meshCollarRelabelSides σ).symm (rawPair.symm (.inl (.inr (.inl a),0)))).1)
          (coordinateTriangleEdge (((meshCollarRelabelSides σ).symm
            (rawPair.symm (.inl (.inr (.inl a),0)))).2) (1-t))
      rw [h0,h1]
      exact congrArg o (orientPeriodicCollarChart_preserves_reverse_paired_side
        o d hRawReversal t ht)
    · let s := core.symm (.inr (refined f))
      have hEnds : planarMeshSideEndpoints J s = {o (u f),o (v f)} := by
        rw [hCoreB]
        change (γ (β f)).val = _
        rw [hγ,hβ]
        simp [u,v]
      obtain ⟨a,hChord,hLong,hDepth,hFiber,hGraph⟩ := hLifts f
      exact cartesianPeriodicCollar_core_side_reverse o d g hR hTarget hNeg hAngle hHeight
        hInverse a (u f) (v f) hChord hLong hDepth hFiber hGraph K hCore s hEnds
  · intro f
    rfl

end LeanGeometry.Ilmanen1995
