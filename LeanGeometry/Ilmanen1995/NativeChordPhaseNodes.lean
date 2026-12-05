module

public import LeanGeometry.Ilmanen1995.ActualPolygonChordTracks
public import LeanGeometry.Ilmanen1995.SynchronizedChordNodes
public import LeanGeometry.Ilmanen1995.PolygonChordRefinement
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Read the vertices of a real polygonal core in the chord's own phase -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Function Set Schoenflies
open scoped ContDiff unitInterval

local notation "S¹" => AddCircle (1 : ℝ)
local notation "Q" => Schoenflies.Plane
local notation "Plane" => ℝ × ℝ

/-- A continuous ordered real phase of the closed unit interval with
the two fixed endpoints gives a literal order isomorphism. -/
public theorem exists_unitPhaseOrderIso {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc 0 1)) (hm : StrictMonoOn f (Icc 0 1))
    (h0 : f 0 = 0) (h1 : f 1 = 1) :
    ∃ e : I ≃o I, ∀ t : I, (e t).val = f t.val := by
  have hF : MapsTo f (Icc 0 1) (Icc 0 1) := by
    intro t ht
    rw [← h0,← h1]
    exact ⟨hm.monotoneOn ⟨le_rfl,zero_le_one⟩ ht ht.1,
      hm.monotoneOn ht ⟨zero_le_one,le_rfl⟩ ht.2⟩
  let g (t : I) : I := ⟨f t.val,hF t.property⟩
  have hg : StrictMono g := fun x y hxy ↦ hm x.property y.property hxy
  have hSurj : Surjective g := by
    intro y
    obtain ⟨x,hx,hy⟩ : y.val ∈ f '' Icc (0 : ℝ) 1 := by
      refine intermediate_value_Icc zero_le_one hc ?_
      simpa only [h0,h1] using y.property
    exact ⟨⟨x,hx⟩,Subtype.ext hy⟩
  exact ⟨hg.orderIsoOfSurjective g hSurj,fun _ ↦ rfl⟩

/-- The next native vertex is the next uniform sample, including the
last chord which ends at the first cyclic vertex. -/
public theorem PiecewiseCollarPolygon.vertex_succ_sample
    {e : OpenPartialHomeomorph Q (S¹ × ℝ)} {R h : ℝ} {m : ℕ}
    (mesh : PiecewiseCollarPolygon e R h m) (i : Fin (m+3)) :
    mesh.polygon.vertex (ZMod.finEquiv (m+3) i+1) =
      e.symm (((((i.val+1 : ℕ) : ℝ) / ((m+3 : ℕ) : ℝ) : ℝ) : S¹),h) := by
  rw [← map_one (ZMod.finEquiv (m+3)),← map_add,mesh.vertex_eq]
  rw [Fin.val_add,show (1 : Fin (m+3)).val = 1 from by simp]
  by_cases he : i.val + 1 < m+3
  · rw [Nat.mod_eq_of_lt he]
  · have hEdge : i.val+1 = m+3 := (Nat.succ_le_of_lt i.isLt).antisymm (le_of_not_gt he)
    have hn : (((m+3 : ℕ) : ℝ)) ≠ 0 := by positivity
    rw [hEdge,Nat.mod_self,Nat.cast_zero,zero_div,div_self hn,AddCircle.coe_zero,AddCircle.coe_period]

/-- Cyclic polygon index of a piece of an original physical visit. -/
@[expose] public def nativeChordIndex {m n k : ℕ} (hSize : m+3 = n*k)
    (i : Fin n) (j : Fin k) : ZMod (m+3) :=
  ZMod.finEquiv (m+3) (Fin.cast hSize.symm (finProdFinEquiv (i,j)))

/-- Use the same sampled signed height for two actual descriptions of
a chord. The material forward chart and the planar mesh have the same
affine parameters along its entire stored chord. -/
public theorem PiecewiseCollarPolygon.nativeChord_eq_polygonChord
    {n k m : ℕ} {a η R h : ℝ}
    {e : OpenPartialHomeomorph Q (S¹ × ℝ)} (mesh : PiecewiseCollarPolygon e R h m)
    (hSize : m+3 = n*k) (hη : η ≠ 0)
    (hTarget : e.target = (univ : Set S¹) ×ˢ Ioo (a-1) a)
    (hSample : h ∈ Ioo (a-1) a) (P : Fin n → Plane → ℂ)
    (hTrack : ∀ i (x s : ℝ), x ∈ Icc 0 1 → (materialVisitPhase i x,a-s/η) ∈ e.target →
      complexToSchoenfliesPlane (P i (x,s)) = e.symm (materialVisitPhase i x,a-s/η))
    (i : Fin n) (j : Fin k) (t : ℝ) :
    let s := η*(a-h)
    let l := (j.val : ℝ)/(k : ℝ)
    let r := ((j.val : ℝ)+1)/(k : ℝ)
    let d := nativeChordIndex hSize i j
    complexToSchoenfliesPlane (lineMap (P i (l,s)) (P i (r,s)) t) =
      lineMap (mesh.polygon.vertex d) (mesh.polygon.vertex (d+1)) t := by
  intro s l r d
  let ind : Fin (m+3) := Fin.cast hSize.symm (finProdFinEquiv (i,j))
  have h0 : (refinedUnitEdgeParameter j 0).val = l := by
    change ((j.val : ℝ)+0)/(k : ℝ) = _
    rw [add_zero]
  have h1 : (refinedUnitEdgeParameter j 1).val = r := rfl
  have hl : l ∈ Icc (0 : ℝ) 1 := h0 ▸ (refinedUnitEdgeParameter j 0).property
  have hr : r ∈ Icc (0 : ℝ) 1 := h1 ▸ (refinedUnitEdgeParameter j 1).property
  have hScale : a-s/η = h := by dsimp [s]; field_simp; ring
  have hRead (x : ℝ) (hx : x ∈ Icc 0 1) :
      complexToSchoenfliesPlane (P i (x,s)) = e.symm (materialVisitPhase i x,h) := by
    have ht : (materialVisitPhase i x,a-s/η) ∈ e.target := by
      rw [hTarget,hScale]
      exact ⟨mem_univ _,hSample⟩
    simpa only [hScale] using hTrack i x s hx ht
  have hLeftReal : ((i.val : ℝ)+l)/(n : ℝ) = (ind.val : ℝ)/((m+3 : ℕ) : ℝ) := by
    have he := refinedUnitEdgeParameter_normalizedPhase i j 0
    rw [h0] at he
    change ((i.val : ℝ)+l)/(n : ℝ) = ((ind.val : ℝ)+0)/((n*k : ℕ) : ℝ) at he
    rw [show ((m+3 : ℕ) : ℝ) = ((n*k : ℕ) : ℝ) by exact_mod_cast hSize]
    simpa only [add_zero] using he
  have hRightReal : ((i.val : ℝ)+r)/(n : ℝ) = ((ind.val+1 : ℕ) : ℝ)/((m+3 : ℕ) : ℝ) := by
    have he := refinedUnitEdgeParameter_normalizedPhase i j 1
    rw [h1] at he
    change ((i.val : ℝ)+r)/(n : ℝ) = ((ind.val : ℝ)+1)/((n*k : ℕ) : ℝ) at he
    rw [show ((m+3 : ℕ) : ℝ) = ((n*k : ℕ) : ℝ) by exact_mod_cast hSize]
    simpa only [Nat.cast_add,Nat.cast_one] using he
  have hL : complexToSchoenfliesPlane (P i (l,s)) = mesh.polygon.vertex d := by
    rw [hRead l hl,materialVisitPhase,hLeftReal]
    exact (mesh.vertex_eq ind).symm
  have hR : complexToSchoenfliesPlane (P i (r,s)) = mesh.polygon.vertex (d+1) := by
    rw [hRead r hr,materialVisitPhase,hRightReal]
    exact (mesh.vertex_succ_sample ind).symm
  simp only [lineMap_apply_module,map_add,map_smul,hL,hR]

/-- The native chord and the core triangulation record the same marked
parameters. The order isomorphism sends an affine fraction of the
chord to the corresponding fraction of its original physical subedge. -/
public structure NativeChordMarkData
    {n k m : ℕ} {a η δ R h : ℝ}
    {e : OpenPartialHomeomorph Q (S¹ × ℝ)} (mesh : PiecewiseCollarPolygon e R h m)
    (hSize : m+3 = n*k) (P : Fin n → Plane → ℂ)
    (K : Geometry.SimplicialComplex ℝ Q) (i : Fin n) (j : Fin k) where
  q : ℝ → ℝ
  depth : ℝ → ℝ
  regular : ∀ t ∈ Icc (0 : ℝ) 1,
    ContDiffAt ℝ 2 q t ∧ ContDiffAt ℝ 2 depth t ∧ 0 < deriv q t
  q_start : q 0 = (j.val : ℝ)/(k : ℝ)
  q_end : q 1 = ((j.val : ℝ)+1)/(k : ℝ)
  chord_read : ∀ t ∈ Icc (0 : ℝ) 1,
    let s := η*(a-h)
    let l := (j.val : ℝ)/(k : ℝ)
    let r := ((j.val : ℝ)+1)/(k : ℝ)
    q t ∈ Icc l r ∧ 0 < depth t ∧ depth t < min δ η ∧
      lineMap (P i (l,s)) (P i (r,s)) t = P i (q t,depth t) ∧
      depth t = η*(a-mesh.height (materialVisitPhase i (q t)))
  phase : I ≃o I
  phase_read : ∀ t : I, (refinedUnitEdgeParameter j (phase t)).val = q t.val
  polygon_read : ∀ t : ℝ,
    let s := η*(a-h)
    let l := (j.val : ℝ)/(k : ℝ)
    let r := ((j.val : ℝ)+1)/(k : ℝ)
    let d := nativeChordIndex hSize i j
    complexToSchoenfliesPlane (lineMap (P i (l,s)) (P i (r,s)) t) =
      lineMap (mesh.polygon.vertex d) (mesh.polygon.vertex (d+1)) t
  nodes : Set I
  nodes_finite : nodes.Finite
  nodes_iff : ∀ t : I,
    let s := η*(a-h)
    let l := (j.val : ℝ)/(k : ℝ)
    let r := ((j.val : ℝ)+1)/(k : ℝ)
    t ∈ nodes ↔ complexToSchoenfliesPlane (lineMap (P i (l,s)) (P i (r,s)) t.val) ∈ K.vertices

  coarse_children :
    let d := nativeChordIndex hSize i j
    let l := lineMap (mesh.polygon.vertex d) (mesh.polygon.vertex (d+1))
    ∃ (n : ℕ) (p : Fin (n+1) → ℝ),
      0 < n ∧ StrictMono p ∧ p 0 = 0 ∧ p (Fin.last n) = 1 ∧
      range p = (Subtype.val : I → ℝ) '' nodes ∧
      (∀ j : Fin n, ({l (p j.castSucc), l (p j.succ)} : Finset Q) ∈ K.faces) ∧
      mesh.polygon.edge d = ⋃ j : Fin n, segment ℝ (l (p j.castSucc)) (l (p j.succ))

/-- Take the real vertices of the ordered polygonal core's boundary
simplices and read all of them in the original closed affine chords.
No extra vertices are selected in the native chord parameter. -/
public theorem PiecewiseCollarPolygon.exists_nativeChordMarkData
    {n k m : ℕ} {a η δ R h : ℝ}
    {e : OpenPartialHomeomorph Q (S¹ × ℝ)} (mesh : PiecewiseCollarPolygon e R h m)
    (hSize : m+3 = n*k) (hη : η ≠ 0)
    (hTarget : e.target = (univ : Set S¹) ×ˢ Ioo (a-1) a)
    (hSample : h ∈ Ioo (a-1) a) (P : Fin n → Plane → ℂ)
    (hTrack : ∀ i (x s : ℝ), x ∈ Icc 0 1 → (materialVisitPhase i x,a-s/η) ∈ e.target →
      complexToSchoenfliesPlane (P i (x,s)) = e.symm (materialVisitPhase i x,a-s/η))
    (hRead : mesh.HasRefinedChordTracks P k a η δ) :
    ∃ K : Geometry.SimplicialComplex ℝ Q, K.faces.Finite ∧
      K.space = mesh.triangulation.space ∧ frontier K.space = mesh.polygon.carrier ∧
      (∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3) ∧
      ∀ (i : Fin n) (j : Fin k), Nonempty (@NativeChordMarkData n k m a η δ R h e mesh hSize P K i j) := by
  obtain ⟨K,hKF,hKS,hB,hPure,hNodes⟩ :=
    exists_inside_simplicial_complex_with_ordered_polygon_chords mesh.polygon
  refine ⟨K,hKF,hKS.trans mesh.triangulation_space.symm,hB,hPure,?_⟩
  intro i j
  let d := nativeChordIndex hSize i j
  obtain ⟨q,D,hReg,h0,h1,hChord⟩ := hRead i j
  obtain ⟨r,p,hr,hOrder,hP0,hP1,hP,hSides,hCover⟩ := hNodes d
  let A : Set I := {t | t.val ∈ range p}
  have hA : A.Finite :=
    (finite_range p).of_injOn (f := Subtype.val) (fun _ ht ↦ ht) Subtype.val_injective.injOn
  let g (t : ℝ) := (k : ℝ)*q t-j.val
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have hDiff (t : ℝ) (ht : t ∈ Icc 0 1) : ContDiffAt ℝ 2 g t :=
    (contDiffAt_const.mul (hReg t ht).1).sub contDiffAt_const
  have hDeriv (t : ℝ) (ht : t ∈ Icc 0 1) : 0 < deriv g t := by
    have hd := ((((hReg t ht).1.differentiableAt (by decide)).hasDerivAt.const_mul (k : ℝ)).sub_const
      (j.val : ℝ))
    change 0 < deriv _ _
    rw [hd.deriv]
    exact mul_pos hk (hReg t ht).2.2
  have hg0 : g 0 = 0 := by dsimp [g]; rw [h0]; field_simp; ring
  have hg1 : g 1 = 1 := by dsimp [g]; rw [h1]; field_simp; ring
  have hgC : ContinuousOn g (Icc (0 : ℝ) 1) := fun t ht ↦ (hDiff t ht).continuousAt.continuousWithinAt
  have hgM : StrictMonoOn g (Icc (0 : ℝ) 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hgC (fun t ht ↦ hDeriv t (interior_subset ht))
  obtain ⟨phaseIso,hPhaseIso⟩ := exists_unitPhaseOrderIso hgC hgM hg0 hg1
  refine ⟨⟨q,D,hReg,h0,h1,hChord,phaseIso,?_,?_,A,hA,?_,?_⟩⟩
  · intro t
    change ((j.val : ℝ)+(phaseIso t).val)/(k : ℝ) = q t.val
    rw [hPhaseIso]
    dsimp [g]
    field_simp
    ring
  · exact mesh.nativeChord_eq_polygonChord hSize hη hTarget hSample P hTrack i j
  · intro t
    change t.val ∈ range p ↔ _
    rw [hP,mesh.nativeChord_eq_polygonChord hSize hη hTarget hSample P hTrack]
    exact ⟨fun ht ↦ ht.2,fun ht ↦ ⟨t.property,ht⟩⟩
  · refine ⟨r,p,hr,hOrder,hP0,hP1,?_,hSides,hCover⟩
    ext t
    constructor
    · intro ht
      have htJ : t ∈ Icc (0 : ℝ) 1 := (hP ▸ ht).1
      exact ⟨⟨t,htJ⟩,ht,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      exact ht

end LeanGeometry.Ilmanen1995
