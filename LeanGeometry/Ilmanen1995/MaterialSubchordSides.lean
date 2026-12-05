module

public import LeanGeometry.Ilmanen1995.NativeMarkedSubchordTriangles
public import LeanGeometry.Ilmanen1995.FaceGeodesicCurvature
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Topology.Order.IntermediateValue

/-! # Exact material sides of one lifted native subchord panel -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Function Set
open scoped unitInterval

local notation "S¹" => AddCircle (1 : ℝ)
local notation "Plane" => ℝ × ℝ
local notation "Δ" => standardCoordinateTriangle
local notation "J" => Icc (0 : ℝ) 1

/-- The closed parametrization of one side of the standard triangle,
as a point of the triangle itself. -/
@[expose] public def closedCoordinateTriangleSide (j : Fin 3) (t : I) : Δ :=
  ⟨coordinateTriangleEdge j t.val,coordinateTriangleEdge_mem j t.property⟩

/-- The lifted faces follow the actual material inner chord, original
outer phase, and two endpoint fibers. Their shared diagonal has opposite
traversals. These identities preserve boundary labels even at physical
points visited by more than one panel. -/
public theorem materialSubchord_triangleSides_readout
    {X : Type*} (A : S¹ × I → X) (θ : ℝ → S¹)
    {a b : ℝ} (hab : a ≤ b) {q D : ℝ → ℝ}
    (hq : ContinuousOn q (Icc a b)) (hMono : MonotoneOn q (Icc a b))
    (P : Plane → ℂ) (c : ℝ →ᵃ[ℝ] ℂ)
    (hChord : ∀ t ∈ Icc a b, c t = P (q t,D t))
    (d : Fin 2 → Plane → ℂ) (L : Fin 2 → Δ → X)
    (hEq : ∀ v w z y, L v z = L w y ↔ d v z.val = d w y.val)
    (hDepth : ∀ v z t, t ∈ Icc a b → ∀ u : I,
      d v z.val = P (q t,u.val*D t) ↔ L v z = A (θ (q t),u))
    (hDiag : ∀ t : ℝ, d 0 (1-t,t) = d 1 (t,1-t))
    (hHoriz : ∀ t ∈ J, d 0 (t,0) = lineMap (c a) (c b) t ∧
      d 1 (t,0) = P (lineMap (q a) (q b) (1-t),0))
    (hVert : ∀ t : ℝ, d 0 (0,t) = P (q a,(1-t)*D a) ∧
      d 1 (0,t) = P (q b,t*D b)) :
    ∀ t : I,
      L 0 (closedCoordinateTriangleSide 0 t) = A (θ (q (lineMap a b t.val)),1) ∧
      L 1 (closedCoordinateTriangleSide 0 t) = A (θ (lineMap (q a) (q b) (1-t.val)),0) ∧
      L 0 (closedCoordinateTriangleSide 2 t) = A (θ (q a),t) ∧
      L 1 (closedCoordinateTriangleSide 2 t) = A (θ (q b),unitInterval.symm t) ∧
      L 0 (closedCoordinateTriangleSide 1 t) = L 1 (closedCoordinateTriangleSide 1 (unitInterval.symm t)) := by
  intro t
  have hParam : lineMap a b t.val ∈ Icc a b :=
    (convex_Icc _ _).lineMap_mem ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ t.property
  have h1t : 1-t.val ∈ J := ⟨sub_nonneg.mpr t.property.2,sub_le_self _ t.property.1⟩
  have hPhase : lineMap (q a) (q b) (1-t.val) ∈ Icc (q a) (q b) := by
    have hQ : q a ≤ q b := hMono ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab
    exact (convex_Icc _ _).lineMap_mem ⟨le_rfl,hQ⟩ ⟨hQ,le_rfl⟩ h1t
  have hQRange : q '' Icc a b = Icc (q a) (q b) := hq.image_Icc_of_monotoneOn hab hMono
  obtain ⟨w,hw,hPhase'⟩ := hQRange.symm ▸ hPhase
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply (hDepth 0 (closedCoordinateTriangleSide 0 t) _ hParam 1).mp
    change d 0 (t.val,0) = P (q (lineMap a b t.val),1*D (lineMap a b t.val))
    rw [(hHoriz _ t.property).1,one_mul,← c.apply_lineMap,hChord _ hParam]
  · rw [← hPhase']
    apply (hDepth 1 (closedCoordinateTriangleSide 0 t) w hw 0).mp
    change d 1 (t.val,0) = P (q w,0*D w)
    rw [zero_mul,(hHoriz _ t.property).2,hPhase']
  · apply (hDepth 0 (closedCoordinateTriangleSide 2 t) a ⟨le_rfl,hab⟩ t).mp
    change d 0 (0,1-t.val) = P (q a,t.val*D a)
    rw [(hVert (1-t.val)).1,sub_sub_cancel]
  · apply (hDepth 1 (closedCoordinateTriangleSide 2 t) b ⟨hab,le_rfl⟩ (unitInterval.symm t)).mp
    exact (hVert (1-t.val)).2
  · apply (hEq 0 1 _ _).mpr
    change d 0 (1-t.val,t.val) = d 1 (1-(1-t.val),1-t.val)
    rw [sub_sub_cancel,hDiag]

end LeanGeometry.Ilmanen1995
