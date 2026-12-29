module

public import LeanGeometry.Bridges.Kahler.PrimitiveMaximalVolumeProduct
public import LeanGeometry.Geometry.Kahler.PrimitiveFiberDensity

/-! # Product coordinates and adapted fiber slices -/

public section
namespace LeanGeometry.Kahler

open KAWA Set Function IsManifold
open scoped Manifold ContDiff Topology
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)
variable {n m r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  {q : X → V(m)} {y : V(m)} {P : V(n) ≃L[ℂ] (V(m) × V(r))}
  {z : OpenPartialHomeomorph X V(n)}
  {u : OpenPartialHomeomorph {x // q x = y} V(r)}

/-- In the Euclidean split, the chart coordinates of a fiber point have
base coordinate y and vertical coordinate its fiber chart. -/
theorem euclideanSplit_fiber_slice (h : IsFiberSlice q y P z u)
    {x : {x // q x = y}} (hx : x ∈ u.source) :
    euclideanSplit P (maximalEuclideanChart z x.val) =
      (euclideanModelEquiv m y, euclideanModelEquiv r (u x)) := by
  have hv := fiber_slice_value h hx
  rw [chartAt_self_eq] at hv
  change P (z x.val) = (y, u x) at hv
  rw [euclideanSplit_apply]
  change (euclideanModelEquiv m (P (z x.val)).1,
    euclideanModelEquiv r (P (z x.val)).2) = _
  rw [hv]

/-- The ambient product point over y lies in the chart target exactly when
its vertical coordinate lies in the fiber chart target. -/
theorem euclideanSplit_fiber_target (h : IsFiberSlice q y P z u)
    (hq : ∀ x ∈ z.source, (P (z x)).1 = q x) (v : E(r)) :
    (euclideanSplit P).symm (euclideanModelEquiv m y,v) ∈ (maximalEuclideanChart z).target ↔
      v ∈ (maximalEuclideanChart u).target := by
  let a := maximalEuclideanChart z
  let b := maximalEuclideanChart u
  let L := euclideanSplit P
  let t := L.symm (euclideanModelEquiv m y,v)
  constructor
  · intro ht
    have hp : a.symm t ∈ z.source := a.map_target ht
    have hbase : euclideanModelEquiv m (q (a.symm t)) = euclideanModelEquiv m y := by
      have he := L.apply_symm_apply (euclideanModelEquiv m y,v)
      rw [euclideanSplit_apply] at he
      have hr : z (a.symm t) = (euclideanModelEquiv n).symm t := z.right_inv ht
      exact (congrArg Prod.fst he).symm.trans (by rw [← hq _ hp, hr]) |>.symm
    have hq' : q (a.symm t) = y := (euclideanModelEquiv m).injective hbase
    let x : {x // q x = y} := ⟨a.symm t,hq'⟩
    have hx : x ∈ u.source := (h.2.2.1 x).mpr hp
    have he := euclideanSplit_fiber_slice h hx
    have ha : a x.val = t := a.right_inv ht
    rw [ha, L.apply_symm_apply] at he
    have hv : b x = v := (congrArg Prod.snd he).symm
    rw [← hv]
    exact b.map_source hx
  · intro hv
    let x := b.symm v
    have hx : x ∈ u.source := b.map_target hv
    have hprod := euclideanSplit_fiber_slice h hx
    have hb : b x = v := b.right_inv hv
    change L (a x.val) = (euclideanModelEquiv m y, b x) at hprod
    rw [hb] at hprod
    have he : a x.val = t := by
      have ht := congrArg L.symm hprod
      simpa only [L.symm_apply_apply] using ht
    change t ∈ a.target
    rw [← he]
    exact a.map_source ((h.2.2.1 x).mp hx)

/-- The inverse product chart restricted to the slice is the actual inverse
fiber chart followed by the subtype inclusion. -/
theorem euclideanSplit_fiber_inverse (h : IsFiberSlice q y P z u) {v : E(r)}
    (hv : v ∈ (maximalEuclideanChart u).target) :
    (maximalEuclideanChart z).symm ((euclideanSplit P).symm (euclideanModelEquiv m y,v)) =
      ((maximalEuclideanChart u).symm v).val := by
  let a := maximalEuclideanChart z
  let b := maximalEuclideanChart u
  let L := euclideanSplit P
  let x := b.symm v
  have hx : x ∈ u.source := b.map_target hv
  have hp := euclideanSplit_fiber_slice h hx
  have hb : b x = v := b.right_inv hv
  change L (a x.val) = (euclideanModelEquiv m y, b x) at hp
  rw [hb] at hp
  have he : L.symm (euclideanModelEquiv m y,v) = a x.val := by
    have ht := congrArg L.symm hp
    simpa only [L.symm_apply_apply] using ht.symm
  change a.symm (L.symm (euclideanModelEquiv m y,v)) = x.val
  rw [he, a.left_inv ((h.2.2.1 x).mp hx)]

end LeanGeometry.Kahler
