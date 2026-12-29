module

public import LeanGeometry.Geometry.Kahler.PrimitiveFiberDensity
public import LeanGeometry.Bridges.Kahler.PrimitiveMaximalVolumeFormula

/-! # Maximal adapted charts on fibers -/

public section
namespace KAWA

open Set Filter Function IsManifold
open scoped Manifold ContDiff Topology
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
variable {n m r : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace V(n) X] [ChartedSpace V(m) Y] [IsManifold I(n) ω X]
  {f : X → Y} {y : Y} {P : V(n) ≃L[ℂ] (V(m) × V(r))}
  [ChartedSpace V(r) {p // f p = y}] [IsManifold I(r) ω {p // f p = y}]
  (A : Chart r {p // f p = y} → OpenPartialHomeomorph X V(n))
  (hA : ∀ e, IsFiberSlice f y P (A e) e.val)
  {z : OpenPartialHomeomorph X V(n)} {u : OpenPartialHomeomorph {p // f p = y} V(r)}

omit [IsManifold I(n) ω X] [IsManifold I(r) ω {p // f p = y}] in
/-- Every slice adapted to the same splitting belongs to the maximal
analytic atlas of a fiber atlas built from adapted charts. -/
theorem fiber_slice_mem_maximalAtlas
    (hA : ∀ e, IsFiberSlice f y P (A e) e.val) (h : IsFiberSlice f y P z u) :
    u ∈ maximalAtlas I(r) ω {p // f p = y} := by
  rw [IsManifold.mem_maximalAtlas_iff, _root_.mem_maximalAtlas_iff]
  intro e he
  let e' : Chart r {p // f p = y} := ⟨e,he⟩
  have h' := hA e'
  simp only [mfld_simps, contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid]
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro v hv
    exact (fiber_slice_analytic h h' hv.1 hv.2).contDiffWithinAt
  · intro v hv
    exact (fiber_slice_analytic h' h hv.1 hv.2).contDiffWithinAt
  · intro v hv
    exact (fiber_slice_analytic h' h hv.1 hv.2).contDiffWithinAt
  · intro v hv
    exact (fiber_slice_analytic h h' hv.1 hv.2).contDiffWithinAt

/-- The induced fiber density in any adapted maximal slice equals the
ambient coefficient, even when the slice was not selected in the atlas. -/
theorem inducedFiberVolume_atlasDensity (Ω : PositiveVolume n X)
    (hA : ∀ e, IsFiberSlice f y P (A e) e.val) (h : IsFiberSlice f y P z u)
    {p : {p // f p = y}} (hp : p ∈ u.source) :
    (inducedFiberVolume Ω A hA).atlasDensity u p = Ω.atlasDensity z p.val := by
  let e := achart V(r) p
  have he : p ∈ e.val.source := mem_chart_source _ _
  have hm := fiber_slice_mem_maximalAtlas A hA h
  rw [(inducedFiberVolume Ω A hA).atlasDensity_eq hm hp e he,
    inducedFiberVolume_density Ω A hA e (e.val.map_source he), e.val.left_inv he]
  have ht := fiber_transition_det h (hA e) hp he
  change canonicalTransition z (A e) p.val = canonicalTransition u e.val p at ht
  rw [Ω.atlasDensity_change h.1 (hA e).1 ((h.2.2.1 p).mp hp) (((hA e).2.2.1 p).mp he), ht]

end KAWA
