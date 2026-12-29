module

public import LeanGeometry.Bridges.Kahler.ShrinkerMeasureJacobian
public import LeanGeometry.Geometry.Kahler.PrimitiveFrames
public import LeanGeometry.Geometry.Kahler.PrimitiveFiberMetric

/-! # Adapted frames with the actual fiber differential as vertical block -/

public section
namespace LeanGeometry.Kahler

open KAWA Set Filter Function IsManifold Matrix
open scoped ContDiff Manifold Topology
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold I(n) ω X] {q : X → V(d)} {y : V(d)}
  {P : V(n) ≃L[ℂ] (V(d) × V(r))}

/-- The inverse differential of an adapted coordinate system is a frame
in which the projection is horizontal and the vertical columns are exactly
the differential of the fiber inclusion. Its determinant retains the
Jacobian of the fixed splitting even for a nonunitary splitting. -/
theorem adapted_frame_of_fiber_slice (σ : Fin n ≃ Fin d ⊕ Fin r)
    (z : OpenPartialHomeomorph X V(n)) (e : OpenPartialHomeomorph {p // q p = y} V(r))
    (h : IsFiberSlice q y P z e) (g : Chart n X) {v : V(r)} (hv : v ∈ e.target)
    (hg : (e.symm v).val ∈ g.val.source)
    (hq : DifferentiableAt ℂ (q ∘ g.val.symm) (g.val (e.symm v).val)) :
    let x := (e.symm v).val
    let A := (orderedSplit σ).trans P.symm
    let D := fderiv ℂ (g.val ∘ z.symm) (z x)
    let J := LinearMap.toMatrix' (D.toLinearMap.comp A.toLinearEquiv.toLinearMap)
    let R := LinearMap.toMatrix' (fderiv ℂ (q ∘ g.val.symm) (g.val x)).toLinearMap
    let L := LinearMap.toMatrix' (fderiv ℂ (fun t ↦ g.val (e.symm t).val) v).toLinearMap
    R * J = LinearMap.toMatrix' (horizontalProjection σ).toLinearMap ∧
    (∀ i j, J i (σ.symm (.inr j)) = L i j) ∧
    Complex.normSq J.det =
      Complex.normSq (LinearMap.det A.toLinearEquiv.toLinearMap) *
      Complex.normSq (canonicalTransition z g.val x) := by
  intro x A D J R L
  have hx : x ∈ z.source := (h.2.2.1 _).mp (e.map_target hv)
  have hD : HasFDerivAt (g.val ∘ z.symm) D (z x) :=
    ((analytic_maximal_transition h.1 (subset_maximalAtlas g.property) hx hg).differentiableAt
      (by simp)).hasFDerivAt
  refine ⟨?_, ?_, ?_⟩
  · have ht := z.map_source hx
    have ht' : z.symm (z x) ∈ g.val.source := by rwa [z.left_inv hx]
    have he : (q ∘ g.val.symm) ∘ (g.val ∘ z.symm) =ᶠ[𝓝 (z x)] fun t ↦ (P t).1 := by
      filter_upwards [z.open_target.eventually_mem ht,
        (z.continuousAt_symm ht).tendsto.eventually (g.val.open_source.eventually_mem ht')]
        with t ht hg'
      simp only [Function.comp_apply, g.val.left_inv hg']
      have hf := (h.2.1 _ (z.map_target ht)).2
      simpa only [z.right_inv ht, chartAt_self_eq, OpenPartialHomeomorph.refl_apply, id_eq]
        using hf.symm
    have hd : HasFDerivAt (q ∘ g.val.symm) (fderiv ℂ (q ∘ g.val.symm) (g.val x))
        ((g.val ∘ z.symm) (z x)) := by
      rw [Function.comp_apply, z.left_inv hx]
      exact hq.hasFDerivAt
    have hc := (hd.comp (z x) hD).unique (P.hasFDerivAt.fst.congr_of_eventuallyEq he)
    rw [← LinearMap.toMatrix'_comp]
    apply congrArg LinearMap.toMatrix'
    apply LinearMap.ext
    intro t
    have ht : (fderiv ℂ (q ∘ g.val.symm) (g.val x)) (D (A t)) = (P (A t)).1 :=
      congrArg (fun T ↦ T (A t)) hc
    rw [show P (A t) = orderedSplit σ t from P.apply_symm_apply _] at ht
    exact ht
  · let c := chartAt V(d) y y
    let incl := (0 : V(r) →L[ℂ] V(d)).prod (ContinuousLinearMap.id ℂ V(r))
    have hi : HasFDerivAt (fun t ↦ (c,t)) incl v :=
      (hasFDerivAt_const c v).prodMk (hasFDerivAt_id _)
    have hJ := P.symm.hasFDerivAt.comp v hi
    have hs (t) (ht : t ∈ e.target) : P.symm (c,t) = z (e.symm t).val := by
      have he := fiber_slice_value h (e.map_target ht)
      rw [e.right_inv ht] at he
      rw [← he, P.symm_apply_apply]
    have he : (fun t ↦ g.val (e.symm t).val) =ᶠ[𝓝 v]
        (g.val ∘ z.symm) ∘ (P.symm ∘ fun t ↦ (c,t)) := by
      filter_upwards [e.open_target.eventually_mem hv] with t ht
      simp only [Function.comp_apply, hs t ht, z.left_inv ((h.2.2.1 _).mp (e.map_target ht))]
    rw [show z x = P.symm (c,v) from (hs v hv).symm] at hD
    have hd := ((hD.comp v hJ).congr_of_eventuallyEq he).fderiv
    intro i j
    change D (P.symm (orderedSplit σ (Pi.single (σ.symm (.inr j)) 1))) i =
      (fderiv ℂ (fun t ↦ g.val (e.symm t).val) v) (Pi.single j 1) i
    rw [orderedSplit_single_inr, hd]
    rfl
  · dsimp only [J]
    rw [LinearMap.det_toMatrix', LinearMap.det_comp, map_mul, mul_comm]
    rfl

end LeanGeometry.Kahler
