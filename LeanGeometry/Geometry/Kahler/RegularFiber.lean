module

public import LeanGeometry.Geometry.Kahler.FiberSubmersion
import LeanGeometry.Geometry.Kahler.LevelManifold

/-! # The complex manifold of a regular fiber

The base may be singular away from the chosen value. Analyticity of
the ambient projection is used only at points of this one fiber.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter Set Topology Function
open scoped ContDiff Manifold

variable {n k r d : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
local notation "V(" j ")" => (Fin j → ℂ)
variable [ChartedSpace V(n) X] [IsManifold 𝓘(ℂ, V(n)) ω X]
    {π : X → Y} {p : Y → V(d)} {y : Y}

/-- A fiber over a regular value of an embedded quotient admits a
complex atlas with holomorphic inclusion and injective differential. -/
theorem exists_regular_fiber_manifold (σ : Fin n ≃ Fin k ⊕ Fin r) (hπ : Continuous π)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → π (e.val.symm z) = y →
      ContDiffAt ℂ ω ((p ∘ π) ∘ e.val.symm) z) (hy : y ∈ regularValues n k π p) :
    ∃ a : ChartedSpace V(r) {x // π x = y}, letI := a
      IsManifold 𝓘(ℂ, V(r)) ω {x // π x = y} ∧
      ∀ (b : Chart r {x // π x = y}) (e : Chart n X) z, z ∈ b.val.target →
        (b.val.symm z).val ∈ e.val.source →
        let j := e.val ∘ Subtype.val ∘ b.val.symm
        ContDiffAt ℂ ω j z ∧ Injective (fderiv ℂ j z) ∧
          ∃ L : V(n) → V(r), ContDiffAt ℂ ω L (j z) ∧
            ∀ᶠ w in 𝓝 (b.val.symm z), L (e.val w.val) = b.val w := by
  obtain ⟨g,hg⟩ := hy.1
  have h (x : {x // π x = y}) : ∃ (e : Chart n X) (F : V(n) → V(k)),
      x.val ∈ e.val.source ∧ ContDiffAt ℂ ω F (e.val x.val) ∧
      Surjective (fderiv ℂ F (e.val x.val)) ∧
      ∀ᶠ w in 𝓝 x.val, w ∈ {u | π u = y} ↔ F (e.val w) = F (e.val x.val) := by
    let e := achart V(n) x.val
    have hx : x.val ∈ e.val.source := mem_chart_source _ _
    have hz := e.val.map_source hx
    have he : π (e.val.symm (e.val x.val)) = y := by rw [e.val.left_inv hx,x.property]
    have hg' : IsEmbeddedChartAt p g ((π ∘ e.val.symm) (e.val x.val)) := by
      rwa [comp_apply,he]
    refine ⟨e,g ∘ π ∘ e.val.symm,hx,hg'.contDiffAt_comp
      (hπ.continuousAt.comp (e.val.continuousAt_symm hz)) (hh e _ hz he),
      hy.2 g hg e _ hz he,?_⟩
    have hm : π x.val ∈ g.source := x.property.symm ▸ hg.1
    filter_upwards [e.val.open_source.eventually_mem hx,
      hπ.continuousAt.eventually (g.open_source.eventually_mem hm)] with w hw hw'
    simp only [comp_apply,e.val.left_inv hw,he]
    exact ⟨congrArg g,fun h ↦ g.injOn hw' hg.1 h⟩
  obtain ⟨a,ha,he⟩ := exists_analytic_level_manifold (A := {u | π u = y}) σ h
  let _ := a
  refine ⟨a,ha,fun b e z hz hx ↦ ?_⟩
  obtain ⟨hd,L,hL,h⟩ := he b e z hz hx
  let j := e.val ∘ Subtype.val ∘ b.val.symm
  have hj : (L ∘ j) =ᶠ[𝓝 z] id := by
    filter_upwards [(b.val.continuousAt_symm hz).eventually h,b.val.open_target.eventually_mem hz]
      with v hv hv'
    exact hv.trans (b.val.right_inv hv')
  have hj' : DifferentiableAt ℂ j z := hd.differentiableAt (by simp)
  have hL' : DifferentiableAt ℂ L (j z) := hL.differentiableAt (by simp)
  have he' : (fderiv ℂ L (j z)).comp (fderiv ℂ j z) = ContinuousLinearMap.id ℂ V(r) :=
    (fderiv_comp z hL' hj').symm.trans (hj.fderiv_eq.trans fderiv_id)
  refine ⟨hd,?_,L,hL,h⟩
  have hi : LeftInverse (fderiv ℂ L (j z)) (fderiv ℂ j z) :=
    fun v ↦ DFunLike.congr_fun he' v
  exact hi.injective

end LeanGeometry.Kahler
