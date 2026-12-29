module

public import LeanGeometry.Bridges.Kahler.PrimitiveMaximalVolume

/-! # Smooth density in maximal holomorphic charts -/

public section
namespace KAWA.PositiveVolume

open Set Filter Function IsManifold
open scoped ContDiff Manifold Topology
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold I(n) ω X] {z : OpenPartialHomeomorph X V(n)}

/-- In the target of a maximal holomorphic chart, the atlas density is smooth. -/
theorem atlasDensity_maximal_smooth (Ω : PositiveVolume n X)
    (hz : z ∈ maximalAtlas I(n) ω X) {v : V(n)} (hv : v ∈ z.target) :
    ContDiffAt ℝ ∞ (fun t ↦ Ω.atlasDensity z (z.symm t)) v := by
  let ι := z.symm
  have hi : ContinuousAt ι v := z.continuousAt_symm hv
  have hx : ι v ∈ z.source := z.map_target hv
  have ha : ContDiffAt ℂ ω (z ∘ ι) v := by
    apply contDiffAt_id.congr_of_eventuallyEq
    exact (z.open_target.eventually_mem hv).mono fun _ ht ↦ z.right_inv ht
  let e := achart V(n) (ι v)
  have he : ι v ∈ e.val.source := mem_chart_source _ _
  obtain ⟨b, hb, hb0, hg⟩ := Ω.atlasDensity_germ hz hi hx e he ha
  have hc := analytic_maximal_transition hz (subset_maximalAtlas e.property) hx he
  have hcomp : ContDiffAt ℂ ω (e.val ∘ ι) v := by
    have hevent : e.val ∘ ι =ᶠ[𝓝 v] (e.val ∘ z.symm) ∘ (z ∘ ι) := by
      filter_upwards [hi.eventually (z.open_source.eventually_mem hx)] with t ht
      simp only [Function.comp_apply, z.left_inv ht]
    exact (hc.comp v ha).congr_of_eventuallyEq hevent
  have hb' : ContDiffAt ℝ ∞ (fun t ↦ Complex.normSq (b t)) v := by
    have hlog := (contDiffAt_log_normSq hb hb0).exp
    have hn := hb.continuousAt.eventually_ne hb0
    apply hlog.congr_of_eventuallyEq
    filter_upwards [hn] with t ht
    exact (Real.exp_log (Complex.normSq_pos.mpr ht)).symm
  have hd := (Ω.smooth e _ (e.val.map_source he)).comp v
    ((hcomp.of_le (m := ∞) (by simp)).restrict_scalars ℝ)
  exact (hb'.mul hd).congr_of_eventuallyEq hg

end KAWA.PositiveVolume
