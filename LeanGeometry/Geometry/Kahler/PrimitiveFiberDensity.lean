module

public import LeanGeometry.Geometry.Kahler.PrimitiveAtlasVolume

/-! # Positive volume induced on a holomorphic submersion fiber -/

public section
namespace KAWA

open Set Filter Function IsManifold
open scoped ContDiff Manifold Topology
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
variable {n m d : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace V(n) X] [ChartedSpace V(m) Y] [IsManifold I(n) ω X]
  {f : X → Y} {y : Y} {P : V(n) ≃L[ℂ] (V(m) × V(d))}
  {z : OpenPartialHomeomorph X V(n)}
  {u : OpenPartialHomeomorph {p // f p = y} V(d)}

/-- The ambient volume coefficient in an adapted chart is smooth along a slice. -/
theorem atlasDensity_fiber_smooth (Ω : PositiveVolume n X) (h : IsFiberSlice f y P z u)
    {v : V(d)} (hv : v ∈ u.target) :
    ContDiffAt ℝ ∞ (fun t ↦ Ω.atlasDensity z (u.symm t).val) v := by
  let ι : V(d) → X := fun t ↦ (u.symm t).val
  let a : V(d) → V(n) := fun t ↦ P.symm (chartAt V(m) y y, t)
  have hi : ContinuousAt ι v := continuous_subtype_val.continuousAt.comp (u.continuousAt_symm hv)
  have hx : ι v ∈ z.source := (h.2.2.1 _).mp (u.map_target hv)
  have heq : z ∘ ι =ᶠ[𝓝 v] a := by
    filter_upwards [u.open_target.eventually_mem hv] with t ht
    have ht' := fiber_slice_value h (u.map_target ht)
    rw [u.right_inv ht] at ht'
    change z (u.symm t).val = P.symm (chartAt V(m) y y, t)
    exact (P.symm_apply_apply _).symm.trans (congrArg P.symm ht')
  have ha : ContDiffAt ℂ ω (z ∘ ι) v := by
    apply ContDiffAt.congr_of_eventuallyEq _ heq
    exact P.symm.contDiff.contDiffAt.comp v (contDiffAt_const.prodMk contDiffAt_id)
  let e := achart V(n) (ι v)
  have he : ι v ∈ e.val.source := mem_chart_source _ _
  obtain ⟨b, hb, hb0, hg⟩ := Ω.atlasDensity_germ h.1 hi hx e he ha
  have hc := analytic_maximal_transition h.1 (subset_maximalAtlas e.property) hx he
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

variable [ChartedSpace V(d) {p // f p = y}]

/-- A fiber volume induced by one fixed splitting and adapted ambient charts for
all charts in the fiber atlas. The choice of adapted chart does not affect the
density on the chart target. -/
@[expose] noncomputable def inducedFiberVolume (Ω : PositiveVolume n X)
    (A : Chart d {p // f p = y} → OpenPartialHomeomorph X V(n))
    (hA : ∀ e, IsFiberSlice f y P (A e) e.val) :
    PositiveVolume d {p // f p = y} := by
  classical
  exact {
    density e v := if v ∈ e.val.target then Ω.atlasDensity (A e) (e.val.symm v).val else 0
    off e v hv := ite_eq_right hv
    positive e v hv := by
      rw [ite_eq_left hv]
      exact Ω.atlasDensity_pos (hA e).1 ((hA e).2.2.1 _ |>.mp (e.val.map_target hv))
    smooth e v hv := by
      apply (atlasDensity_fiber_smooth Ω (hA e) hv).congr_of_eventuallyEq
      filter_upwards [e.val.open_target.eventually_mem hv] with t ht
      exact ite_eq_left ht
    change e g v hv hx := by
      rw [ite_eq_left hv, ite_eq_left (g.val.map_source hx), g.val.left_inv hx]
      have h1 := Ω.atlasDensity_change (hA e).1 (hA g).1
        ((hA e).2.2.1 _ |>.mp (e.val.map_target hv)) ((hA g).2.2.1 _ |>.mp hx)
      have h2 := fiber_transition_det (hA e) (hA g) (e.val.map_target hv) hx
      rw [e.val.right_inv hv] at h2
      rw [h1, chartJac, LinearMap.det_toMatrix']
      exact congrArg (fun c ↦ Complex.normSq c * Ω.atlasDensity (A g) (e.val.symm v).val) h2
  }

/-- Evaluation on a fiber chart target. -/
theorem inducedFiberVolume_density (Ω : PositiveVolume n X)
    (A : Chart d {p // f p = y} → OpenPartialHomeomorph X V(n))
    (hA : ∀ e, IsFiberSlice f y P (A e) e.val)
    (e : Chart d {p // f p = y}) {v : V(d)} (hv : v ∈ e.val.target) :
    (inducedFiberVolume Ω A hA).density e v = Ω.atlasDensity (A e) (e.val.symm v).val := by
  simp only [inducedFiberVolume, ite_eq_left hv]

/-- Any other adapted ambient chart for the same slice gives the same coefficient. -/
theorem inducedFiberVolume_density_eq (Ω : PositiveVolume n X)
    (A : Chart d {p // f p = y} → OpenPartialHomeomorph X V(n))
    (hA : ∀ e, IsFiberSlice f y P (A e) e.val)
    (e : Chart d {p // f p = y}) {v : V(d)} (hv : v ∈ e.val.target)
    {a : OpenPartialHomeomorph X V(n)} (ha : IsFiberSlice f y P a e.val) :
    (inducedFiberVolume Ω A hA).density e v = Ω.atlasDensity a (e.val.symm v).val := by
  rw [inducedFiberVolume_density Ω A hA e hv]
  let p := e.val.symm v
  have hp : p ∈ e.val.source := e.val.map_target hv
  have hc := Ω.atlasDensity_change (hA e).1 ha.1
    ((hA e).2.2.1 p |>.mp hp) (ha.2.2.1 p |>.mp hp)
  have ht := fiber_transition_det (hA e) ha hp hp
  have hid : LinearMap.det (fderiv ℂ (e.val ∘ e.val.symm) (e.val p)).toLinearMap = 1 :=
    canonicalTransition_self hp
  change canonicalTransition (A e) a p.val = _ at ht
  rw [← ht] at hid
  rw [hc, hid, map_one, one_mul]

/-- The induced volume is independent of the adapted chart choices. -/
theorem inducedFiberVolume_eq (Ω : PositiveVolume n X)
    (A B : Chart d {p // f p = y} → OpenPartialHomeomorph X V(n))
    (hA : ∀ e, IsFiberSlice f y P (A e) e.val)
    (hB : ∀ e, IsFiberSlice f y P (B e) e.val) :
    inducedFiberVolume Ω A hA = inducedFiberVolume Ω B hB := by
  apply volume_ext
  intro e v hv
  rw [inducedFiberVolume_density_eq Ω A hA e hv (hB e),
    inducedFiberVolume_density Ω B hB e hv]

end KAWA
