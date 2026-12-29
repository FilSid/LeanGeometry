module

public import LeanGeometry.Geometry.Kahler.PrimitiveFiberDensity

/-! # Ricci curvature of the induced fiber density -/

public section
namespace KAWA

open Set Filter Function IsManifold
open scoped ContDiff Manifold Topology
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
variable {n m d : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace V(n) X] [ChartedSpace V(m) Y] [IsManifold I(n) ω X]
  {f : X → Y} {y : Y} {P : V(n) ≃L[ℂ] (V(m) × V(d))}
  [ChartedSpace V(d) {p // f p = y}] [IsManifold I(d) ω {p // f p = y}]

/-- The Ricci form of the induced volume is the pullback of the ambient
Ricci form along the fiber inclusion, in arbitrary ambient coordinates. -/
theorem ricciVolume_inducedFiber_apply (Ω : PositiveVolume n X)
    (A : Chart d {p // f p = y} → OpenPartialHomeomorph X V(n))
    (hA : ∀ e, IsFiberSlice f y P (A e) e.val)
    (e : Chart d {p // f p = y}) (g : Chart n X) {v : V(d)}
    (hv : v ∈ e.val.target) (hg : (e.val.symm v).val ∈ g.val.source)
    (a b : V(d)) :
    (ricciVolume (inducedFiberVolume Ω A hA)).val e v ![a, b] =
      (ricciVolume Ω).val g (g.val (e.val.symm v).val)
        ![fderiv ℂ (fun t ↦ g.val (e.val.symm t).val) v a,
          fderiv ℂ (fun t ↦ g.val (e.val.symm t).val) v b] := by
  let ι : V(d) → X := fun t ↦ (e.val.symm t).val
  let z := A e
  let h := hA e
  let F := g.val ∘ ι
  let L : V(d) → V(n) := fun t ↦ P.symm (chartAt V(m) y y, t)
  have hi : ContinuousAt ι v := continuous_subtype_val.continuousAt.comp (e.val.continuousAt_symm hv)
  have hx : ι v ∈ z.source := (h.2.2.1 _).mp (e.val.map_target hv)
  have heq : z ∘ ι =ᶠ[𝓝 v] L := by
    filter_upwards [e.val.open_target.eventually_mem hv] with t ht
    have ht' := fiber_slice_value h (e.val.map_target ht)
    rw [e.val.right_inv ht] at ht'
    change z (e.val.symm t).val = P.symm (chartAt V(m) y y, t)
    exact (P.symm_apply_apply _).symm.trans (congrArg P.symm ht')
  have ha : ContDiffAt ℂ ω (z ∘ ι) v := by
    apply ContDiffAt.congr_of_eventuallyEq _ heq
    exact P.symm.contDiff.contDiffAt.comp v (contDiffAt_const.prodMk contDiffAt_id)
  have hF : ContDiffAt ℂ ω F v := by
    have hc := analytic_maximal_transition h.1 (subset_maximalAtlas g.property) hx hg
    have hevent : F =ᶠ[𝓝 v] (g.val ∘ z.symm) ∘ (z ∘ ι) := by
      filter_upwards [hi.eventually (z.open_source.eventually_mem hx)] with t ht
      simp only [F, Function.comp_apply, z.left_inv ht]
    exact (hc.comp v ha).congr_of_eventuallyEq hevent
  obtain ⟨j, hj, hj0, hjg⟩ := Ω.atlasDensity_germ h.1 hi hx g hg ha
  have hnear : ∀ᶠ t in 𝓝 v, j t ≠ 0 ∧ F t ∈ g.val.target :=
    (hj.continuousAt.eventually_ne hj0).and
      ((hF.continuousAt).eventually (g.val.open_target.eventually_mem (g.val.map_source hg)))
  have hdens : (inducedFiberVolume Ω A hA).density e =ᶠ[𝓝 v]
      fun t ↦ Complex.normSq (j t) * Ω.density g (F t) := by
    filter_upwards [e.val.open_target.eventually_mem hv, hjg] with t ht ht'
    exact (inducedFiberVolume_density Ω A hA e ht).trans ht'
  have hlog : Real.log ∘ (inducedFiberVolume Ω A hA).density e =ᶠ[𝓝 v]
      (fun t ↦ Real.log (Complex.normSq (j t))) + ((Real.log ∘ Ω.density g) ∘ F) := by
    filter_upwards [hdens,hnear] with t ht ht'
    simp only [Function.comp_apply, Pi.add_apply]
    rw [ht, Real.log_mul (Complex.normSq_pos.mpr ht'.1).ne' (Ω.positive g _ ht'.2).ne']
  have h₁ := (contDiffAt_log_normSq hj hj0).of_le (m := 2) (by simp)
  have h₂ := ((volume_log_smooth Ω g (g.val.map_source hg)).of_le (m := 2) (by simp)).comp v
    ((hF.of_le (m := 2) (by simp)).restrict_scalars ℝ)
  rw [ricciVolume_apply _ e hv, ricciVolume_apply _ g (g.val.map_source hg)]
  simp only [ContinuousAlternatingMap.neg_apply]
  congr 1
  rw [localDDC_congr hlog]
  unfold localDDC
  rw [extDeriv_dC_add h₁ h₂, extDeriv_dC_log_normSq_zero hj hj0, zero_add]
  exact extDeriv_dC_comp_complex ((volume_log_smooth Ω g (g.val.map_source hg)).of_le (by simp))
    (hF.of_le (by simp)) a b

end KAWA
