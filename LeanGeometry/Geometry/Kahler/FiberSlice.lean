module

public import LeanGeometry.Geometry.Kahler.FiberProjection
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

/-! # Analytic coordinates on one level set

Restrict a local pair of inverse maps to the subspace topology.
In submersion coordinates the parametrization has a holomorphic
left inverse, which also controls changes between fiber charts.
-/

public section
namespace LeanGeometry.Kahler

open Topology Function Set Filter
open scoped ContDiff

private theorem inverse_chart {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {A : Set X} (x : A) (f : A → Z) (g : Z → X) (P : Z → Prop)
    (hf : ∀ᶠ w in 𝓝 x, ContinuousAt f w ∧ g (f w) = w.val)
    (hg : ∀ᶠ z in 𝓝 (f x), ContinuousAt g z ∧ P z ∧ ∃ w : A, g z = w.val ∧ f w = z) :
    ∃ c : OpenPartialHomeomorph A Z, x ∈ c.source ∧ ⇑c = f ∧
      ∀ z ∈ c.target, (c.symm z).val = g z ∧ P z := by
  classical
  let u (z : Z) : A := if h : g z ∈ A then ⟨g z,h⟩ else x
  have hu (z : Z) (w : A) (hz : g z = w.val) : u z = w := by
    have hm : g z ∈ A := hz.symm ▸ w.property
    exact Subtype.ext (by simp only [u, dite_eq_left hm, hz])
  let U := interior {w | ContinuousAt f w ∧ g (f w) = w.val}
  let V := interior {z | ContinuousAt g z ∧ P z ∧ ∃ w : A, g z = w.val ∧ f w = z}
  have hU (w) (hw : w ∈ U) : ContinuousAt f w ∧ u (f w) = w := by
    obtain ⟨hc,he⟩ := interior_subset hw
    exact ⟨hc,hu _ _ he⟩
  have hV (z) (hz : z ∈ V) : (u z).val = g z ∧ P z ∧ f (u z) = z := by
    obtain ⟨-,hp,w,he,hz'⟩ := interior_subset hz
    rw [hu z w he]
    exact ⟨he.symm,hp,hz'⟩
  have hc (z) (hz : z ∈ V) : ContinuousAt u z := by
    rw [ContinuousAt, tendsto_subtype_rng, (hV z hz).1]
    apply (show ContinuousAt g z from (interior_subset hz).1).tendsto.congr'
    filter_upwards [isOpen_interior.eventually_mem hz] with y hy
    exact (hV y hy).1.symm
  let c : OpenPartialHomeomorph A Z := {
    toFun := f
    invFun := u
    source := U ∩ f ⁻¹' V
    target := V ∩ u ⁻¹' U
    map_source' := fun w hw ↦ ⟨hw.2, by
      change u (f w) ∈ U
      rw [(hU w hw.1).2]
      exact hw.1⟩
    map_target' := fun z hz ↦ ⟨hz.2, by
      change f (u z) ∈ V
      rw [(hV z hz.1).2.2]
      exact hz.1⟩
    left_inv' := fun w hw ↦ (hU w hw.1).2
    right_inv' := fun z hz ↦ (hV z hz.1).2.2
    continuousOn_toFun := fun w hw ↦ (hU w hw.1).1.continuousWithinAt
    continuousOn_invFun := fun z hz ↦ (hc z hz.1).continuousWithinAt
    open_source := isOpen_iff_mem_nhds.mpr fun w hw ↦
      inter_mem (isOpen_interior.mem_nhds hw.1) ((hU w hw.1).1 (isOpen_interior.mem_nhds hw.2))
    open_target := isOpen_iff_mem_nhds.mpr fun z hz ↦
      inter_mem (isOpen_interior.mem_nhds hz.1) (hc z hz.1 (isOpen_interior.mem_nhds hz.2)) }
  exact ⟨c,⟨mem_interior_iff_mem_nhds.mpr hf,mem_interior_iff_mem_nhds.mpr hg⟩,rfl,
    fun z hz ↦ ⟨(hV z hz.1).1,(hV z hz.1).2.1⟩⟩

variable {n k r : ℕ}
local notation "V(" j ")" => (Fin j → ℂ)

/-- Local holomorphic parametrization of a level set at a regular
point, with a holomorphic ambient left inverse. -/
theorem exists_analytic_slice (σ : Fin n ≃ Fin k ⊕ Fin r) {F : V(n) → V(k)}
    {z : V(n)} (ha : ContDiffAt ℂ ω F z) (hs : Surjective (fderiv ℂ F z)) :
    ∃ (R : V(r) → V(n)) (L : V(n) → V(r)),
      R (L z) = z ∧
      (∀ᶠ w in 𝓝 z, ContDiffAt ℂ ω L w ∧ (F w = F z → R (L w) = w)) ∧
      ∀ᶠ v in 𝓝 (L z), ContDiffAt ℂ ω R v ∧ F (R v) = F z ∧ L (R v) = v := by
  obtain ⟨P, -, hz, hL, hR, hp, -⟩ := exists_projection_chart σ ha hs
  let T : V(n) →L[ℂ] V(r) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (σ.symm (.inr i))
  let J := fun (v : V(r)) (i : Fin n) ↦ Sum.elim (F z) v (σ i)
  have hJ : ContDiff ℂ ω J := by
    apply contDiff_pi.mpr
    intro i
    dsimp only [J]
    cases σ i with
    | inl => exact contDiff_const
    | inr j => exact contDiff_apply ℂ (fun _ : Fin r ↦ ℂ) j
  have hJT (w : V(n)) (he : horizontalProjection σ w = F z) : J (T w) = w := by
    funext i
    obtain ⟨i,rfl⟩ := σ.symm.surjective i
    cases i <;> simp [J, T, ← he, horizontalProjection]
  have hz' : J (T (P.symm z)) = P.symm z :=
    hJT _ ((hp _ (P.map_target hz)).symm.trans (congrArg F (P.right_inv hz)))
  refine ⟨P ∘ J, T ∘ P.symm, ?_, ?_, ?_⟩
  · simp only [comp_apply, hz', P.right_inv hz]
  · filter_upwards [P.open_target.eventually_mem hz, hL.eventually (by simp)] with w hw h'
    refine ⟨T.contDiff.contDiffAt.comp _ h',fun he ↦ ?_⟩
    have h := hp _ (P.map_target hw)
    rw [P.right_inv hw, he] at h
    simp only [comp_apply, hJT _ h.symm, P.right_inv hw]
  have h₁ : J (T (P.symm z)) ∈ P.source := hz'.symm ▸ P.map_target hz
  have h₂ : ContDiffAt ℂ ω P (J (T (P.symm z))) := by rwa [hz']
  filter_upwards [hJ.continuous.continuousAt.eventually (P.open_source.eventually_mem h₁),
    hJ.continuous.continuousAt.eventually (h₂.eventually (by simp))] with v hv h'
  refine ⟨h'.comp v hJ.contDiffAt,?_,?_⟩
  · rw [comp_apply,hp _ hv]
    funext i
    simp [horizontalProjection,J]
  · rw [comp_apply,comp_apply,P.left_inv hv]
    funext i
    simp [T,J]

/-- An ambient analytic equation with surjective differential gives
a chart for the subset in its own topology. The same ambient function
extends the chart at every point of its source. -/
theorem exists_analytic_level_chart {X : Type*} [TopologicalSpace X] {A : Set X}
    (σ : Fin n ≃ Fin k ⊕ Fin r) (e : OpenPartialHomeomorph X V(n)) (x : A)
    (hx : x.val ∈ e.source) {F : V(n) → V(k)} (ha : ContDiffAt ℂ ω F (e x.val))
    (hs : Surjective (fderiv ℂ F (e x.val)))
    (he : ∀ᶠ w in 𝓝 x.val, w ∈ A ↔ F (e w) = F (e x.val)) :
    ∃ (c : OpenPartialHomeomorph A V(r)) (L : V(n) → V(r)),
      x ∈ c.source ∧ ⇑c = L ∘ e ∘ Subtype.val ∧
      ∀ z ∈ c.target, (c.symm z).val ∈ e.source ∧
        ContDiffAt ℂ ω (e ∘ Subtype.val ∘ c.symm) z ∧
        ContDiffAt ℂ ω L (e (c.symm z).val) := by
  obtain ⟨R,L,hx',hL,hR⟩ := exists_analytic_slice σ ha hs
  let f : A → V(r) := L ∘ e ∘ Subtype.val
  let g := e.symm ∘ R
  have h₂ : ∀ᶠ v in 𝓝 (f x), R v ∈ e.target ∧ ContDiffAt ℂ ω R v ∧
      ContDiffAt ℂ ω L (R v) ∧ ∃ w : A, g v = w.val ∧ f w = v := by
    have hr : Tendsto R (𝓝 (f x)) (𝓝 (e x.val)) := by
      simpa only [f,comp_apply,hx'] using hR.self_of_nhds.1.continuousAt.tendsto
    have hg : Tendsto g (𝓝 (f x)) (𝓝 x.val) := by
      simpa only [e.left_inv hx] using (e.continuousAt_symm (e.map_source hx)).tendsto.comp hr
    filter_upwards [hR,hr.eventually (e.open_target.eventually_mem (e.map_source hx)),
      hr.eventually hL,hg.eventually he] with v hv ht hl hw
    have h : e (g v) = R v := e.right_inv ht
    have hm : g v ∈ A := hw.mpr ((congrArg F h).trans hv.2.1)
    exact ⟨ht,hv.1,hl.1,⟨g v,hm⟩,rfl,by simpa only [f,comp_apply,h] using hv.2.2⟩
  have h₁ : ∀ᶠ w in 𝓝 x, ContinuousAt f w ∧ g (f w) = w.val := by
    have ht := (e.continuousAt hx).comp (continuousAt_subtype_val (x := x))
    filter_upwards [ht.eventually hL,continuousAt_subtype_val.eventually he,
      continuousAt_subtype_val.eventually (e.open_source.eventually_mem hx)] with w hw he' hm
    refine ⟨hw.1.continuousAt.comp ((e.continuousAt hm).comp continuousAt_subtype_val),?_⟩
    exact (congrArg e.symm (hw.2 (he'.mp w.property))).trans (e.left_inv hm)
  let P := fun v ↦ R v ∈ e.target ∧ ContDiffAt ℂ ω R v ∧ ContDiffAt ℂ ω L (R v)
  obtain ⟨c,hc,hc',ht⟩ := inverse_chart x f g P h₁ (by
    filter_upwards [h₂] with v hv
    exact ⟨(e.continuousAt_symm hv.1).comp hv.2.1.continuousAt,
      ⟨hv.1,hv.2.1,hv.2.2.1⟩,hv.2.2.2⟩)
  refine ⟨c,L,hc,hc',fun z hz ↦ ?_⟩
  have he' (v) (hv : v ∈ c.target) : e (c.symm v).val = R v := by
    rw [(ht v hv).1]
    exact e.right_inv (ht v hv).2.1
  obtain ⟨h₀,h₁',hd,hl⟩ := ht z hz
  rw [he' z hz]
  refine ⟨h₀.symm ▸ e.map_target h₁', hd.congr_of_eventuallyEq ?_,hl⟩
  filter_upwards [c.open_target.eventually_mem hz] with v hv
  exact he' v hv

end LeanGeometry.Kahler
