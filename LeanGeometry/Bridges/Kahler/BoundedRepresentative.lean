module

public import LeanGeometry.Geometry.Kahler.ChartRepresentative
public import LeanGeometry.Bridges.Kahler.LeviCoordinates

/-! # Bounded regular potentials from almost-everywhere representatives

Given the classical representative in each chart, recover the original
bound pointwise and the full tensor equation on the overlap with the
open set. All charts share one function.
-/

public section
namespace LeanGeometry.Kahler

open KAWA MeasureTheory Set Filter TopologicalSpace
open scoped ContDiff Manifold Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "V" => (Fin n → ℂ)

/-- Euclidean test value of a chart form, at a real direction and a point. -/
@[expose] noncomputable def leviTestValue (w : ↥(closedForms n X)) (e : Chart n X)
    (v y : E) : ℝ :=
  let q := (euclideanModelEquiv n).symm
  w.val e (q y) ![q v,Complex.I • q v]

private theorem point_bound {U : Opens E} {ψ u : E → ℝ} {B : ℝ}
    (hb : ∀ y ∈ U, |ψ y| ≤ B) (ha : ψ =ᵐ[volume.restrict (U : Set E)] u)
    (hu : ContinuousOn u U) (y : E) (hy : y ∈ U) : |u y| ≤ B := by
  have hm : (fun z ↦ max |u z| B) =ᵐ[volume.restrict (U : Set E)] (fun _ ↦ B) := by
    filter_upwards [ha,ae_restrict_mem U.isOpen.measurableSet] with z hz hz'
    exact max_eq_right (hz ▸ hb z hz')
  have h := Measure.eqOn_open_of_ae_eq hm U.isOpen (hu.abs.sup (continuousOn_const (c := B)))
    continuousOn_const hy
  exact (le_max_left |u y| B).trans_eq h

/-- Continuous representatives agree on overlaps. The bound is inherited
from the original measurable representative, including at every chart
point where the representatives may initially have differed. -/
theorem exists_bounded_representative_of_order {k : WithTop ℕ∞} (hk : 2 ≤ k)
    (w : ↥(closedForms n X)) (U : Opens X)
    (ψ : X → ℝ) {B : ℝ} (hb : ∀ x ∈ U, |ψ x| ≤ B)
    (h : ∀ e : Chart n X, ∃ u : E → ℝ,
      (ψ ∘ (euclideanChart e).symm) =ᵐ[(volume : Measure E).restrict (potentialDomain e U : Set E)] u ∧
      ContDiffOn ℝ k u (potentialDomain e U) ∧
      ∀ v y, y ∈ potentialDomain e U → weakLevi u v y = leviTestValue w e v y) :
    ∃ f : X → ℝ, ContinuousOn f U ∧ (∀ x ∈ U, |f x| ≤ B) ∧
      (∀ e : Chart n X, (ψ ∘ (euclideanChart e).symm) =ᵐ[
        (volume : Measure E).restrict (potentialDomain e U : Set E)] (f ∘ (euclideanChart e).symm)) ∧
      ∀ (e : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ U →
        ContDiffAt ℝ k (f ∘ e.val.symm) z ∧ localDDC (f ∘ e.val.symm) z = w.val e z := by
  choose u ha hc hL using h
  obtain ⟨f,hf,huf⟩ := exists_chart_representative U ψ u (fun e ↦ (hc e).continuousOn) ha
  refine ⟨f,hf,?_,?_,?_⟩
  · intro x hx
    let e := achart V x
    let a := euclideanChart e
    have he : x ∈ a.source := mem_chart_source _ _
    rw [huf e x hx he]
    apply point_bound (U := potentialDomain e U) _ (ha e) (hc e).continuousOn
    · refine ⟨a.map_source he,?_⟩
      change a.symm (a x) ∈ U
      rwa [a.left_inv he]
    exact fun y hy ↦ hb _ hy.2
  · intro e
    let a := euclideanChart e
    filter_upwards [ha e,ae_restrict_mem (potentialDomain e U).isOpen.measurableSet] with y hy hy'
    change ψ (a.symm y) = f (a.symm y)
    rw [huf e _ hy'.2 (a.map_target hy'.1), show euclideanChart e (a.symm y) = y
      from a.right_inv hy'.1]
    exact hy
  intro e z hz hx
  let q := euclideanModelEquiv n
  have hd : q z ∈ potentialDomain e U := by
    change q.symm (q z) ∈ e.val.target ∧ e.val.symm (q.symm (q z)) ∈ U
    rw [q.symm_apply_apply]
    exact ⟨hz,hx⟩
  have he : f ∘ e.val.symm =ᶠ[𝓝 z] u e ∘ q := by
    filter_upwards [(e.val.isOpen_inter_preimage_symm U.isOpen).mem_nhds ⟨hz,hx⟩] with t ht
    rw [Function.comp_apply,huf e _ ht.2 (e.val.map_target ht.1)]
    change u e (q (e.val (e.val.symm t))) = u e (q t)
    rw [e.val.right_inv ht.1]
  have hreg : ContDiffAt ℝ k (u e ∘ q) z :=
    ((hc e).contDiffAt ((potentialDomain e U).isOpen.mem_nhds hd)).comp z q.contDiff.contDiffAt
  refine ⟨hreg.congr_of_eventuallyEq he,?_⟩
  rw [localDDC_congr he]
  apply localDDC_eq_of_weakLevi w e hz (hreg.of_le hk)
  intro v
  rw [Function.comp_assoc, q.self_comp_symm, Function.comp_id, hL e _ _ hd]
  change w.val e (q.symm (q z)) ![q.symm (q v),Complex.I • q.symm (q v)] = _
  rw [q.symm_apply_apply,q.symm_apply_apply]

/-- Twice differentiable version retaining just the classical Hessian
and the pointwise bound. -/
theorem exists_bounded_representative (w : ↥(closedForms n X)) (U : Opens X)
    (ψ : X → ℝ) {B : ℝ} (hb : ∀ x ∈ U, |ψ x| ≤ B)
    (h : ∀ e : Chart n X, ∃ u : E → ℝ,
      (ψ ∘ (euclideanChart e).symm) =ᵐ[(volume : Measure E).restrict (potentialDomain e U : Set E)] u ∧
      ContDiffOn ℝ 2 u (potentialDomain e U) ∧
      ∀ v y, y ∈ potentialDomain e U → weakLevi u v y = leviTestValue w e v y) :
    ∃ f : X → ℝ, ContinuousOn f U ∧ (∀ x ∈ U, |f x| ≤ B) ∧
      ∀ (e : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ U →
        ContDiffAt ℝ 2 (f ∘ e.val.symm) z ∧ localDDC (f ∘ e.val.symm) z = w.val e z := by
  obtain ⟨f,hf,hb',_,hd⟩ := exists_bounded_representative_of_order le_rfl w U ψ hb h
  exact ⟨f,hf,hb',hd⟩

end LeanGeometry.Kahler
