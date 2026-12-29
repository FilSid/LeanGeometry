module

public import LeanGeometry.Geometry.Kahler.HorizontalBackwardCover
public import LeanGeometry.Geometry.Kahler.HorizontalBackwardPairing
import LeanGeometry.Geometry.Kahler.HorizontalBackwardFiber

/-! # Global parallel extension on a simply connected manifold

Evaluation of parallel fields identifies the nearby projection ranges
isometrically. Uniqueness of parallel germs makes these identifications
locally constant on overlaps. The covering construction extends a chosen
vector to a global parallel field.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter Set Matrix
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

omit [IsManifold 𝓘(ℂ, V) ω X] in
private theorem preferred_metric (w : ↥(closedForms n X)) (x : X) (u v : E) :
    chartRealMetric w (achart V x) (T ((achart V x).val x)) u v = realMetricAt w x u v := by
  rw [chartRealMetric, ContinuousLinearEquiv.symm_apply_apply]
  rfl

/-- A locally parallel projection of constant rank admits a global
parallel extension of any vector in its image on a simply connected base. -/
theorem IsPositiveForm.exists_global_parallel_of_local [SimplyConnectedSpace X]
    (hw : IsPositiveForm w) (P : X → M) {d : ℕ}
    (hi : ∀ x, P x ^ 2 = P x) (ht : ∀ x, (P x).trace = (d : ℂ))
    (hl : ∀ x, ∃ U : Set X, IsOpen U ∧ IsPreconnected U ∧ x ∈ U ∧
      ∀ v : E, P x *ᵥ S v = S v → ∃ W : X → E, W x = v ∧
        ∀ y ∈ U, P y *ᵥ S (W y) = S (W y) ∧ IsParallelAt w W y)
    (x₀ : X) (v₀ : E) (hv : P x₀ *ᵥ S v₀ = S v₀) :
    ∃ W : X → E, W x₀ = v₀ ∧
      ∀ y, P y *ᵥ S (W y) = S (W y) ∧ IsParallelAt w W y := by
  let : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace V X
  let B := fun x ↦ LinearMap.range (P x).mulVecLin
  have hb (x : X) (v : B x) : P x *ᵥ v.val = v.val := by
    rcases v with ⟨_,u,rfl⟩
    change P x *ᵥ (P x *ᵥ u) = P x *ᵥ u
    rw [mulVec_mulVec, ← sq, hi]
  choose U ho hc ha hu using hl
  have hs (x : X) (v : B x) : ∃ W : X → E, W x = T v.val ∧
      ∀ y ∈ U x, P y *ᵥ S (W y) = S (W y) ∧ IsParallelAt w W y := by
    apply hu x (T v.val)
    rw [ContinuousLinearEquiv.symm_apply_apply, hb]
  choose W hw₀ hw' using hs
  have he (x : X) : S (T ((achart V x).val x)) ∈ (achart V x).val.target := by
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact (achart V x).val.map_source (mem_chart_source _ _)
  have heq (x : X) (y : U x) : ∃ A : B x ≃ₗ[ℝ] B y.val,
      ∀ v, T (A v).val = W x v y.val := by
    refine hw.exists_equiv_of_projection_pairing _ _ (he x) (he y.val) _ _ (hi x) (hi y.val)
      ((ht x).trans (ht y.val).symm) (fun v ↦ W x v y.val)
      (fun v ↦ (hw' x v _ y.property).1) ?_
    intro v u
    rw [preferred_metric, preferred_metric]
    have h := hw.realMetricAt_eq_of_parallelAt (W := W x v) (Z := W x u) (ho x) (hc x)
      (fun _ h ↦ (hw' x v _ h).2) (fun _ h ↦ (hw' x u _ h).2) y.property (ha x)
    rwa [hw₀, hw₀] at h
  choose A hA using heq
  have hov (a b x : X) (hx : x ∈ U a) (hy : x ∈ U b) (v : B a) (u : B b)
      (h : A a ⟨x,hx⟩ v = A b ⟨x,hy⟩ u) :
      ∀ᶠ y in 𝓝 x, ∀ (h : y ∈ U a) (g : y ∈ U b), A a ⟨y,h⟩ v = A b ⟨y,g⟩ u := by
    have hval : W a v x = W b u x := by
      rw [← hA a ⟨x,hx⟩ v, ← hA b ⟨x,hy⟩ u, h]
    filter_upwards [hw.eventuallyEq_of_parallelAt
      (((ho a).eventually_mem hx).mono fun _ h ↦ (hw' a v _ h).2)
      (((ho b).eventually_mem hy).mono fun _ h ↦ (hw' b u _ h).2) hval] with y h'
    intro ha' hb'
    apply Subtype.ext
    apply (T).injective
    rw [hA, hA]
    exact h'
  let v : B x₀ := ⟨S v₀, S v₀, hv⟩
  obtain ⟨s,hs₀,hlocal⟩ := exists_section_of_locally_constant_transition (B := fun x ↦ B x)
    U ho ha (fun a y ↦ (A a y).toEquiv) hov x₀ v
  refine ⟨fun y ↦ T (s y).val, ?_, fun y ↦ ⟨?_,?_⟩⟩
  · change T (s x₀).val = _
    rw [hs₀]
    exact (T).apply_symm_apply _
  · rw [ContinuousLinearEquiv.symm_apply_apply, hb]
  obtain ⟨u,hu⟩ := hlocal y y (ha y)
  apply (hw' y u y (ha y)).2.congr
  filter_upwards [hu, (ho y).eventually_mem (ha y)] with z hz h
  rw [hz h]
  exact hA y ⟨z,h⟩ u

end LeanGeometry.Kahler
