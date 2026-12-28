module

public import LeanGeometry.Geometry.Complex.RealModel
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Sets.Opens
public import Mathlib.MeasureTheory.Function.Jacobian

/-! # Gluing continuous representatives of locally integrable potentials

On each chart a weak potential is only determined almost everywhere.
Smooth inverse transitions transport exceptional sets to null sets.
Continuity then gives pointwise compatibility on every overlap.
-/

public section
namespace LeanGeometry.Kahler

open KAWA MeasureTheory Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)

/-- The original complex chart in the equivalent Euclidean norm. -/
@[expose] noncomputable def euclideanChart (e : Chart n X) : OpenPartialHomeomorph X E :=
  e.val.transHomeomorph (euclideanModelEquiv n).toHomeomorph

/-- The Euclidean coordinate domain over a given open set. -/
@[expose] noncomputable def potentialDomain (e : Chart n X) (U : Opens X) : Opens E :=
  ⟨(euclideanChart e).target ∩ (euclideanChart e).symm ⁻¹' (U : Set X),
    (euclideanChart e).isOpen_inter_preimage_symm U.isOpen⟩

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

private theorem transition (e g : Chart n X) {z : E} (hz : z ∈ (euclideanChart e).target)
    (hx : (euclideanChart e).symm z ∈ (euclideanChart g).source) :
    DifferentiableAt ℝ (euclideanChart g ∘ (euclideanChart e).symm) z := by
  let q := euclideanModelEquiv n
  have h := ((chart_change_contDiffAt e g (z := q.symm z) hz hx).restrict_scalars ℝ).differentiableAt
    (by simp)
  exact q.differentiableAt.comp z (h.comp z q.symm.differentiableAt)

private theorem agree (e g : Chart n X) {U : Opens X} {ψ : X → ℝ}
    {u v : E → ℝ} (hu : ContinuousOn u (potentialDomain e U))
    (hv : ContinuousOn v (potentialDomain g U))
    (he : (ψ ∘ (euclideanChart e).symm) =ᵐ[volume.restrict (potentialDomain e U)] u)
    (hg : (ψ ∘ (euclideanChart g).symm) =ᵐ[volume.restrict (potentialDomain g U)] v)
    {x : X} (hx : x ∈ U) (hxe : x ∈ (euclideanChart e).source)
    (hxg : x ∈ (euclideanChart g).source) :
    u (euclideanChart e x) = v (euclideanChart g x) := by
  let a := euclideanChart e
  let b := euclideanChart g
  let D := a.target ∩ a.symm ⁻¹' ((U : Set X) ∩ b.source)
  let F := b ∘ a.symm
  let H := a ∘ b.symm
  have ho : IsOpen D := a.isOpen_inter_preimage_symm (U.isOpen.inter b.open_source)
  have hD : D ⊆ (potentialDomain e U : Set E) := fun _ hz ↦ ⟨hz.1,hz.2.1⟩
  have hF : MapsTo F D (potentialDomain g U) := by
    intro z hz
    refine ⟨b.map_source hz.2.2,?_⟩
    change b.symm (b (a.symm z)) ∈ U
    rw [b.left_inv hz.2.2]
    exact hz.2.1
  have hc : ContinuousOn F D :=
    fun z hz ↦ (transition e g hz.1 hz.2.2).continuousAt.continuousWithinAt
  let S := {z | z ∈ (potentialDomain g U : Set E) ∧ b.symm z ∈ a.source ∧ ψ (b.symm z) ≠ v z}
  have hS : volume S = 0 := by
    have h := ae_iff.mp (ae_imp_of_ae_restrict hg)
    refine measure_mono_null ?_ h
    exact fun _ hz hbad ↦ hz.2.2 (hbad hz.1)
  have hH : DifferentiableOn ℝ H S := fun z hz ↦
    (transition g e hz.1.1 hz.2.1).differentiableWithinAt
  have hnull := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hH hS
  have hne : ∀ᵐ z : E, z ∉ H '' S := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using hnull
  have hEq : u =ᵐ[volume.restrict D] v ∘ F := by
    rw [EventuallyEq,ae_restrict_iff' ho.measurableSet]
    filter_upwards [ae_imp_of_ae_restrict he,hne] with z hz hnot
    intro h
    rw [← hz (hD h)]
    change ψ (a.symm z) = v (F z)
    have hinv : b.symm (F z) = a.symm z := b.left_inv h.2.2
    by_contra hn
    apply hnot
    refine ⟨F z,⟨hF h,?_,?_⟩,?_⟩
    · rw [hinv]; exact a.map_target h.1
    · rwa [hinv]
    · exact (congrArg a hinv).trans (a.right_inv h.1)
  have hm : a x ∈ D := ⟨a.map_source hxe,by
    change a.symm (a x) ∈ (U : Set X) ∩ b.source
    rw [a.left_inv hxe]
    exact ⟨hx,hxg⟩⟩
  have h := Measure.eqOn_open_of_ae_eq hEq ho (hu.mono hD) (hv.comp hc hF) hm
  change u (a x) = v (b (a.symm (a x))) at h
  rwa [a.left_inv hxe] at h

/-- Continuous Euclidean representatives of the same almost-everywhere
potential give a single pointwise representative on the manifold. -/
theorem exists_chart_representative (U : Opens X) (ψ : X → ℝ) (u : Chart n X → E → ℝ)
    (hc : ∀ e : Chart n X, ContinuousOn (u e) (potentialDomain e U))
    (ha : ∀ e : Chart n X, (ψ ∘ (euclideanChart e).symm) =ᵐ[(volume : Measure E).restrict (potentialDomain e U : Set E)] u e) :
    ∃ f : X → ℝ, ContinuousOn f U ∧ ∀ (e : Chart n X) x, x ∈ U → x ∈ e.val.source →
      f x = u e (euclideanChart e x) := by
  let f (x : X) := u (achart V x) (euclideanChart (achart V x) x)
  have hf (e : Chart n X) (x : X) (hx : x ∈ U) (he : x ∈ e.val.source) :
      f x = u e (euclideanChart e x) :=
    agree (achart V x) e (hc _) (hc _) (ha _) (ha _) hx (mem_chart_source _ x) he
  refine ⟨f,?_,hf⟩
  intro x hx
  let e := achart V x
  let a := euclideanChart e
  have he : x ∈ a.source := mem_chart_source _ _
  have hd : a x ∈ (potentialDomain e U : Set E) := ⟨a.map_source he,by
    change a.symm (a x) ∈ U
    rwa [a.left_inv he]⟩
  have h := ((hc e).continuousAt ((potentialDomain e U).isOpen.mem_nhds hd)).comp
    (a.continuousAt he)
  apply ContinuousAt.continuousWithinAt
  apply h.congr
  filter_upwards [U.isOpen.mem_nhds hx,a.open_source.mem_nhds he] with y hy hy'
  exact (hf e y hy hy').symm

end LeanGeometry.Kahler
