module

public import LeanGeometry.Geometry.Kahler.FiberDomains
public import LeanGeometry.Geometry.Kahler.FiberSubmersion

/-! # Local product charts over a regular value

The chart on the total space is one of the prescribed KAWA charts.
Both holomorphic maps into that chart are constructed from the
surjective differential, with the same center on the given fiber.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Function Filter Set Topology TopologicalSpace
open scoped ContDiff Manifold

variable {n k d r : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
local notation "V(" j ")" => (Fin j → ℂ)
local notation "E(" j ")" => EuclideanSpace ℂ (Fin j)
variable [ChartedSpace V(n) X] [IsManifold 𝓘(ℂ, V(n)) ω X]
    {π : X → Y} {p : Y → V(d)}

/-- The base domain stays in the regular-value locus. Projection and
section are given in the same chart and send the two distinguished
points to one another. -/
theorem exists_regular_product_chart (σ : Fin n ≃ Fin k ⊕ Fin r)
    (hπ : IsProperMap π) (hp : Continuous p)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((p ∘ π) ∘ e.val.symm) z)
    (e : Chart n X) {x : X} (hx : x ∈ e.val.source)
    {g : OpenPartialHomeomorph Y V(k)} (hg : IsEmbeddedChartAt p g (π x))
    (hr : π x ∈ regularValues n k π p) :
    ∃ (P : OpenPartialHomeomorph V(n) V(n)) (S : V(k) → V(n))
      (D : Opens E(n)) (B : Opens E(k)),
      e.val x ∈ P.target ∧ S (g (π x)) = e.val x ∧ euclideanModelEquiv n (P.symm (e.val x)) ∈ D ∧
      euclideanModelEquiv k (g (π x)) ∈ B ∧
      (∀ y ∈ D, let v := (euclideanModelEquiv n).symm y
        v ∈ P.source ∧ P v ∈ e.val.target ∧ ContDiffAt ℂ ω P v ∧ ContDiffAt ℂ ω P.symm (P v) ∧
        π (e.val.symm (P v)) = g.symm (horizontalProjection σ v) ∧
        euclideanModelEquiv k (horizontalProjection σ v) ∈ B) ∧
      ∀ w ∈ B, let u := (euclideanModelEquiv k).symm w
        u ∈ g.target ∧ g.symm u ∈ regularValues n k π p ∧ IsEmbeddedChartAt p g (g.symm u) ∧
        S u ∈ e.val.target ∧ S u ∈ P.target ∧ ContDiffAt ℂ ω S u ∧
        π (e.val.symm (S u)) = g.symm u ∧ euclideanModelEquiv n (P.symm (S u)) ∈ D := by
  let F := g ∘ π ∘ e.val.symm
  have hz := e.val.map_source hx
  have h₁ : π (e.val.symm (e.val x)) = π x := congrArg π (e.val.left_inv hx)
  have h₂ : F (e.val x) = g (π x) := congrArg g h₁
  have hg' : IsEmbeddedChartAt p g ((π ∘ e.val.symm) (e.val x)) := by rwa [comp_apply, h₁]
  have hc := hπ.continuous.continuousAt.comp (e.val.continuousAt_symm hz)
  have hF : ContDiffAt ℂ ω F (e.val x) := hg'.contDiffAt_comp hc (hh e _ hz)
  have hs : Surjective (fderiv ℂ F (e.val x)) := hr.2 g hg e _ hz h₁
  let A := {z | z ∈ e.val.target ∧ π (e.val.symm z) ∈ g.source}
  let C := {u | u ∈ g.target ∧ g.symm u ∈ regularValues n k π p ∧
    IsEmbeddedChartAt p g (g.symm u)}
  have hA : A ∈ 𝓝 (e.val x) := inter_mem (e.val.open_target.mem_nhds hz)
    (hc (g.open_source.mem_nhds hg'.1))
  have hC : C ∈ 𝓝 (F (e.val x)) := by
    rw [h₂]
    have ht := g.map_source hg.1
    have hg₀ : Tendsto g.symm (𝓝 (g (π x))) (𝓝 (π x)) := by
      simpa only [g.left_inv hg.1] using (g.continuousAt_symm ht).tendsto
    filter_upwards [g.open_target.mem_nhds ht,
      hg₀ ((isOpen_regularValues hπ hp hh k).mem_nhds hr),
      hg₀.eventually (hg.eventually hp)] with v hv hv' hv''
    exact ⟨hv, hv', hv''⟩
  obtain ⟨P, S, D, B, hP, hS, hD, hB, hd, hb⟩ := exists_projection_domains σ hF hs hA hC
  rw [h₂] at hS hB
  refine ⟨P, S, D, B, hP, hS, hD, hB, ?_, ?_⟩
  · intro y hy
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hd y hy
    exact ⟨h₁, h₂.1, h₃, h₄, (g.left_inv h₂.2).symm.trans (congrArg g.symm h₅), h₆⟩
  · intro w hw
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hb w hw
    exact ⟨h₁.1, h₁.2.1, h₁.2.2, h₂.1, h₃, h₄,
      (g.left_inv h₂.2).symm.trans (congrArg g.symm h₅), h₆⟩

end LeanGeometry.Kahler
