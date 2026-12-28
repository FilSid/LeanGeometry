module

public import LeanGeometry.Geometry.Kahler.GlobalPotential
import LeanGeometry.Geometry.Kahler.FiberSlice
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! # Complex submanifolds given by local regular equations

The equations can vary independently with the point. There need
not be a common target manifold or a global submersion. Retain the
ambient extensions of all charts and the holomorphic immersion.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter Set Topology Function
open scoped ContDiff Manifold

variable {n k r : ℕ} {X : Type*} [TopologicalSpace X]
local notation "V(" j ")" => (Fin j → ℂ)
variable [ChartedSpace V(n) X] [IsManifold 𝓘(ℂ, V(n)) ω X] {A : Set X}

/-- A subset cut out locally by full rank analytic equations inherits
a complex atlas in its subspace topology. The inclusion has a local
holomorphic left inverse in any ambient chart. -/
theorem exists_analytic_level_manifold (σ : Fin n ≃ Fin k ⊕ Fin r)
    (h : ∀ x : A, ∃ (e : Chart n X) (F : V(n) → V(k)),
      x.val ∈ e.val.source ∧ ContDiffAt ℂ ω F (e.val x.val) ∧
      Surjective (fderiv ℂ F (e.val x.val)) ∧
      ∀ᶠ w in 𝓝 x.val, w ∈ A ↔ F (e.val w) = F (e.val x.val)) :
    ∃ a : ChartedSpace V(r) A, letI := a
      IsManifold 𝓘(ℂ, V(r)) ω A ∧
      ∀ (d : Chart r A) (e : Chart n X) z, z ∈ d.val.target → (d.val.symm z).val ∈ e.val.source →
        let j := e.val ∘ Subtype.val ∘ d.val.symm
        ContDiffAt ℂ ω j z ∧ ∃ L : V(n) → V(r), ContDiffAt ℂ ω L (j z) ∧
          ∀ᶠ y in 𝓝 (d.val.symm z), L (e.val y.val) = d.val y := by
  choose b F hb hF hs he using h
  choose c L hc hc' ht using fun x ↦
    exists_analytic_level_chart σ (b x).val x (hb x) (hF x) (hs x) (he x)
  let a : ChartedSpace V(r) A :=
    { atlas := range c
      chartAt := c
      mem_chart_source := hc
      chart_mem_atlas := fun x ↦ mem_range_self x }
  let _ := a
  have hj (x : A) (e : Chart n X) (z : V(r)) (hz : z ∈ (c x).target)
      (hx : ((c x).symm z).val ∈ e.val.source) :
      ContDiffAt ℂ ω (e.val ∘ Subtype.val ∘ (c x).symm) z := by
    obtain ⟨hm,hd,-⟩ := ht x z hz
    have hh := chart_change_contDiffAt (b x) e ((b x).val.map_source hm)
      (by rwa [(b x).val.left_inv hm])
    apply (hh.comp z hd).congr_of_eventuallyEq
    filter_upwards [(c x).open_target.eventually_mem hz] with v hv
    simp only [comp_apply, (b x).val.left_inv (ht x v hv).1]
  refine ⟨a,?_,?_⟩
  · apply isManifold_of_contDiffOn
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ z hz
    have hy : (c x).symm z ∈ (c y).source := hz.1.2
    obtain ⟨hm,-,hd⟩ := ht y _ ((c y).map_source hy)
    rw [(c y).left_inv hy] at hm hd
    change ContDiffWithinAt ℂ ω (c y ∘ (c x).symm) _ z
    rw [hc' y]
    exact (hd.comp z (hj x (b y) z hz.1.1 hm)).contDiffWithinAt
  rintro ⟨_,x,rfl⟩ e z hz hx
  refine ⟨hj x e z hz hx, L x ∘ (b x).val ∘ e.val.symm, ?_, ?_⟩
  · obtain ⟨hm,-,hd⟩ := ht x z hz
    have hh := chart_change_contDiffAt e (b x) (e.val.map_source hx) (by rwa [e.val.left_inv hx])
    have hd' : ContDiffAt ℂ ω (L x) (((b x).val ∘ e.val.symm) (e.val ((c x).symm z).val)) := by
      rwa [comp_apply,e.val.left_inv hx]
    exact hd'.comp _ hh
  filter_upwards [continuousAt_subtype_val.eventually (e.val.open_source.eventually_mem hx)]
    with y hy
  change L x ((b x).val (e.val.symm (e.val y.val))) = c x y
  rw [e.val.left_inv hy,hc' x]
  rfl

end LeanGeometry.Kahler
