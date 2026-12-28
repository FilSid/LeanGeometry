module

public import LeanGeometry.Geometry.Kahler.FiberChart
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Normed.Module.Connected

/-! # Restriction to a regular base ball

A proper holomorphic map to an embedded analytic space induces a proper
submersion over a small ball around any regular value in the image.
The base coordinates and one local holomorphic section are fixed on
that ball, while the total space is its whole open inverse image.
-/

public section
namespace LeanGeometry.Kahler

open KAWA MeasureTheory Metric Set Filter TopologicalSpace
open scoped ContDiff Manifold Topology

variable {n d r m : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X]
    {π : X → Y} {p : Y → Fin m → ℂ}
local notation "V(" k ")" => (Fin k → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin d)
local notation "q" => euclideanModelEquiv d

/-- Properness over compact sets and surjectivity of the differential
on the entire inverse image of a regular base chart. -/
theorem regular_open_preimage (hπ : IsProperMap π)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((p ∘ π) ∘ e.val.symm) z)
    (g : OpenPartialHomeomorph Y V(d)) (B : Opens E)
    (hB : ∀ y ∈ B, let v := (euclideanModelEquiv d).symm y
      v ∈ g.target ∧ g.symm v ∈ regularValues n d π p ∧ IsEmbeddedChartAt p g (g.symm v)) :
    ∃ U : Opens X, (∀ x, x ∈ U ↔ π x ∈ g.source ∧ q (g (π x)) ∈ B) ∧
      let u := fun x : U ↦ g (π x.val)
      (∀ x : U, q (u x) ∈ B) ∧
      (∀ K : Set E, IsCompact K → K ⊆ B → IsCompact ((q ∘ u) ⁻¹' K)) ∧
      ∀ (e : Chart n U) z, z ∈ e.val.target →
        ContDiffAt ℂ ω (u ∘ e.val.symm) z ∧
        Function.Surjective (fderiv ℂ (u ∘ e.val.symm) z) := by
  let U : Opens X := ⟨π ⁻¹' (g.source ∩ g ⁻¹' ((euclideanModelEquiv d) ⁻¹' (B : Set E))),
    (g.isOpen_inter_preimage (B.isOpen.preimage (euclideanModelEquiv d).continuous)).preimage
      hπ.continuous⟩
  refine ⟨U,fun _ ↦ Iff.rfl,?_⟩
  intro u
  refine ⟨fun x ↦ x.property.2,?_,?_⟩
  · intro K hK hk
    let V₀ := (euclideanModelEquiv d).symm '' K
    have hv : V₀ ⊆ g.target := by
      rintro _ ⟨y,hy,rfl⟩
      exact (hB y (hk hy)).1
    have hcomp : IsCompact (g.symm '' V₀) :=
      (hK.image (euclideanModelEquiv d).symm.continuous).image_of_continuousOn
        (g.continuousOn_symm.mono hv)
    rw [Subtype.isCompact_iff]
    have he : Subtype.val '' ((q ∘ u) ⁻¹' K) = π ⁻¹' (g.symm '' V₀) := by
      ext x
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨u x,⟨q (u x),hx,(euclideanModelEquiv d).symm_apply_apply _⟩,
          g.left_inv x.property.1⟩
      · rintro ⟨_,⟨y,hy,rfl⟩,hxy⟩
        have ht := (hB y (hk hy)).1
        have hg : q (g (π x)) = y := by
          rw [← hxy,g.right_inv ht,(euclideanModelEquiv d).apply_symm_apply]
        have hx : x ∈ U := ⟨hxy ▸ g.map_target ht,show q (g (π x)) ∈ B from hg.symm ▸ hk hy⟩
        exact ⟨⟨x,hx⟩,show q (g (π x)) ∈ K from hg.symm ▸ hy,rfl⟩
    exact he.symm ▸ hπ.isCompact_preimage hcomp
  intro e z hz
  let x := e.val.symm z
  have h₀ := hB _ x.property.2
  dsimp only at h₀
  rw [(euclideanModelEquiv d).symm_apply_apply,g.left_inv x.property.1] at h₀
  let hU : Nonempty U := ⟨x⟩
  obtain ⟨y,he⟩ := Opens.chart_eq hU e.property
  let f := achart V(n) y.val
  have hf : z ∈ f.val.target := by
    rw [he] at hz
    exact f.val.subtypeRestr_target_subset hU hz
  have hxy : x.val = f.val.symm z := by
    unfold x
    rw [he] at hz ⊢
    exact f.val.subtypeRestr_symm_apply hU hz
  rw [hxy] at h₀
  have hEq : u ∘ e.val.symm =ᶠ[𝓝 z] g ∘ π ∘ f.val.symm := by
    filter_upwards [e.val.open_target.eventually_mem hz] with v hv
    rw [he] at hv ⊢
    exact congrArg (g ∘ π) (f.val.subtypeRestr_symm_apply hU hv)
  have hc : ContinuousAt (π ∘ f.val.symm) z :=
    hπ.continuous.continuousAt.comp (f.val.continuousAt_symm hf)
  have hg : IsEmbeddedChartAt p g ((π ∘ f.val.symm) z) := h₀.2.2
  refine ⟨(hg.contDiffAt_comp hc (hh f _ hf)).congr_of_eventuallyEq hEq,?_⟩
  rw [hEq.fderiv_eq]
  exact h₀.2.1.2 g hg f z hf rfl

/-- Around the image of a regular point choose a finite-volume Euclidean
ball, its whole inverse image and a section through the point. -/
theorem exists_regular_inverse_ball [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
    (σ : Fin n ≃ Fin d ⊕ Fin r)
    (hπ : IsProperMap π) (hp : Continuous p)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((p ∘ π) ∘ e.val.symm) z)
    (e : Chart n X) {x : X} (hx : x ∈ e.val.source)
    {g : OpenPartialHomeomorph Y V(d)} (hg : IsEmbeddedChartAt p g (π x))
    (hr : π x ∈ regularValues n d π p) :
    ∃ (B : Opens E) (U : Opens X) (R : V(d) → V(n)),
      x ∈ U ∧ R (g (π x)) = e.val x ∧ IsConnected (B : Set E) ∧ volume (B : Set E) < ⊤ ∧
      (∃ ρ > 0, (B : Set E) = ball (q (g (π x))) ρ) ∧
      (∀ a, a ∈ U ↔ π a ∈ g.source ∧ q (g (π a)) ∈ B) ∧
      (∀ y ∈ B, let v := (euclideanModelEquiv d).symm y
        v ∈ g.target ∧ g.symm v ∈ regularValues n d π p ∧ IsEmbeddedChartAt p g (g.symm v) ∧
        R v ∈ e.val.target ∧ ContDiffAt ℂ ω R v ∧ π (e.val.symm (R v)) = g.symm v) ∧
      let u := fun a : U ↦ g (π a.val)
      (∀ a : U, q (u a) ∈ B) ∧
      (∀ K : Set E, IsCompact K → K ⊆ B → IsCompact ((q ∘ u) ⁻¹' K)) ∧
      ∀ (f : Chart n U) z, z ∈ f.val.target →
        ContDiffAt ℂ ω (u ∘ f.val.symm) z ∧ Function.Surjective (fderiv ℂ (u ∘ f.val.symm) z) := by
  obtain ⟨_,R,_,C,_,hxR,_,hxC,_,hc⟩ := exists_regular_product_chart σ hπ hp hh e hx hg hr
  obtain ⟨ρ,hρ,hB⟩ := Metric.isOpen_iff.mp C.isOpen _ hxC
  let B : Opens E := ⟨ball (q (g (π x))) ρ,isOpen_ball⟩
  obtain ⟨U,hU,h⟩ := regular_open_preimage hπ hh g B (fun y hy ↦ by
    obtain ⟨h₁,h₂,h₃,_⟩ := hc y (hB hy)
    exact ⟨h₁,h₂,h₃⟩)
  have hv : volume (B : Set E) < ⊤ :=
    measure_ball_lt_top
  refine ⟨B,U,R,(hU x).mpr ⟨hg.1,mem_ball_self hρ⟩,hxR,isConnected_ball hρ,hv,
    ⟨ρ,hρ,rfl⟩,hU,?_,h⟩
  intro y hy
  obtain ⟨h₁,h₂,h₃,h₄,_,h₅,h₆,_⟩ := hc y (hB hy)
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩

end LeanGeometry.Kahler
