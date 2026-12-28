module

public import LeanGeometry.Bridges.Kahler.PrimitiveDescent
public import LeanGeometry.Geometry.Kahler.RegularFiber

/-! # Descent of limiting potentials on regular fibers

The restricted quotient and the compact complex manifolds used for
the maximum principle come from the given projection. There is no
condition on the topology of any exceptional fiber.
-/

public section
namespace LeanGeometry.Kahler

open Filter Set KAWA Topology Function
open Real (exp)
open scoped Manifold ContDiff

variable {n k r d : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
    {π : X → Y} {p : Y → Fin d → ℂ}
local notation "V" => (Fin n → ℂ)

/-- On any open set of regular values with compact connected fibers,
the continuous limiting potential factors through the projection.
Its representative is unique on that set. -/
theorem exists_regular_descended_potential (w : ↥(closedForms n X)) (Φ : Flow ℝ X)
    {U : ℝ → X → ℝ} {G : X → ℝ} {a : ℝ} (ha : 0 < a)
    (hU : TendstoLocallyUniformly U (fun x ↦ G x / a) atTop) (hg : Continuous G)
    (hd : ∀ (s : ℝ) (e : Chart n X) z, z ∈ e.val.target →
      ContDiffAt ℝ 2 (U s ∘ e.val.symm) z ∧ ∀ u v,
        exp (-2 * a * s) * pullbackPairing w (Φ s) e z u v =
          exp (-2 * a * s) * w.val e z ![u,v] + localDDC (U s ∘ e.val.symm) z ![u,v])
    (hp : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ (v : V) (s : ℝ),
      0 ≤ exp (-2 * a * s) * pullbackPairing w (Φ s) e z v (Complex.I • v))
    (σ : Fin n ≃ Fin k ⊕ Fin r) (hπ : IsQuotientMap π)
    {S : Set Y} (ho : IsOpen S) (hr : S ⊆ regularValues n k π p)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → π (e.val.symm z) ∈ S →
      ContDiffAt ℂ ω ((p ∘ π) ∘ e.val.symm) z)
    (hK : ∀ y ∈ S, IsCompact (π ⁻¹' {y})) (hC : ∀ y ∈ S, IsPreconnected (π ⁻¹' {y})) :
    ∃ H : Y → ℝ, ContinuousOn H S ∧ (∀ x, π x ∈ S → G x = H (π x)) ∧
      ∀ H' : Y → ℝ, (∀ x, π x ∈ S → G x = H' (π x)) → EqOn H' H S := by
  let Z := fun y : S ↦ {x // π x = y.val}
  let _ : ∀ y : S, CompactSpace (Z y) := fun y ↦ isCompact_iff_compactSpace.mp (hK y y.property)
  let _ : ∀ y : S, PreconnectedSpace (Z y) :=
    fun y ↦ isPreconnected_iff_preconnectedSpace.mp (hC y y.property)
  choose c hc using fun y : S ↦ exists_regular_fiber_manifold σ hπ.continuous
    (fun e z hz he ↦ hh e z hz (by rw [he]; exact y.property)) (hr y.property)
  let _ : ∀ y : S, ChartedSpace (Fin r → ℂ) (Z y) := c
  let q : C(π ⁻¹' S,S) := ⟨S.restrictPreimage π,hπ.continuous.restrictPreimage⟩
  obtain ⟨b,hb,-⟩ := existsUnique_descended_potential w Φ ha hU hg hd hp q
    (hπ.restrictPreimage_isOpen ho) Z (fun _ ↦ Subtype.val) (fun _ ↦ continuous_subtype_val)
    (fun y d e z hz hx ↦ ((hc y).2 d e z hz hx).1.of_le (by simp))
    (fun _ x hx ↦ ⟨⟨x.val,congrArg Subtype.val hx⟩,rfl⟩)
  obtain ⟨s,hs⟩ := hπ.surjective.hasRightInverse
  have he (y : S) : G (s y.val) = b y := by
    let x : π ⁻¹' S := ⟨s y.val,show π (s y.val) ∈ S by rw [hs]; exact y.property⟩
    exact (hb x).trans (congrArg b (Subtype.ext (hs y.val)))
  have h (x : X) (hx : π x ∈ S) : G x = G (s (π x)) :=
    (hb ⟨x,hx⟩).trans (he ⟨π x,hx⟩).symm
  refine ⟨G ∘ s, ?_, h, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact b.continuous.congr (fun y ↦ (he y).symm)
  intro H' h' y hy
  have hm : π (s y) ∈ S := by rw [hs]; exact hy
  exact (congrArg H' (hs y).symm).trans (h' (s y) hm).symm

end LeanGeometry.Kahler
