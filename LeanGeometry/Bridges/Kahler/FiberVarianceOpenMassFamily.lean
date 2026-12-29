module

public import LeanGeometry.Bridges.Kahler.FiberVarianceOpenMass
public import LeanGeometry.Bridges.Kahler.FiberVarianceOpenFamily

/-! # Real masses in a family of adapted fibers -/

public section
namespace LeanGeometry.Kahler

open KAWA Complex Set MeasureTheory TopologicalSpace
open scoped ContDiff Manifold ENNReal

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)

/-- In the regular preimage of a coordinate set, a fiber is nonempty
exactly when its base point belongs to the coordinate set. -/
theorem nonempty_regular_open_fiber_iff {m : ℕ} {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {π : X → Y} (honto : Function.Surjective π)
    (g : OpenPartialHomeomorph Y V(m)) (B : Set E(m)) (U : Opens X)
    (hB : ∀ y ∈ B, (euclideanModelEquiv m).symm y ∈ g.target)
    (hU : ∀ x, x ∈ U ↔ π x ∈ g.source ∧ euclideanModelEquiv m (g (π x)) ∈ B)
    (y : E(m)) : Nonempty {x : U // g (π x.val) = (euclideanModelEquiv m).symm y} ↔ y ∈ B := by
  constructor
  · rintro ⟨⟨x, hx⟩⟩
    have hy := ((hU x.val).1 x.property).2
    rwa [hx, (euclideanModelEquiv m).apply_symm_apply] at hy
  · intro hy
    obtain ⟨x, hx⟩ := honto (g.symm ((euclideanModelEquiv m).symm y))
    have hs : π x ∈ g.source := by
      rw [hx]
      exact g.map_target (hB y hy)
    have hg : g (π x) = (euclideanModelEquiv m).symm y := by
      rw [hx, g.right_inv (hB y hy)]
    have hxU : x ∈ U := (hU x).2 ⟨hs, by rwa [hg, (euclideanModelEquiv m).apply_symm_apply]⟩
    exact ⟨⟨⟨x, hxU⟩, hg⟩⟩

namespace IsKahlerRicciShrinker

variable {n m d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace V(n) X] [IsManifold I(n) ω X] [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {φ : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}

private local instance {U : Opens X} {q : U → V(m)} {z : V(m)} :
    MeasurableSpace {p : U // q p = z} := borel _

/-- A family of adapted compact fibers gives a real mass density with
pointwise support and log concavity, and the nonnegative integral formula
used by the projected measure. -/
theorem scalarTransport_open_fiber_family_mass (hs : IsKahlerRicciShrinker w φ a)
    (U : Opens X) [Nonempty U] (q : U → V(m)) (B : Set E(m)) {P : V(n) ≃L[ℂ] (V(m) × V(d))}
    (c : ∀ y : E(m), ChartedSpace V(d) {p // q p = (euclideanModelEquiv m).symm y})
    (A : ∀ y, letI := c y
      Chart d {p // q p = (euclideanModelEquiv m).symm y} → OpenPartialHomeomorph U V(n))
    (hFam : ∀ y, letI := c y
      IsManifold I(d) ω {p // q p = (euclideanModelEquiv m).symm y} ∧
      CompactSpace {p // q p = (euclideanModelEquiv m).symm y} ∧
      PreconnectedSpace {p // q p = (euclideanModelEquiv m).symm y} ∧
      ∀ e, IsFiberSlice q ((euclideanModelEquiv m).symm y) P (A y e) e.val)
    (hNonempty : ∀ y, Nonempty {p // q p = (euclideanModelEquiv m).symm y} ↔ y ∈ B)
    (μ : ∀ y : E(m), @Measure {p // q p = (euclideanModelEquiv m).symm y} (borel _))
    (hμ : ∀ y, letI := c y
      letI := (hFam y).1
      letI := (hFam y).2.1
      letI := (hFam y).2.2.1
      let hA := (hFam y).2.2.2
      μ y = (hs.openFiberMetric_positive U (A y) hA).measureOfVolume
        (inducedFiberVolume (positive_restrictClosed hs.positive U).volume (A y) hA))
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn φ (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    (hR : ∀ (g : Chart n X) z, z ∈ g.val.target →
      ∀ v, 0 ≤ hs.positive.ricci.val g z ![v, I • v]) (C : ℝ) (hC : 0 < C) :
    let ρ (t : ℝ) := hs.positive.scalarTransport Φ (a * d) t
    let M (t : ℝ) (y : E(m)) := C * ∫ x, ρ t x.val.val ∂(μ y)
    ∀ y, ConcaveOn ℝ (Ici 0) (fun t ↦ Real.log (M t y)) ∧ ∀ t,
      Integrable (fun x ↦ ρ t x.val.val) (μ y) ∧ 0 ≤ M t y ∧
        (y ∈ B → 0 < M t y) ∧ (y ∉ B → M t y = 0) ∧
        ENNReal.ofReal C * (∫⁻ x, ENNReal.ofReal (ρ t x.val.val) ∂(μ y)) = ENNReal.ofReal (M t y) := by
  intro ρ M y
  let _ := c y
  have hy := hFam y
  let := hy.1
  let := hy.2.1
  let := hy.2.2.1
  let hA := hy.2.2.2
  have h := hs.scalarTransport_open_fiber_mass U (A y) hA
    (hs.openFiberMetric_positive U (A y) hA) Φ hγ hreg hR C hC
  dsimp only at h
  rw [← hμ y] at h
  refine ⟨h.1, fun t ↦ ?_⟩
  obtain ⟨hi, hn, hp, hz, he⟩ := h.2 t
  exact ⟨hi, hn, fun hy ↦ hp ((hNonempty y).2 hy),
    fun hy ↦ hz ⟨fun x ↦ hy ((hNonempty y).1 ⟨x⟩)⟩, he⟩

end IsKahlerRicciShrinker
end LeanGeometry.Kahler
