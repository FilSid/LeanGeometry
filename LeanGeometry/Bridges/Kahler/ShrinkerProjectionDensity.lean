module

public import LeanGeometry.Bridges.Kahler.PrimitiveCriterion
public import LeanGeometry.Bridges.Kahler.FiberVarianceOpenMassFamily
import LeanGeometry.Bridges.Kahler.FiberVarianceOpenFamily
import LeanGeometry.Bridges.Kahler.PrimitiveMaximalVolumeGlobal
import LeanGeometry.Bridges.Kahler.PrimitiveFibers

/-! # Concave projection densities on regular balls

Choose a common horizontal splitting on the entire inverse image of the
ball. Disintegration then uses one positive constant for every chart and
time. The real representatives come from the compact fiber integrals.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Set Filter Function MeasureTheory IsManifold TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)

private theorem real_density_on_restrict {Y : Type*} [MeasurableSpace Y] {B : Set Y}
    {μ ν : Measure Y} {D : Y → ℝ≥0∞} {M : Y → ℝ}
    (hB : MeasurableSet B) (h : AEMeasurable D ν) (he : μ = ν.withDensity D)
    (hn : ∀ y, 0 ≤ M y) (hs : ∀ y, y ∉ B → M y = 0) (hd : ∀ y, D y = ENNReal.ofReal (M y)) :
    AEMeasurable M (ν.restrict B) ∧
      μ = (ν.restrict B).withDensity (fun y ↦ ENNReal.ofReal (M y)) := by
  have ht : (fun y ↦ (D y).toReal) = M := by
    funext y
    rw [hd, ENNReal.toReal_ofReal (hn y)]
  refine ⟨ht ▸ h.ennreal_toReal.restrict, ?_⟩
  rw [he, ← withDensity_indicator hB]
  congr 1
  funext y
  by_cases hy : y ∈ B
  · rw [indicator_of_mem hy, hd]
  rw [indicator_of_notMem hy, hd, hs y hy, ENNReal.ofReal_zero]

variable {n m d : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace V(n) X] [IsManifold I(n) ω X] [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {φ : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}
    {π : X → Y} {i : Y → V(m)}

/-- A proper holomorphic projection with connected regular fibers has the
concave normalized volume densities required for horizontal rigidity. -/
theorem IsKahlerRicciShrinker.hasConcaveProjectionDensities_of_regular_fibers
    (hs : IsKahlerRicciShrinker w φ a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn φ (fun t ↦ Φ t x) univ)
    (hπ : IsProperMap π) (honto : Surjective π)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((i ∘ π) ∘ e.val.symm) z)
    (hC : ∀ y ∈ regularValues n d π i, IsPreconnected (π ⁻¹' {y})) :
    HasConcaveProjectionDensities hs.positive
      (hs.positive.scalarTransport Φ (a * (n - d : ℕ))) π i d := by
  obtain ⟨Ψ, -, hΨ, hreg⟩ := hs.exists_gradient_flow hR
  have he := hs.positive.gradient_flow_eq φ Φ Ψ hγ hΨ
  subst Ψ
  intro g B U hU₀ hUσ _ hB hU
  let hw := positive_restrictClosed hs.positive U
  let q := fun x : U ↦ g (π x.val)
  let F (y : E(d)) := {x : U // q x = (euclideanModelEquiv d).symm y}
  obtain ⟨hq, -, P, z, c, A, hz, hf⟩ :=
    exists_regular_open_fiber_family hπ hh hC g B U hB hU hw.volume
  let : MeasurableSpace U := borel U
  let : BorelSpace U := ⟨rfl⟩
  let : ∀ y, ChartedSpace V(n - d) (F y) := c
  let : ∀ y, IsManifold I(n - d) ω (F y) := fun y ↦ (hf y).1
  let : ∀ y, CompactSpace (F y) := fun y ↦ (hf y).2.1
  let : ∀ y, SigmaCompactSpace (F y) := fun _ ↦ inferInstance
  let : ∀ y, T2Space (F y) := fun _ ↦ inferInstance
  let : ∀ y, MeasurableSpace (F y) := fun _ ↦ borel _
  have hA (y : E(d)) : ∀ e, IsFiberSlice q ((euclideanModelEquiv d).symm y) P (A y e) e.val :=
    (hf y).2.2.2.2.2
  let wf := fun y ↦ fiberMetric hw.volume (A y) (hA y) (primitiveOn U φ) a
  have hwf (y : E(d)) : IsPositiveForm (wf y) := hs.openFiberMetric_positive U (A y) (hA y)
  obtain ⟨C, hC₀, hdis⟩ :=
    exists_fiber_disintegration P q hq.measurable A hA (restrictClosed w U) hw wf hwf z hz
  let μ := fun y ↦ (hwf y).measureOfVolume (inducedFiberVolume hw.volume (A y) (hA y))
  have hmass := hs.scalarTransport_open_fiber_family_mass U q (B : Set _) c A
    (P := P) (fun y ↦ ⟨(hf y).1, (hf y).2.1, (hf y).2.2.1, hA y⟩)
    (nonempty_regular_open_fiber_iff honto g B U (fun y hy ↦ (hB y hy).1) hU)
    μ (fun _ ↦ rfl) Φ hγ hreg hR C hC₀
  let ρ := hs.positive.scalarTransport Φ (a * (n - d : ℕ))
  let M (t : ℝ) (y : E(d)) := C * ∫ x, ρ t x.val.val ∂(μ y)
  have hc := (hs.positive.scalarTransport_spec hs.equation Φ hγ hreg (n - d)).1
  have hp (t : ℝ) : AEMeasurable (M t) (volume.restrict (B : Set E(d))) ∧
      ((hw.measureOfVolume hw.volume).withDensity (fun x ↦ ENNReal.ofReal (ρ t x.val))).map
        (fun x : U ↦ euclideanModelEquiv d (q x)) =
        (volume.restrict (B : Set E(d))).withDensity (fun y ↦ ENNReal.ofReal (M t y)) := by
    let k : U → ℝ × X := fun x ↦ (t, x.val)
    have hk : Continuous k := continuous_const.prodMk continuous_subtype_val
    have hcont : Continuous (Function.uncurry ρ ∘ k) := hc.comp hk
    have hρ : Measurable (fun x : U ↦ ENNReal.ofReal (ρ t x.val)) :=
      hcont.measurable.ennreal_ofReal
    obtain ⟨hD, hmap⟩ := hdis hw.volume _ hρ
    exact real_density_on_restrict (M := M t) B.isOpen.measurableSet hD hmap
      (fun y ↦ ((hmass y).2 t).2.1)
      (fun y ↦ ((hmass y).2 t).2.2.2.1) (fun y ↦ ((hmass y).2 t).2.2.2.2)
  simp only [hw.measureOfVolume_volume] at hp
  exact ⟨M, fun t _ ↦ (hp t).1, ae_of_all _ (fun y ↦ (hmass y).1), fun t _ ↦ (hp t).2⟩

end LeanGeometry.Kahler
