module

public import LeanGeometry.Bridges.Kahler.ShrinkerMeasureDescent
public import LeanGeometry.Geometry.Kahler.FiberFlow

/-! # Descending flows through the connected components of level sets -/

public section
namespace LeanGeometry.Kahler

open KAWA Set Function Topology
open scoped Manifold ContDiff
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {π : X → Y}

/-- A continuous flow carrying level sets into level sets descends uniquely
to their component quotient. Neither local connectedness nor any topology
on the set of values is required. -/
theorem existsUnique_flow_of_level_components {Z : Type*}
    (Φ : Flow ℝ X) (hπ : IsQuotientMap π) (H : X → Z)
    (hcomp : ∀ x, π ⁻¹' {π x} = connectedComponentIn (H ⁻¹' {H x}) x)
    (hH : ∀ t x y, H x = H y → H (Φ t x) = H (Φ t y)) :
    ∃! Ψ : Flow ℝ Y, ∀ t x, π (Φ t x) = Ψ t (π x) := by
  apply existsUnique_quotient_flow Φ hπ
  intro t x y hxy
  have hy : y ∈ connectedComponentIn (H ⁻¹' {H x}) x := by
    rw [← hcomp]
    exact hxy.symm
  have hmap : Φ t '' (H ⁻¹' {H x}) ⊆ H ⁻¹' {H (Φ t x)} := by
    rintro _ ⟨z,hz,rfl⟩
    exact hH t z x hz
  have him := (Φ.continuous_toFun t).continuousOn.mapsTo_connectedComponentIn
    (show x ∈ H ⁻¹' {H x} from rfl) hy
  have hs := connectedComponentIn_mono (Φ t x) hmap him
  rw [← hcomp] at hs
  exact Eq.symm hs

/-- Homogeneous complex coordinates on the component quotient provide an
equivariant flow with holomorphic germs and invariant regular sets, even
if the coordinate map is many-to-one. -/
theorem IsPositiveForm.existsUnique_homogeneous_component_flow
    {n m : ℕ} [ChartedSpace V(n) X] [IsManifold I(n) ω X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯}
    (hw : IsPositiveForm w)
    (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hΦ : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source → DifferentiableAt ℂ (q.val ∘ Φ t ∘ e.val.symm) z)
    (hπ : IsQuotientMap π) {i : Y → V(m)}
    (hcomp : ∀ x, π ⁻¹' {π x} = connectedComponentIn ((i ∘ π) ⁻¹' {i (π x)}) x)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((i ∘ π) ∘ e.val.symm) z)
    (c : Fin m → ℂ)
    (hRate : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ j,
      fderiv ℂ ((i ∘ π) ∘ e.val.symm) z (hw.chartGradient f e z) j =
        c j * i (π (e.val.symm z)) j) :
    ∃! Ψ : Flow ℝ Y, (∀ t x, π (Φ t x) = Ψ t (π x)) ∧
      (∀ t y, i (Ψ t y) = diagonalFlow c t (i y)) ∧
      (∀ t y, HasHolomorphicGerm i (Ψ t) y) ∧ ∀ k, IsInvariant Ψ (regularValues n k π i) := by
  have hi : ContMDiff I(n) I(m) ω (i ∘ π) := by
    intro x
    rw [contMDiffAt_iff_source, ModelWithCorners.range_eq_univ,
      contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt]
    exact hh (achart V(n) x) _ ((chartAt V(n) x).map_source (mem_chart_source _ _))
  have hdiag := hw.diagonalFlow_equivariant_of_gradient Φ hγ hi c hRate
  obtain ⟨Ψ, heq, hu⟩ := existsUnique_flow_of_level_components Φ hπ (i ∘ π) hcomp
    (fun t x y hxy ↦ by rw [hdiag, hdiag, hxy])
  exact ⟨Ψ, ⟨heq, hw.homogeneous_base_flow_of_equivariant Φ hγ hΦ hπ.continuous hπ.surjective
    hh c hRate Ψ heq⟩, fun Ψ' hΨ' ↦ hu Ψ' hΨ'.1⟩

end LeanGeometry.Kahler
