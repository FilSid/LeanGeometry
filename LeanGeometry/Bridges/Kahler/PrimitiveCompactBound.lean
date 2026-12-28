module

public import LeanGeometry.Geometry.Kahler.PrimitiveDeterminant
public import LeanGeometry.Geometry.Kahler.PrimitiveVerticalPositive
public import LeanGeometry.Bridges.Kahler.PrimitiveMassLimit

/-! # Local volume error bound on the total space

On a compact subset the smooth ratio of background horizontal
densities has a finite upper bound. Apply the pointwise determinant
estimate in any chart witnessing domination of the base Hessian.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Matrix MeasureTheory Filter Set TopologicalSpace
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ComplexOrder Distributions Topology ENNReal

attribute [local instance] realEuclideanModel_manifold
variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)}
local notation "V(" k ")" => (Fin k → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯
local notation "E" => EuclideanSpace ℂ (Fin d)
local notation "q" => euclideanModelEquiv d
local notation "μ(" a "," h ")" =>
  riemannianVolumeMeasure (I := realEuclideanModel n) (M := X) (realMetricOfPositive a h)

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- The normalized full volume error is nonnegative and controlled by
the first residual trace on any compact set with a common smooth metric
upper bound. -/
theorem exists_volume_bound_on_compact (hw : IsPositiveForm w)
    (σ : Fin n ≃ Fin d ⊕ Fin r) (hd : 0 < d)
    (S T : Finset (Fin n)) (hS : S.card = d - 1) (hT : T.card = d)
    (u : X → V(d))
    (hu : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (u ∘ e.val.symm) z)
    (hs : ∀ (e : Chart n X) z, z ∈ e.val.target →
      Function.Surjective (fderiv ℂ (u ∘ e.val.symm) z))
    {ι : Type*} (ε : ι → ℝ) (hε : ∀ j, 0 < ε j)
    (A : ι → ↥(closedForms n X)) (hA : ∀ j, IsPositiveForm (A j))
    (β : X → Matrix (Fin d) (Fin d) ℂ) (hβ : ∀ x, (β x).PosSemidef)
    (hdom : ∀ j, ∀ᵐ x ∂μ(w,hw), ∃ (e : Chart n X) (z : V(n)),
      z ∈ e.val.target ∧ e.val.symm z = x ∧
      let R := LinearMap.toMatrix' (fderiv ℂ (u ∘ e.val.symm) z).toLinearMap
      (metricMatrix (A j) e z - Rᴴ * β x * R).PosSemidef)
    {K : Set X} (hK : IsCompact K)
    (W : ↥(closedForms n X)) (hW : IsPositiveForm W)
    (hupper : ∀ j (e : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ K →
      (metricMatrix W e z - metricMatrix (A j) e z).PosSemidef) :
    let Q := ∑ i, ddC n X (smoothProjectionSq u hu i)
    let V₀ := fun j x ↦ (ε j ^ r)⁻¹ * horizontalMixedDensity w Q (A j) T x
    let m := fun j x ↦ (ε j ^ r)⁻¹ * horizontalMixedDensity w Q (A j) S x -
      V₀ j x * (β x).trace.re
    let a := fun j x ↦ (ε j ^ r)⁻¹ * mixedDensity w (fun _ ↦ A j) x -
      V₀ j x * (β x).det.re
    ∃ L : ℝ, 0 ≤ L ∧ ∀ j, ∀ᵐ x ∂μ(w,hw), x ∈ K →
      0 ≤ a j x ∧ a j x ≤ L * m j x := by
  intro Q V₀ m a
  obtain ⟨hv,hv₀⟩ := hw.vertical_density_pos σ T hT u hu hs W hW
  have hg : Continuous (horizontalMixedDensity w Q W S) :=
    continuous_const.mul (hw.mixedDensity_continuous _)
  have hc := hg.div hv (fun x ↦ (hv₀ x).ne')
  obtain ⟨C,hC⟩ := hK.bddAbove_image hc.continuousOn
  obtain ⟨L,hL,hbound⟩ := hw.exists_det_error_le_trace σ hd S T hS hT u hu W hW C
  refine ⟨L,hL,fun j ↦ ?_⟩
  filter_upwards [hdom j] with x hx hk
  obtain ⟨e,z,hz,rfl,h⟩ := hx
  exact hbound e z hz (hs e z hz) (A j) (hA j) _ (hβ _) h (hupper j e z hz hk)
    ((div_le_iff₀ (hv₀ _)).mp (hC (mem_image_of_mem _ hk))) _ (hε j)

end LeanGeometry.Kahler.IsPositiveForm
