module

public import LeanGeometry.Bridges.Kahler.PrimitiveCompactBound
public import LeanGeometry.Bridges.Kahler.PrimitiveVolumeWeight
public import LeanGeometry.Geometry.Kahler.PrimitiveDensityLimit
import LeanGeometry.Geometry.Kahler.PrimitiveMeasurable
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-! # Local L¹ convergence of collapsing volumes

The normalized Riemannian volume measures of the positive approximants
have locally integrable densities after projection. These converge in
local L¹ to the determinant of the weak base Levi matrix multiplied by
the same positive constant that normalizes every vertical pushforward.
The base may be any connected open set of finite volume.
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

/-- The volume limit in the regular base chart. The only bound on
the smooth forms is domination by a fixed positive metric over each
compact set. The lower bound by the pulled-back weak Hessian holds
almost everywhere. The constant is fixed by the vertical measure. -/
theorem exists_volume_density_limit (hw : IsPositiveForm w) [Nonempty X]
    (σ : Fin n ≃ Fin d ⊕ Fin r) (hd : 0 < d)
    (S T : Finset (Fin n)) (hS : S.card = d - 1) (hT : T.card = d)
    (u : X → V(d))
    (hu : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (u ∘ e.val.symm) z)
    (hs : ∀ (e : Chart n X) z, z ∈ e.val.target →
      Function.Surjective (fderiv ℂ (u ∘ e.val.symm) z))
    (B : Opens E) (hproper : ∀ K : Set E, IsCompact K → K ⊆ B → IsCompact ((q ∘ u) ⁻¹' K))
    (hrange : ∀ x, q (u x) ∈ B) (hconn : IsConnected (B : Set E))
    (hfin : MeasureTheory.volume (B : Set E) < ⊤)
    (b : E → ℝ) (β : E → Matrix (Fin d) (Fin d) ℂ)
    (hb : ContinuousOn b B) (hβ₀ : ∀ y ∈ B, (β y).PosSemidef)
    (hβ : ∀ v : V(d), let L := fun x ↦ 2 * (star v ⬝ᵥ (β x *ᵥ v)).re
      LocallyIntegrableOn L B MeasureTheory.volume ∧ ∀ η : 𝓓(B, ℝ),
        (∫ x, weakLevi η (q v) x * b x) = ∫ x, η x * L x)
    {ι : Type*} {l : Filter ι} (ε : ι → ℝ) (hε : ∀ j, 0 < ε j) (ht : Tendsto ε l (𝓝 0))
    (p : ι → FunR) (hp : ∀ j, IsPositiveForm (ε j • w + ddC n X (p j)))
    (hU : TendstoLocallyUniformly (fun j x ↦ p j x) (b ∘ q ∘ u) l)
    (hdom : ∀ j, ∀ᵐ x ∂μ(w,hw), ∃ (e : Chart n X) (z : V(n)),
      z ∈ e.val.target ∧ e.val.symm z = x ∧
      let R := LinearMap.toMatrix' (fderiv ℂ (u ∘ e.val.symm) z).toLinearMap
      (metricMatrix (ε j • w + ddC n X (p j)) e z - Rᴴ * β (q (u x)) * R).PosSemidef)
    (hupper : ∀ K : Set E, IsCompact K → K ⊆ B →
      ∃ W : ↥(closedForms n X), IsPositiveForm W ∧
        ∀ j (e : Chart n X) z, z ∈ e.val.target → q (u (e.val.symm z)) ∈ K →
          (metricMatrix W e z - metricMatrix (ε j • w + ddC n X (p j)) e z).PosSemidef) :
    let π := q ∘ u
    let Q := ∑ i, ddC n X (smoothProjectionSq u hu i)
    let A := fun j ↦ ε j • w + ddC n X (p j)
    let V₀ := fun j x ↦ (ε j ^ r)⁻¹ * horizontalMixedDensity w Q (A j) T x
    let ρ := MeasureTheory.volume.restrict (B : Set E)
    ∃ c : ℝ, 0 < c ∧
      (letI : MeasurableSpace X := borel X
       ∀ j, (μ(w,hw).withDensity (fun x ↦ ENNReal.ofReal (V₀ j x))).map π = ENNReal.ofReal c • ρ) ∧
      ∃ f : ι → E → ℝ,
        (∀ j, Measurable (f j) ∧ (∀ y, 0 ≤ f j y) ∧ LocallyIntegrableOn (f j) B ρ ∧
          (letI : MeasurableSpace X := borel X
           ENNReal.ofReal ((ε j ^ r)⁻¹) • (μ(A j,hp j)).map π =
             ρ.withDensity (fun y ↦ ENNReal.ofReal (f j y)))) ∧
        (∀ j, ∀ᵐ y ∂ρ, c * (β y).det.re ≤ f j y) ∧
        ∀ K : Set E, IsCompact K → K ⊆ B →
          Tendsto (fun j ↦ eLpNorm (f j - (fun y ↦ c * (β y).det.re)) 1 (ρ.restrict K))
            l (𝓝 0) := by
  intro π Q A V₀ ρ
  have : IsFiniteMeasureOnCompacts μ(w,hw) := riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  have : IsFiniteMeasure ρ := ⟨by simpa only [ρ,Measure.restrict_apply_univ] using hfin⟩
  obtain ⟨c,hc,hV,_,hmass⟩ := hw.exists_vertical_limit_of_dominance σ hd S T hS hT
    u hu hs B hproper hrange hconn hfin b β hb hβ₀ hβ ε hε ht p hp hU hdom
  refine ⟨c,hc,hV,?_⟩
  have hπ : Measurable π := by
    refine ((euclideanModelEquiv d).continuous.comp (f := u) ?_).measurable
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    let e := achart V(n) x
    have hx : x ∈ e.val.source := mem_chart_source _ _
    refine ((hu e _ (e.val.map_source hx)).continuousAt.comp (e.val.continuousAt hx)).congr ?_
    filter_upwards [e.val.open_source.mem_nhds hx] with y hy
    exact congrArg u (e.val.left_inv hy)
  let U := fun j x ↦ (ε j ^ r)⁻¹ * mixedDensity w (fun _ ↦ A j) x
  have hv (j : ι) : Continuous (V₀ j) ∧ ∀ x, 0 < V₀ j x := by
    obtain ⟨h₁,h₂⟩ := hw.vertical_density_pos σ T hT u hu hs _ (hp j)
    exact ⟨continuous_const.mul h₁,fun x ↦ mul_pos (inv_pos.mpr (pow_pos (hε j) _)) (h₂ x)⟩
  have hg : AEMeasurable (fun y ↦ (β y).det.re) ρ :=
    aemeasurable_det_of_lines B.isOpen.measurableSet (fun y hy ↦ (hβ₀ y hy).isHermitian)
      (fun v ↦ (hβ v).1)
  have hg₀ : ∀ᵐ y ∂ρ, 0 ≤ (β y).det.re :=
    (ae_restrict_mem B.isOpen.measurableSet).mono fun y hy ↦
      (Complex.nonneg_iff.mp (hβ₀ y hy).det_nonneg).1
  have hu' (j : ι) : Continuous (U j) := continuous_const.mul (hw.mixedDensity_continuous _)
  have hu₀ (j : ι) (x : X) : 0 ≤ U j x :=
    mul_nonneg (inv_nonneg.mpr (pow_nonneg (hε j).le _))
      (hw.mixedDensity_nonneg (fun _ ↦ A j) (fun _ e z hz ↦ ((hp j).posDef e hz).posSemidef) x)
  have h := exists_density_limit_of_vertical_error hπ hrange hproper hc.le
    (fun j ↦ (hv j).1) (fun j ↦ (hv j).2) hu' hu₀ hg hg₀ hV
    (fun K hk hkB ↦ by
      obtain ⟨W,hW,hb'⟩ := hupper K hk hkB
      exact hw.exists_volume_bound_on_compact σ hd S T hS hT u hu hs ε hε A hp
        (β ∘ π) (fun _ ↦ hβ₀ _ (hrange _)) hdom (hproper K hk hkB) W hW hb') hmass
  obtain ⟨f,hf,hlo,hlim⟩ := h
  refine ⟨f,fun j ↦ ?_,hlo,hlim⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hf j
  refine ⟨h₁,h₂,h₃,?_⟩
  unfold U A at h₄
  rw [hw.withDensity_mixed_const (hp j) (inv_nonneg.mpr (pow_nonneg (hε j).le _)),
    Measure.map_smul _ hπ.aemeasurable] at h₄
  exact h₄

end LeanGeometry.Kahler.IsPositiveForm
