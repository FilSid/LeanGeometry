module

public import LeanGeometry.Bridges.Kahler.PrimitiveVolumeLimit
public import LeanGeometry.Geometry.Kahler.PrimitiveConcavity
public import LeanGeometry.Geometry.Kahler.PrimitiveSaturation
import LeanGeometry.Geometry.Kahler.PrimitiveCancellation
import LeanGeometry.Geometry.Kahler.PrimitiveMeasurable

/-! # Saturation from log-concavity of the projected volumes

On a connected regular base chart the normalized densities converge
in local L¹ to a fixed multiple of the weak Levi determinant. Concavity
of the logarithms then identifies the projected measures for every
nonnegative time. At time zero the same constant appears in the
vertical measure, forcing equality almost everywhere upstairs.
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

/-- Local volume rigidity with a.e. positive limiting determinant. The
density representatives in the concavity hypothesis may be chosen
independently of those used to prove local L¹ convergence. -/
theorem exists_volume_saturation (hw : IsPositiveForm w) [Nonempty X]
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
    (ε : ℝ → ℝ) (hε : ∀ j, 0 < ε j) (ht : Tendsto ε atTop (𝓝 0))
    (p : ℝ → FunR) (hp : ∀ j, IsPositiveForm (ε j • w + ddC n X (p j)))
    (hU : TendstoLocallyUniformly (fun j x ↦ p j x) (b ∘ q ∘ u) atTop)
    (hdom : ∀ j, ∀ᵐ x ∂μ(w,hw), ∃ (e : Chart n X) (z : V(n)),
      z ∈ e.val.target ∧ e.val.symm z = x ∧
      let R := LinearMap.toMatrix' (fderiv ℂ (u ∘ e.val.symm) z).toLinearMap
      (metricMatrix (ε j • w + ddC n X (p j)) e z - Rᴴ * β (q (u x)) * R).PosSemidef)
    (hupper : ∀ K : Set E, IsCompact K → K ⊆ B →
      ∃ W : ↥(closedForms n X), IsPositiveForm W ∧
        ∀ j (e : Chart n X) z, z ∈ e.val.target → q (u (e.val.symm z)) ∈ K →
          (metricMatrix W e z - metricMatrix (ε j • w + ddC n X (p j)) e z).PosSemidef)
    (hε₀ : ε 0 = 1) (hp₀ : ε 0 • w + ddC n X (p 0) = w)
    (hdet : ∀ᵐ y ∂MeasureTheory.volume.restrict (B : Set E), 0 < (β y).det.re)
    (f : ℝ → E → ℝ)
    (hf : ∀ s ≥ 0, AEMeasurable (f s) (MeasureTheory.volume.restrict (B : Set E)))
    (hlog : ∀ᵐ y ∂MeasureTheory.volume.restrict (B : Set E),
      ConcaveOn ℝ (Ici 0) (fun s ↦ Real.log (f s y)))
    (hvol : letI : MeasurableSpace X := borel X
            ∀ s ≥ 0, ENNReal.ofReal ((ε s ^ r)⁻¹) •
                μ(ε s • w + ddC n X (p s),hp s).map (q ∘ u) =
              (MeasureTheory.volume.restrict (B : Set E)).withDensity
                (fun y ↦ ENNReal.ofReal (f s y))) :
    let π := q ∘ u
    let Q := ∑ i, ddC n X (smoothProjectionSq u hu i)
    let ρ := MeasureTheory.volume.restrict (B : Set E)
    (∃ c : ℝ, 0 < c ∧
      (letI : MeasurableSpace X := borel X
       (μ(w,hw).withDensity (fun x ↦ ENNReal.ofReal (horizontalMixedDensity w Q w T x))).map π =
         ENNReal.ofReal c • ρ) ∧
      (letI : MeasurableSpace X := borel X
       ∀ s ≥ 0, ENNReal.ofReal ((ε s ^ r)⁻¹) • μ(ε s • w + ddC n X (p s),hp s).map π =
         ρ.withDensity (fun y ↦ ENNReal.ofReal (c * (β y).det.re)))) ∧
    ∀ᵐ x ∂μ(w,hw), horizontalMixedDensity w Q w T x * (β (π x)).det.re = 1 := by
  intro π Q ρ
  have : IsFiniteMeasure ρ := ⟨by simpa only [ρ,Measure.restrict_apply_univ] using hfin⟩
  obtain ⟨c,hc,hV,F,hF,hlo,hlim⟩ := hw.exists_volume_density_limit σ hd S T hS hT
    u hu hs B hproper hrange hconn hfin b β hb hβ₀ hβ ε hε ht p hp hU hdom hupper
  have hπ : Measurable π := by
    refine ((euclideanModelEquiv d).continuous.comp (f := u) ?_).measurable
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    let e := achart V(n) x
    have hx : x ∈ e.val.source := mem_chart_source _ _
    refine ((hu e _ (e.val.map_source hx)).continuousAt.comp (e.val.continuousAt hx)).congr ?_
    filter_upwards [e.val.open_source.mem_nhds hx] with y hy
    exact congrArg u (e.val.left_inv hy)
  have hg : AEMeasurable (fun y ↦ (β y).det.re) ρ :=
    aemeasurable_det_of_lines B.isOpen.measurableSet (fun y hy ↦ (hβ₀ y hy).isHermitian)
      (fun v ↦ (hβ v).1)
  have he (s : ℝ) (h : 0 ≤ s) : ENNReal.ofReal ((ε s ^ r)⁻¹) •
      μ(ε s • w + ddC n X (p s),hp s).map π =
        ρ.withDensity (fun y ↦ ENNReal.ofReal (c * (β y).det.re)) := by
    refine (hvol s h).trans (withDensity_eq_of_local_concavity B.isOpen
      (ae_restrict_mem B.isOpen.measurableSet) hf (f := F) (fun t _ ↦ (hF t).1.aemeasurable)
      (aemeasurable_const.mul hg) (fun t ht ↦ (hvol t ht).symm.trans (hF t).2.2.2)
      (hdet.mono fun _ hx ↦ mul_pos hc hx) (fun t _ ↦ hlo t) hlog hlim h)
  have hi : (ε 0 ^ r)⁻¹ = 1 := by rw [hε₀,one_pow,inv_one]
  have hv : (μ(w,hw).withDensity (fun x ↦ ENNReal.ofReal (horizontalMixedDensity w Q w T x))).map π =
      ENNReal.ofReal c • ρ := by
    simpa only [hp₀,hi,one_mul] using hV 0
  refine ⟨⟨c,hc,hv,he⟩,?_⟩
  have h₀ : μ(w,hw).map π = ρ.withDensity (fun y ↦ ENNReal.ofReal (c * (β y).det.re)) := by
    have hμ : μ(ε 0 • w + ddC n X (p 0),hp 0) = μ(w,hw) := by congr 2
    simpa only [hμ,hi,ENNReal.ofReal_one,one_smul] using he 0 le_rfl
  obtain ⟨hm,hp'⟩ := hw.vertical_density_pos σ T hT u hu hs w hw
  refine ae_mul_eq_one_of_map_density hπ hm.measurable (fun _ ↦ (hp' _).le) hc.le hv hg h₀ ?_
  filter_upwards [hdom 0] with x hx
  obtain ⟨e,z,hz,rfl,hle⟩ := hx
  rw [hp₀] at hle
  exact hw.vertical_mul_det_mem_Icc σ hd S T hS hT u hu hs e hz _ (hβ₀ _ (hrange _)) hle

end LeanGeometry.Kahler.IsPositiveForm
