module

public import LeanGeometry.Bridges.Kahler.PrimitiveVerticalTest
public import LeanGeometry.Bridges.Kahler.PrimitiveVolumeWeight
import LeanGeometry.Geometry.Kahler.PrimitivePushforward
import LeanGeometry.Geometry.Kahler.PrimitiveConstantMeasure
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-! # Normalized projected measures over a point

When the base has dimension zero the vertical mixed density has no
horizontal slots. Transgression of the top power against a compact
test on the base suffices. This includes zero-dimensional fibers.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA MeasureTheory Filter Set TopologicalSpace
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ComplexOrder Distributions Topology ENNReal

attribute [local instance] realEuclideanModel_manifold
variable {n r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)}
local notation "V(" k ")" => (Fin k → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯
local notation "E" => EuclideanSpace ℂ (Fin 0)
local notation "q" => euclideanModelEquiv 0
local notation "μ(" a "," h ")" =>
  riemannianVolumeMeasure (I := realEuclideanModel n) (M := X) (realMetricOfPositive a h)

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- All positive exact perturbations of positive multiples of the original
metric have the same normalized pushforward to a zero-dimensional base. -/
theorem exists_measure_eq_of_zero_base (hw : IsPositiveForm w) [Nonempty X]
    (σ : Fin n ≃ Fin 0 ⊕ Fin r)
    (u : X → V(0)) (B : Opens E)
    (hproper : ∀ K : Set E, IsCompact K → K ⊆ B → IsCompact ((q ∘ u) ⁻¹' K))
    (hrange : ∀ x, q (u x) ∈ B) :
    letI : MeasurableSpace X := borel X
    let π := q ∘ u
    ∃ c : ℝ, 0 < c ∧ μ(w,hw).map π = ENNReal.ofReal c • (MeasureTheory.volume.restrict B) ∧
      ∀ ε : ℝ, 0 < ε → ∀ p : FunR, ∀ hp : IsPositiveForm (ε • w + ddC n X p),
        ENNReal.ofReal ((ε ^ r)⁻¹) • μ(ε • w + ddC n X p,hp).map π = μ(w,hw).map π := by
  intro π
  have : IsFiniteMeasureOnCompacts μ(w,hw) := riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  have : μ(w,hw).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure _
  have hπ : Measurable π := by
    rw [show π = (fun _ ↦ 0) from funext fun _ ↦ Subsingleton.elim _ _]
    exact measurable_const
  have hsub : (B : Set E).Subsingleton := Set.subsingleton_of_subsingleton
  have hconn : IsConnected (B : Set E) := ⟨⟨_,hrange (Classical.arbitrary X)⟩,
    hsub.isPreconnected⟩
  have hfin : MeasureTheory.volume (B : Set E) < ⊤ :=
    hsub.finite.isCompact.measure_lt_top
  obtain ⟨ha,hk,htest⟩ := map_density_tests (ν := μ(w,hw)) hπ hrange hproper
    (continuous_const (y := (1 : ℝ))) (fun _ ↦ zero_le_one)
  simp only [ENNReal.ofReal_one,withDensity_const,one_smul,one_mul] at ha hk htest
  have hne : μ(w,hw).map π ≠ 0 := (Measure.map_ne_zero_iff hπ.aemeasurable).mpr (NeZero.ne _)
  have hder (v : E) (η : 𝓓(B, ℝ)) : (∫ x, fderiv ℝ η x v ∂μ(w,hw).map π) = 0 := by
    simp only [Subsingleton.elim v 0,map_zero,integral_zero]
  obtain ⟨c,hc,he⟩ := measure_eq_smul_restrict_of_derivatives hconn ha hne hk hder
    MeasureTheory.volume hfin
  refine ⟨c,hc,he,?_⟩
  intro ε hε p hp
  have : IsFiniteMeasure (MeasureTheory.volume.restrict (B : Set E)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hfin⟩
  have : IsFiniteMeasure (μ(w,hw).map π) := he.symm ▸ Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hu : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (u ∘ e.val.symm) z := by
    intro e z _
    rw [show u ∘ e.val.symm = (fun _ ↦ 0) from funext fun _ ↦ Subsingleton.elim _ _]
    exact contDiffAt_const
  have hs : ∀ (e : Chart n X) z, z ∈ e.val.target →
      Function.Surjective (fderiv ℂ (u ∘ e.val.symm) z) :=
    fun _ _ _ v ↦ ⟨0,Subsingleton.elim _ v⟩
  let A := ε • w + ddC n X p
  let W := fun x ↦ (ε ^ r)⁻¹ * mixedDensity w (fun _ ↦ A) x
  have hW : Continuous W := continuous_const.mul (hw.mixedDensity_continuous _)
  have hn (x : X) : 0 ≤ W x :=
    mul_nonneg (by positivity) (hw.mixedDensity_nonneg _ (fun _ e z hz ↦
      (hp.posDef e hz).posSemidef) x)
  obtain ⟨hb,_,ht⟩ := map_density_tests (ν := μ(w,hw)) hπ hrange hproper hW hn
  rw [← Measure.map_smul _ hπ.aemeasurable,← hw.withDensity_mixed_const hp (by positivity)]
  refine measure_eq_of_integral_test (B := B) hb ha (fun η ↦ (ht η).1) ?_
  intro η
  rw [(ht η).2,(htest η).2]
  simpa only [W,A,horizontalMixedDensity,Finset.card_empty,Nat.choose_zero_right,Nat.cast_one,
    one_mul,Finset.notMem_empty,ite_false,hw.mixedDensity_self] using
      hw.integral_normalized_vertical_eq σ ∅ rfl u hu hs η
        (hproper _ η.hasCompactSupport η.tsupport_subset) hε p hp

end LeanGeometry.Kahler.IsPositiveForm
