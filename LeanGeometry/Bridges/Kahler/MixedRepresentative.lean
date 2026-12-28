module

public import LeanGeometry.Bridges.Kahler.MixedStokes
import LeanGeometry.Geometry.Kahler.LocalRepresentative

/-! # Regular mixed tests of an almost-everywhere potential

Only a smooth representative on the potential neighbourhood is needed.
Localize before applying Stokes. Both test densities vanish away from
the same compact support.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Matrix MeasureTheory Filter Set
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ComplexOrder Topology

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (n + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms (n + 1) X)}
local notation "V" => (Fin (n + 1) → ℂ)
local notation "J" => realEuclideanModel (n + 1)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
local notation "μ(" a "," h ")" =>
  riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive a h)

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- The weak mixed identity for the initial representative follows
from the local Hessian equation of any smooth representative. -/
theorem integral_mixed_of_representative (hw : IsPositiveForm w)
    (B : Fin n → ↥(closedForms (n + 1) X))
    (hB : ∀ i (e : Chart (n + 1) X) z, z ∈ e.val.target → (metricMatrix (B i) e z).PosSemidef)
    {U : Set X} (hU : IsOpen U) (ψ g : X → ℝ)
    (ha : letI : MeasurableSpace X := borel X
      ψ =ᵐ[μ(w,hw).restrict U] g)
    (hg : ∀ (e : Chart (n + 1) X) z, z ∈ e.val.target → e.val.symm z ∈ U →
      ContDiffAt ℝ ∞ (g ∘ e.val.symm) z ∧ localDDC (g ∘ e.val.symm) z = w.val e z)
    (t : FunR) (ht : HasCompactSupport t) (hs : tsupport t ⊆ U) :
    (∫ x, ψ x * mixedDensity w (Fin.cons (ddC _ X t) B) x ∂μ(w,hw)) =
      ∫ x, t x * mixedDensity w (Fin.cons w B) x ∂μ(w,hw) := by
  obtain ⟨p,_,he⟩ := exists_smooth_localization hU ht.isCompact hs g
    (n := n + 1) (fun e z hz hx ↦ (hg e z hz hx).1)
  refine Eq.trans ?_ ((hw.integral_mixedDensity_ddC_comm B hB t p ht).symm.trans ?_)
  · apply integral_congr_ae
    change ψ =ᵐ[μ(w,hw).restrict U] g at ha
    rw [EventuallyEq,ae_restrict_iff' hU.measurableSet] at ha
    filter_upwards [ha] with x hx
    by_cases hm : x ∈ tsupport t
    · rw [hx (hs hm),(he x hm).self_of_nhds]
    rw [mixedDensity_ddC_eq_zero B w _ hm,mul_zero,mul_zero]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ tsupport t
  · let e := achart V x
    have he' : x ∈ e.val.source := mem_chart_source _ _
    have hz := e.val.map_source he'
    have hy : e.val.symm (e.val x) ∈ U := by rw [e.val.left_inv he']; exact hs hx
    have hm : p ∘ e.val.symm =ᶠ[𝓝 (e.val x)] g ∘ e.val.symm := by
      have h := (e.val.continuousAt_symm hz).tendsto
      rw [e.val.left_inv he'] at h
      exact h.eventually (he x hx)
    have hq : (fun i ↦ metricMatrix
        ((Fin.cons (ddC _ X p) B : Fin (n + 1) → ↥(closedForms (n + 1) X)) i) e (e.val x)) =
        (fun i ↦ metricMatrix
          ((Fin.cons w B : Fin (n + 1) → ↥(closedForms (n + 1) X)) i) e (e.val x)) := by
      funext i
      refine Fin.cases ?_ (fun k ↦ ?_) i
      · simp only [Fin.cons_zero,metricMatrix,ddC_apply _ e hz,localDDC_congr hm,(hg e _ hz hy).2]
      · simp only [Fin.cons_succ]
    rw [mixedDensity_apply,mixedDensity_apply,hq]
  rw [show t x = 0 from (notMem_tsupport_iff_eventuallyEq.mp hx).self_of_nhds,zero_mul,zero_mul]

end LeanGeometry.Kahler.IsPositiveForm
