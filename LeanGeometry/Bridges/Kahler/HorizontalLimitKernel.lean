module

public import LeanGeometry.Geometry.Kahler.ChartRepresentative
public import LeanGeometry.Geometry.Kahler.PrimitiveMatrix
public import LeanGeometry.Geometry.Kahler.RicciShrinker
import Mathlib.LinearAlgebra.Trace
import LeanGeometry.Bridges.Kahler.GlobalMonotonicity
import LeanGeometry.Bridges.Kahler.PrimitiveFibers
import LeanGeometry.Bridges.Kahler.ShrinkerHomogeneousBound

/-! # The differential kernel of the limiting projection

A differential controlled by the rescaled metrics kills every vector
annihilated by the smooth limiting projection. An almost everywhere
identification of the limit is sufficient. At full rank and with matching
trace, the differential and the projection have the same kernel.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Filter MeasureTheory Set
open scoped ContDiff Manifold Topology ComplexOrder Matrix.Norms.Elementwise

variable {n m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- A continuous field of linear maps factors through the smooth limiting projection
if its squared norm is controlled by the limiting quadratic forms almost everywhere. -/
theorem IsPositiveForm.apply_mulVec_projection_eq_of_ae_tendsto (hw : IsPositiveForm w)
    (p : FunR) (e : Chart n X) {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (D : V → V →L[ℂ] F) (hD : ContinuousOn D e.val.target)
    (A : V → ι → M) (l : Filter ι) [l.NeBot]
    (hlim : ∀ᵐ y ∂MeasureTheory.volume.restrict (potentialDomain e ⊤),
      Tendsto (A (S y)) l (𝓝 (metricMatrix (ddC n X p) e (S y))))
    (hbound : ∀ᵐ y ∂MeasureTheory.volume.restrict (potentialDomain e ⊤), ∀ v, ∃ C : ℝ, ∀ᶠ t in l,
      ‖D (S y) v‖ ^ 2 ≤ C * (star v ⬝ᵥ (A (S y) t *ᵥ v)).re)
    (hP : ∀ᵐ y ∂MeasureTheory.volume.restrict (potentialDomain e ⊤),
      let P := (metricMatrix w e (S y))⁻¹ * metricMatrix (ddC n X p) e (S y)
      P ^ 2 = P) :
    ∀ z ∈ e.val.target, ∀ v,
      D z (((metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z) *ᵥ v) = D z v := by
  let U := potentialDomain e ⊤
  let B := metricMatrix (ddC n X p) e
  let P (z : V) := (metricMatrix w e z)⁻¹ * B z
  have hcont : ContinuousOn P e.val.target := by
    intro z hz
    have hi : ContinuousAt Ring.inverse (metricMatrix w e z).det := by
      simp only [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (hw.posDef e hz).det_pos.ne'
    have hg := (continuousAt_matrix_inv _ hi).comp (metricMatrix_smooth w e hz).continuousAt
    exact (hg.mul (metricMatrix_smooth (ddC n X p) e hz).continuousAt).continuousWithinAt
  intro z hz v
  have hmap : MapsTo S U e.val.target := fun _ hy ↦ hy.1
  have hm : T z ∈ U :=
    ⟨show S (T z) ∈ e.val.target by rwa [ContinuousLinearEquiv.symm_apply_apply], trivial⟩
  have hc : Continuous (fun G : M ↦ G *ᵥ v) :=
    continuous_id.matrix_mulVec continuous_const
  have he : (fun y ↦ D (S y) (P (S y) *ᵥ v)) =ᵐ[MeasureTheory.volume.restrict U]
      fun y ↦ D (S y) v := by
    filter_upwards [hlim, hbound, hP, ae_restrict_mem U.isOpen.measurableSet]
      with y ht hb hp hy
    have hAP : metricMatrix w e (S y) * P (S y) = B (S y) :=
      (metricMatrix w e (S y)).mul_nonsing_inv_cancel_left _
        (isUnit_iff_ne_zero.mpr (hw.posDef e hy.1).det_pos.ne')
    have hBP : B (S y) * P (S y) = B (S y) := by
      change P (S y) ^ 2 = P (S y) at hp
      rw [← hAP, Matrix.mul_assoc, ← sq, hp]
    let u := v - P (S y) *ᵥ v
    have hu : B (S y) *ᵥ u = 0 := by
      change B (S y) *ᵥ (v - P (S y) *ᵥ v) = 0
      rw [mulVec_sub, mulVec_mulVec, hBP, sub_self]
    obtain ⟨C, hC⟩ := hb u
    have hCcont : Continuous (fun G : M ↦ C * (star u ⬝ᵥ (G *ᵥ u)).re) := by fun_prop
    have hn : ‖D (S y) u‖ ^ 2 ≤ C * (star u ⬝ᵥ (B (S y) *ᵥ u)).re :=
      ge_of_tendsto (hCcont.continuousAt.tendsto.comp ht) hC
    rw [hu, dotProduct_zero, Complex.zero_re, mul_zero, sq_nonpos_iff, norm_eq_zero] at hn
    change D (S y) (v - P (S y) *ᵥ v) = 0 at hn
    rw [map_sub, sub_eq_zero] at hn
    exact hn.symm
  have hS := (S).continuous.continuousOn (s := (U : Set E))
  have hDS := hD.comp hS hmap
  have hPS := hcont.comp hS hmap
  have h := Measure.eqOn_open_of_ae_eq he U.isOpen
    (hDS.clm_apply (hc.comp_continuousOn hPS)) (hDS.clm_apply continuousOn_const) hm
  simpa only [P, B, ContinuousLinearEquiv.symm_apply_apply] using h

attribute [local instance] realEuclideanModel_manifold
variable [T3Space X] [PreconnectedSpace X]

/-- The differential of a homogeneous holomorphic map factors through the
smooth limit projection of the original shrinker flow, including exceptional points. -/
theorem IsKahlerRicciShrinker.homogeneous_differential_mul_projection
    {f : FunR} {a : ℝ}
    (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    {h : X → Fin m → ℂ}
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (h ∘ e.val.symm) z)
    (rate : Fin m → ℝ)
    (hRate : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ i,
      fderiv ℂ (h ∘ e.val.symm) z (hs.positive.chartGradient f e z) i =
        (rate i : ℂ) * h (e.val.symm z) i)
    (p : FunR)
    (hlim : ∀ e : Chart n X, ∀ᵐ y ∂volume.restrict (potentialDomain e ⊤),
      limUnder atTop (rescaledMetricMatrix w Φ a e (S y)) = metricMatrix (ddC n X p) e (S y))
    (hP : ∀ (e : Chart n X) z, z ∈ e.val.target →
      let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
      P ^ 2 = P) :
    ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      fderiv ℂ (h ∘ e.val.symm) z
        (((metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z) *ᵥ v) =
      fderiv ℂ (h ∘ e.val.symm) z v := by
  obtain ⟨Ψ, -, hΨ, hreg⟩ := hs.exists_gradient_flow hR
  have he := hs.positive.gradient_flow_eq f Φ Ψ hγ hΨ
  subst Ψ
  intro e
  refine hs.positive.apply_mulVec_projection_eq_of_ae_tendsto p e
    (fderiv ℂ (h ∘ e.val.symm)) (fun z hz ↦
      ((hh e z hz).continuousAt_fderiv (by simp)).continuousWithinAt)
    (rescaledMetricMatrix w Φ a e) atTop ?_ ?_ ?_
  · filter_upwards [hlim e, ae_restrict_mem (potentialDomain e ⊤).isOpen.measurableSet]
      with y hy hyU
    rw [← hy]
    exact (tendsto_rescaledMetricMatrix w Φ a e hyU.1 (fun u ↦ by
      have hm := hs.antitone_rescaled_pullbackPairing hR Φ hγ hreg e hyU.1 u
      exact ⟨hm.1, fun t ↦ (hm.2 t).1⟩)).1
  · filter_upwards [ae_restrict_mem (potentialDomain e ⊤).isOpen.measurableSet] with y hy
    obtain ⟨C, -, hb⟩ := hs.homogeneous_differential_bound hR Φ hγ hh rate hRate
      (isCompact_singleton (x := e.val.symm (S y)))
    exact fun v ↦ ⟨C, (eventually_ge_atTop (0 : ℝ)).mono (hb e (S y) hy.1 rfl v)⟩
  · exact (ae_restrict_mem (potentialDomain e ⊤).isOpen.measurableSet).mono
      fun y hy ↦ hP e (S y) hy.1

end LeanGeometry.Kahler

namespace Matrix

/-- A linear map that factors through an idempotent matrix has the same kernel
as that matrix if its rank equals the trace of the matrix. -/
theorem mulVec_eq_zero_iff_of_trace_eq_finrank_range
    {ι 𝕜 F : Type*} [Fintype ι] [DecidableEq ι] [Field 𝕜] [CharZero 𝕜]
    [AddCommGroup F] [Module 𝕜 F] {P : Matrix ι ι 𝕜} (hP : P ^ 2 = P)
    (D : (ι → 𝕜) →ₗ[𝕜] F) (ht : P.trace = (Module.finrank 𝕜 (LinearMap.range D) : 𝕜))
    (hD : ∀ v, D (P *ᵥ v) = D v) (v : ι → 𝕜) :
    P *ᵥ v = 0 ↔ D v = 0 := by
  have hp : LinearMap.IsProj (LinearMap.range P.mulVecLin) P.mulVecLin := by
    refine ⟨fun u ↦ ⟨u, rfl⟩, ?_⟩
    rintro _ ⟨u, rfl⟩
    rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, ← sq, hP]
  have hdim : Module.finrank 𝕜 (LinearMap.range P.mulVecLin) =
      Module.finrank 𝕜 (LinearMap.range D) := by
    apply Nat.cast_injective (R := 𝕜)
    rw [← hp.trace, ← Matrix.toLin'_apply', Matrix.trace_toLin'_eq, ht]
  have hker : LinearMap.ker P.mulVecLin = LinearMap.ker D := by
    apply Submodule.eq_of_le_of_finrank_eq
    · intro u hu
      change P *ᵥ u = 0 at hu
      change D u = 0
      rw [← hD, hu, map_zero]
    have h₁ := P.mulVecLin.finrank_range_add_finrank_ker
    have h₂ := D.finrank_range_add_finrank_ker
    rw [hdim] at h₁
    omega
  change v ∈ LinearMap.ker P.mulVecLin ↔ v ∈ LinearMap.ker D
  rw [hker]

/-- For a surjective linear map that factors through an idempotent matrix, the
dimension of its target suffices for the trace criterion. -/
theorem mulVec_eq_zero_iff_of_trace_eq_finrank
    {ι 𝕜 F : Type*} [Fintype ι] [DecidableEq ι] [Field 𝕜] [CharZero 𝕜]
    [AddCommGroup F] [Module 𝕜 F] {P : Matrix ι ι 𝕜} (hP : P ^ 2 = P)
    (D : (ι → 𝕜) →ₗ[𝕜] F) (honto : Function.Surjective D)
    (ht : P.trace = (Module.finrank 𝕜 F : 𝕜)) (hD : ∀ v, D (P *ᵥ v) = D v) (v : ι → 𝕜) :
    P *ᵥ v = 0 ↔ D v = 0 :=
  mulVec_eq_zero_iff_of_trace_eq_finrank_range hP D
    (by rw [LinearMap.range_eq_top.mpr honto, finrank_top, ht]) hD v

end Matrix
