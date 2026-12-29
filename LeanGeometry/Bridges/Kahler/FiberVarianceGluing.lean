module

public import LeanGeometry.Geometry.Kahler.PrimitiveChartTransfer
public import Mathlib.MeasureTheory.Measure.WithDensity
import LeanGeometry.Bridges.Kahler.FiberVarianceRepresentative
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! # Gluing representatives from positive chart densities

A local representative of the density times a conjugated function
recovers the original function by division and conjugation.
Full support gives compatibility where the resulting local functions meet.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Complex Filter MeasureTheory Set IsManifold
open scoped ContDiff Manifold ComplexConjugate Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure]
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯

section
variable [SigmaCompactSpace X]

/-- Recover a global smooth representative from local smooth representatives
of the density times the conjugate in Euclidean coordinates. -/
theorem exists_smooth_ae_of_chart_density_of_sigmaCompact {g : X → ℂ}
    (h : ∀ p : X, let a := euclideanChart (achart V p)
      ∃ d : E → ℝ, (∀ y ∈ a.target, 0 < d y) ∧ ContDiffOn ℝ ∞ d a.target ∧
        μ.restrict a.source =
          ((volume.restrict a.target).withDensity (fun y ↦ ENNReal.ofReal (d y))).map a.symm ∧
        ∃ (W : Set E) (r : E → ℂ), IsOpen W ∧ a p ∈ W ∧ W ⊆ a.target ∧
          ContDiffOn ℝ ∞ r W ∧
          (fun y ↦ (d y : ℂ) * conj (g (a.symm y))) =ᵐ[volume.restrict W] r) :
    ∃ u : FunC, g =ᵐ[μ] (u : X → ℂ) := by
  apply exists_smooth_ae_of_local_of_sigmaCompact
  intro p
  let e := achart V p
  let a := euclideanChart e
  obtain ⟨d, hpos, hd, hmeasure, W, r, ho, hp, hsub, hr, hae⟩ := h p
  let D : Set X := a.source ∩ a ⁻¹' W
  let k (y : E) := conj (r y / (d y : ℂ))
  let u : X → ℂ := k ∘ a
  have hD : IsOpen D := a.isOpen_inter_preimage ho
  have hs : p ∈ a.source := mem_chart_source V p
  have hd' : ContDiffOn ℝ ∞ (fun y ↦ (d y : ℂ)) W :=
    ofRealCLM.contDiff.comp_contDiffOn (hd.mono hsub)
  have hdiv : ContDiffOn ℝ ∞ (fun y ↦ r y / (d y : ℂ)) W := by
    simpa only [div_eq_mul_inv] using
      hr.mul (hd'.fun_inv (fun y hy ↦ ofReal_ne_zero.mpr (hpos y (hsub hy)).ne'))
  have hk : ContDiffOn ℝ ∞ k W := conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn hdiv
  refine ⟨D, u, hD, ⟨hs, hp⟩, ?_, ?_⟩
  · intro x hx
    let : IsManifold 𝓘(ℝ, V) ∞ X := real_smooth_manifold
    have he := contMDiffAt_of_mem_maximalAtlas
      (subset_maximalAtlas (I := 𝓘(ℝ, V)) (n := ∞) e.property) hx.1
    have hxW : (euclideanModelEquiv n) (e.val x) ∈ W := hx.2
    have hke : ContDiffAt ℝ ∞ (k ∘ euclideanModelEquiv n) (e.val x) :=
      ((hk _ hxW).contDiffAt (ho.mem_nhds hxW)).comp (e.val x)
        (euclideanModelEquiv n).contDiff.contDiffAt
    exact ((contMDiffAt_iff_contDiffAt.mpr hke).comp x he).contMDiffWithinAt
  · let ν₀ := (volume : Measure E).restrict a.target
    let ν := ν₀.withDensity (fun y ↦ ENNReal.ofReal (d y))
    change μ.restrict a.source = ν.map a.symm at hmeasure
    have hac : ν ≪ ν₀ := withDensity_absolutelyContinuous _ _
    have hmem : ∀ᵐ y ∂ν, y ∈ a.target :=
      (ae_restrict_mem a.open_target.measurableSet).filter_mono hac.ae_le
    have ha : AEMeasurable a.symm ν :=
      (a.continuousOn_symm.aemeasurable a.open_target.measurableSet).mono_ac hac
    have heq : ∀ᵐ x ∂ν.map a.symm, x ∈ D → g x = u x := by
      apply (ae_map_symm_iff_of_mem_target a ν hmem ha _).2
      filter_upwards [hmem, (ae_restrict_of_ae (ae_imp_of_ae_restrict hae)).filter_mono hac.ae_le]
        with y hy hEq hx
      have hyW : y ∈ W := by
        have hy' : a (a.symm y) ∈ W := hx.2
        rwa [a.right_inv hy] at hy'
      have hyne : (d y : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hpos y hy).ne'
      change g (a.symm y) = conj (r (a (a.symm y)) / (d (a (a.symm y)) : ℂ))
      rw [a.right_inv hy, ← hEq hyW, mul_comm, mul_div_cancel_right₀ _ hyne, conj_conj]
    rw [← Measure.restrict_restrict_of_subset (show D ⊆ a.source from inter_subset_left), hmeasure]
    exact (ae_restrict_iff' hD.measurableSet).mpr heq

end

variable [CompactSpace X]

/-- Specialization to compact manifolds. -/
theorem exists_smooth_ae_of_chart_density {g : X → ℂ}
    (h : ∀ p : X, let a := euclideanChart (achart V p)
      ∃ d : E → ℝ, (∀ y ∈ a.target, 0 < d y) ∧ ContDiffOn ℝ ∞ d a.target ∧
        μ.restrict a.source =
          ((volume.restrict a.target).withDensity (fun y ↦ ENNReal.ofReal (d y))).map a.symm ∧
        ∃ (W : Set E) (r : E → ℂ), IsOpen W ∧ a p ∈ W ∧ W ⊆ a.target ∧
          ContDiffOn ℝ ∞ r W ∧
          (fun y ↦ (d y : ℂ) * conj (g (a.symm y))) =ᵐ[volume.restrict W] r) :
    ∃ u : FunC, g =ᵐ[μ] (u : X → ℂ) :=
  exists_smooth_ae_of_chart_density_of_sigmaCompact h

end LeanGeometry.Kahler
