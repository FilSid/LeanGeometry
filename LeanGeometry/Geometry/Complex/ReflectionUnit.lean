module

public import LeanGeometry.Geometry.Complex.ReflectionInvariant
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Analysis.Analytic.Basic
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.Analytic.ConstantOrder.Basic

/-! # Comparing local equations of reflecting hyperplanes

A holomorphic germ vanishing on a linear hyperplane is divisible by a
defining form. A nonzero differential makes the quotient a unit. Apply
this to the normal equation pulled back along a change of slice charts.
-/

public section
namespace LeanGeometry

open Filter
open scoped Topology Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {z : E}

/-- A simple holomorphic equation of a linear hyperplane differs from
the defining linear form by an analytic unit. Only local vanishing on the
hyperplane is needed. -/
theorem exists_analyticAt_unit_mul_of_vanishesOn_ker {L : E →L[ℂ] ℂ} (hL : L ≠ 0)
    (hz : L z = 0) {g : E → ℂ} (hg : AnalyticAt ℂ g z)
    (hzero : ∀ᶠ a in 𝓝 z, L a = 0 → g a = 0) (hd : fderiv ℂ g z ≠ 0) :
    ∃ h : E → ℂ, AnalyticAt ℂ h z ∧ h z ≠ 0 ∧ g =ᶠ[𝓝 z] fun a ↦ h a * L a := by
  have hsur : Function.Surjective L := L.toLinearMap.surjective_or_eq_zero.resolve_right
    (fun h ↦ hL (ContinuousLinearMap.ext fun a ↦ LinearMap.congr_fun h a))
  obtain ⟨v, hv⟩ := hsur 1
  -- Replace the normal coordinate by a free complex parameter.
  let P := ContinuousLinearMap.fst ℂ E ℂ
  let T := P + (ContinuousLinearMap.snd ℂ E ℂ - L.comp P).smulRight v
  have hT (a : E) (s : ℂ) : T (a,s) = a + (s - L a) • v := rfl
  have hTz : T (z,0) = z := by simp [hT, hz]
  have hG : AnalyticAt ℂ (g ∘ T) (z, 0) := hg.comp_of_eq (T.analyticAt _) hTz
  have hG₀ : ∀ᶠ a in 𝓝 z, (g ∘ T) (a, 0) = 0 := by
    have ht : Tendsto (fun a ↦ T (a, 0)) (𝓝 z) (𝓝 z) :=
      (T.continuous.comp (continuous_id.prodMk continuous_const)).tendsto' z z hTz
    filter_upwards [ht.eventually hzero] with a ha
    exact ha (by simp [hT, map_smul, hv])
  obtain ⟨H, hH, hGH⟩ := hG.exists_eventuallyEq_sub_smul hG₀
  let R := fun a ↦ (a, L a)
  have hR : AnalyticAt ℂ R z := analyticAt_id.prod (L.analyticAt _)
  have hRz : R z = (z, 0) := by simp [R, hz]
  have hh : AnalyticAt ℂ (H ∘ R) z := hH.comp_of_eq hR hRz
  have he : g =ᶠ[𝓝 z] fun a ↦ (H ∘ R) a * L a := by
    have ht : Tendsto R (𝓝 z) (𝓝 (z, 0)) := hRz ▸ hR.continuousAt.tendsto
    filter_upwards [ht.eventually hGH] with a ha
    simpa [R, hT, mul_comm] using ha
  refine ⟨H ∘ R, hh, ?_, he⟩
  intro hn
  apply hd
  have hprod := hh.differentiableAt.hasFDerivAt.mul L.hasFDerivAt
  rw [(hprod.congr_of_eventuallyEq he).fderiv, hn, hz]
  ext a
  simp

namespace ReflectionCoordinates

variable {H K F : Type*} [Group H] [Group K] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {ρ : ContRepresentation ℂ H E} {τ : ContRepresentation ℂ K F}
    {D : Submodule ℂ E} {D' : Submodule ℂ F}
    (B : ReflectionCoordinates ρ D) (B' : ReflectionCoordinates τ D')

/-- When a local biholomorphism carries one reflecting hyperplane germ
into the other, their normal equations agree up to a holomorphic unit. -/
theorem exists_analyticAt_unit_mul_fst {A : E → F} (hz : z ∈ D)
    (hA : IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, F) ω A z)
    (hmem : ∀ᶠ a in 𝓝 z, a ∈ D → A a ∈ D') :
    ∃ h : E → ℂ, AnalyticAt ℂ h z ∧ h z ≠ 0 ∧
      (fun a ↦ (B'.e (A a)).1) =ᶠ[𝓝 z] fun a ↦ h a * (B.e a).1 := by
  let L := (ContinuousLinearMap.fst ℂ ℂ D).comp B.e.toContinuousLinearMap
  let M := (ContinuousLinearMap.fst ℂ ℂ D').comp B'.e.toContinuousLinearMap
  have hL : L ≠ 0 := by
    have h : L (B.e.symm (1, 0)) = 1 := congrArg Prod.fst (B.e.apply_symm_apply (1, 0))
    intro h0
    simp [h0] at h
  have ha : AnalyticAt ℂ A z := hA.contMDiffAt.contDiffAt.analyticAt
  refine exists_analyticAt_unit_mul_of_vanishesOn_ker hL ((B.fst_eq_zero_iff z).mpr hz)
    ((M.analyticAt _).comp ha) ?_ ?_
  · filter_upwards [hmem] with a h
    exact fun h0 ↦ (B'.fst_eq_zero_iff _).mpr (h ((B.fst_eq_zero_iff a).mp h0))
  · have hi : (fderiv ℂ A z).IsInvertible := by
      have h := hA.isInvertible_mfderiv (by simp)
      rw [mfderiv_eq_fderiv] at h
      exact h
    obtain ⟨v, hv⟩ := hi.surjective (B'.e.symm (1, 0))
    have h : fderiv ℂ (M ∘ A) z v = 1 := by
      rw [(M.hasFDerivAt.comp z ha.differentiableAt.hasFDerivAt).fderiv,
        ContinuousLinearMap.comp_apply, hv]
      exact congrArg Prod.fst (B'.e.apply_symm_apply (1, 0))
    change fderiv ℂ (M ∘ A) z ≠ 0
    intro h0
    simp [h0] at h

end ReflectionCoordinates
end LeanGeometry
