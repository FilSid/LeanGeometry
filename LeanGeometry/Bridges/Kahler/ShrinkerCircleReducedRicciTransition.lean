module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleReducedDeterminant
public import LeanGeometry.Bridges.Kahler.ShrinkerCircleTransitionLevel
import LeanGeometry.Geometry.Kahler.CircleReductionJacobian
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Analysis.Normed.Module.Alternating.Bilinear
import Mathlib.Tactic.FinCases

/-! # Change of the smooth reduced Ricci form between circle quotient charts -/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA Filter
open scoped Manifold ContDiff Topology ComplexOrder

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 1) → ℂ) ω X] {w : ↥(closedForms (m + 1) X)}
    [MulAction Circle X] [ContinuousSMul Circle X] {hw : IsPositiveForm w}
    {u : C^∞⟮𝓘(ℝ, Fin (m + 1) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 1) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x) (D : hw.CircleQuotientChart u hgen t x')

local notation "E" => (Fin m → ℂ)
local notation "K" => 𝓘(ℂ, E)

private theorem reducedRicci_eq_localDDC_neg_log (z : E) :
    C.reducedRicci z = localDDC (-(fun b ↦ Real.log (C.reducedMatrix b).det.re)) z := by
  unfold reducedRicci localDDC
  rw [← neg_one_smul ℝ (fun b ↦ Real.log (C.reducedMatrix b).det.re),
    extDeriv_dC_smul, neg_one_smul]

variable [T2Space X]
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 1) → ℂ) 𝓘(ℂ, Fin (m + 1) → ℂ) ω
      (fun y : X ↦ g • y))
    (hp : ∀ (g : Circle) (q : Chart (m + 1) X) b, b ∈ q.val.target →
      ∀ v p, pullbackPairing w (fun y : X ↦ g • y) q b v p = w.val q b ![v, p])

include hh hp

/-- The holomorphic transition carrying one lift to the other pulls back
the reduced Ricci form on a neighborhood of the first lift. -/
theorem exists_reducedRicci_transition {z y : E}
    (hz : z ∈ C.U) (hy : y ∈ D.U) (he : C.proj z = D.proj y) :
    ∃ A : E → E, A z = y ∧ IsLocalDiffeomorphAt K K ω A z ∧
      ∀ᶠ p in 𝓝 z, p ∈ C.U ∧ A p ∈ D.U ∧ C.proj p = D.proj (A p) ∧
        C.reducedRicci p = (D.reducedRicci (A p)).compContinuousLinearMap (fderiv ℝ A p) := by
  obtain ⟨g, A, B, φ, hg, ha, -, hA, hb, -, htr, hl⟩ :=
    C.exists_equivariant_transition D hh hz hy he
  have hdet := C.eventually_det_reducedMatrix_transition D hh hp hz hy hg (A := A) (B := B)
    (contMDiffAt_iff_contDiffAt.mp hA.contMDiffAt) hb (htr.mono fun _ h ↦ h.2.2.2)
  let P : E → ℝ := -(fun b ↦ Real.log (D.reducedMatrix b).det.re)
  have hlog : (-(fun b ↦ Real.log (C.reducedMatrix b).det.re)) =ᶠ[𝓝 z]
      P ∘ A - logJacobianNormSq A := by
    filter_upwards [hl, hdet] with p h hd
    have hc := (Complex.pos_iff.mp (C.reducedMatrix_spec h.1).1.det_pos).1
    have hd' := (Complex.pos_iff.mp (D.reducedMatrix_spec h.2.1).1.det_pos).1
    rw [hd, Complex.re_ofReal_mul] at hc
    change -Real.log (C.reducedMatrix p).det.re =
      -Real.log (D.reducedMatrix (A p)).det.re - logJacobianNormSq A p
    rw [hd, Complex.re_ofReal_mul, Real.log_mul (left_ne_zero_of_mul hc.ne') hd'.ne',
      logJacobianNormSq, LinearMap.det_toMatrix', neg_add_rev, sub_eq_add_neg]
  refine ⟨A, ha, hA, ?_⟩
  filter_upwards [hl, hA.eventually, eventually_eventually_nhds.mpr hlog] with p h hi heq
  refine ⟨h.1, h.2.1, h.2.2.2.2.1, ?_⟩
  have hinv := hi.isInvertible_mfderiv (by simp)
  rw [mfderiv_eq_fderiv] at hinv
  have hP : ContDiffAt ℝ 2 P (A p) :=
    (D.contDiffAt_log_det_reducedMatrix h.2.1).neg.of_le (by simp)
  rw [C.reducedRicci_eq_localDDC_neg_log, D.reducedRicci_eq_localDDC_neg_log]
  exact (localDDC_congr heq).trans
    (localDDC_comp_sub_logJacobianNormSq hi.contMDiffAt.contDiffAt hinv hP)

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA Filter MulAction
open scoped Manifold ContDiff Topology

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 1) → ℂ) ω X] {w : ↥(closedForms (m + 1) X)}
    [MulAction Circle X] [ContinuousSMul Circle X] {hw : IsPositiveForm w}
    {u : C^∞⟮𝓘(ℝ, Fin (m + 1) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 1) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)
    [T2Space X]
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 1) → ℂ) 𝓘(ℂ, Fin (m + 1) → ℂ) ω
      fun b : X ↦ g • b)
    (hp : ∀ (g : Circle) (q : Chart (m + 1) X) b, b ∈ q.val.target →
      ∀ v p, pullbackPairing w (fun y : X ↦ g • y) q b v p = w.val q b ![v, p])

local notation "V" => (Fin m → ℂ)
local notation "H" => (stabilizer Circle x.val)

include hh hp

/-- Every chart group element preserves the smooth reduced Ricci form,
including at lifts with nontrivial stabilizer. -/
theorem reducedRicci_invariant {z : V} (hz : z ∈ C.U) (h : H) :
    C.reducedRicci z =
      (C.reducedRicci (C.ρ h z)).compContinuousLinearMap ((C.ρ h).restrictScalars ℝ) := by
  let : SMul H (Fin (m + 1 - 1) → ℂ) := (linearSliceAction C.ρ).toSMul
  let f := fun b : V ↦ Real.log (C.reducedMatrix b).det.re
  have he : f =ᶠ[𝓝 z] f ∘ C.ρ h := by
    filter_upwards [C.isOpen_U.eventually_mem hz] with b hb
    simp only [f, Function.comp_apply, C.det_reducedMatrix_invariant hh hp hb h]
  have hf : ContDiffAt ℝ 2 f (C.ρ h z) :=
    (C.contDiffAt_log_det_reducedMatrix (C.U.smul_mem' h hz)).of_le (by simp)
  change -localDDC f z = (-localDDC f (C.ρ h z)).compContinuousLinearMap _
  rw [localDDC_congr he]
  refine ContinuousAlternatingMap.ext fun p ↦ ?_
  have hv : p = ![p 0, p 1] := by funext i; fin_cases i <;> rfl
  rw [hv, ContinuousAlternatingMap.compContinuousLinearMap_apply_vecCons_two,
    ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.neg_apply]
  unfold localDDC
  rw [extDeriv_dC_comp_complex hf (C.ρ h).contDiff.contDiffAt, (C.ρ h).fderiv]
  rfl

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
