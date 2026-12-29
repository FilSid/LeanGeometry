module

public import LeanGeometry.Analysis.PDE.TimeBootstrap
public import LeanGeometry.KahlerRicciFlow.HeatChart
public import LeanGeometry.KahlerRicciFlow.ScalarLogFlow
public import Mathlib.Analysis.Matrix.Normed
import all LeanGeometry.Geometry.Kahler.SmoothMetricFamily
import all LeanGeometry.KahlerRicciFlow.ScalarEvolution
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Time regularity of the scalar logarithmic equation

This applies the closed-slab bootstrap to the local equation for the variation
in KAWA §3.3, (3.6). Here A is the trial metric, and H is its log volume
relative to the reference volume minus the time derivative of the trial
potential. Joint smoothness on the slab uses one-sided derivatives. A smooth
extension across the initial slice is a separate issue.
-/

public section
namespace KAWA
open Set LeanGeometry
open scoped ContDiff Matrix.Norms.Elementwise

variable {n : ℕ} {T : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "J" => Icc (0 : ℝ) T

local notation "B" => V →L[ℝ] V →L[ℝ] ℝ

private theorem smooth_rhs {L : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {z : L} {A : L → M} {H : L → ℝ} {D : L → B}
    (hA : ContDiffAt ℝ ∞ A z) (hH : ContDiffAt ℝ ∞ H z) (hD : ContDiffAt ℝ ∞ D z)
    (ha : 0 < (A z).det.re) (hb : 0 < (A z + leviMatrix (D z)).det.re) :
    ContDiffAt ℝ ∞ (fun q => H q +
      Real.log ((A q + leviMatrix (D q)).det.re / (A q).det.re)) z := by
  have hL : ContDiff ℝ ∞ (leviCLM n) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := B) (F := M) (leviCLM n)
  have hl : ContDiffAt ℝ ∞ (fun q => leviMatrix (D q)) z :=
    hL.contDiffAt.comp z hD
  exact hH.add (((smooth_det_re (hA.add hl)).div (smooth_det_re hA) ha.ne').log
    (div_pos hb ha).ne')

set_option maxHeartbeats 800000 in
/-- Given the spatial regularity of the variation, the logarithmic equation
forces joint smoothness up to both ends of the cylinder. Positivity of the
two determinants suffices for this step. -/
theorem contDiffOn_of_logDet_evolution {U : Set V} (ho : IsOpen U) (hT : 0 < T)
    {u : V × ℝ → ℝ} {A : V × ℝ → M} {H : V × ℝ → ℝ}
    (hA : ContDiffOn ℝ ∞ A (U ×ˢ J)) (hH : ContDiffOn ℝ ∞ H (U ×ˢ J))
    (hu : ∀ p ∈ U ×ˢ J, ContDiffAt ℝ ∞ (fun y => u (y, p.2)) p.1)
    (hc : ∀ k, ContinuousOn (fun p : V × ℝ =>
      iteratedFDeriv ℝ k (fun y => u (y, p.2)) p.1) (U ×ˢ J))
    (ha : ∀ p ∈ U ×ˢ J, 0 < (A p).det.re)
    (hb : ∀ p ∈ U ×ˢ J, 0 <
      (A p + leviMatrix (fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1)).det.re)
    (ht : ∀ p ∈ U ×ˢ J, HasDerivWithinAt (fun s => u (p.1, s))
      (H p + Real.log
        ((A p + leviMatrix (fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1)).det.re /
          (A p).det.re)) J p.2) :
    ContDiffOn ℝ ∞ u (U ×ˢ J) := by
  refine contDiffOn_of_spatial_jets_evolution_with_coefficients ho hT
    (fun p => (A p, H p)) (hA.prodMk hH)
    (fun z => z.1.2 + Real.log ((z.1.1 + leviMatrix z.2.2.2).det.re / z.1.1.det.re))
    hu hc ?_ ht
  intro p hp
  exact smooth_rhs contDiffAt_fst.fst contDiffAt_fst.snd contDiffAt_snd.snd.snd
    (ha p hp) (hb p hp)

open scoped Manifold ComplexOrder

private theorem from_extension {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {s t : Set ℝ} {U W : Set E}
    {f : ℝ → E → F} (hf : LocallySmoothOnProduct s W f) (ht : t ⊆ s) (hU : U ⊆ W) :
    ContDiffOn ℝ ∞ (fun p : E × ℝ => f p.2 p.1) (U ×ˢ t) := by
  have hc : ContDiffOn ℝ ∞ (fun p : ℝ × E => f p.1 p.2) (s ×ˢ W) := by
    rintro ⟨r, x⟩ hp
    obtain ⟨G, hG, he⟩ := hf r x hp.1 hp.2
    exact hG.contDiffWithinAt.congr_of_eventuallyEq he (he.eq_of_nhdsWithin hp)
  exact hc.comp (contDiffOn_snd.prodMk contDiffOn_fst) fun _ hp => ⟨ht hp.2, hU hp.1⟩

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [CompactSpace X] [T2Space X]
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℝ), ℝ⟯

set_option maxHeartbeats 1400000 in
/-- The chart equation for the sum of a trial potential and a variation in
the linear-heat reduction. Smooth spatial jets of the variation suffice
on each open subchart, including when the time interval starts at zero. -/
theorem contDiffOn_chart_of_trial_evolution (e : Chart n X) {U : Set V}
    (ho : IsOpen U) (hU : U ⊆ e.val.target) (hT : 0 < T) {S : ℝ} (hS : T < S)
    (w₀ χ : ↥(closedForms n X)) (Ω : PositiveVolume n X) {ψ : ℝ → FunR}
    (hψ : SmoothScalarFamily (n := n) (fun p : X × ℝ => ψ p.2 p.1) S)
    (f : X × ℝ → ℝ) :
    let g := fun t : ℝ => w₀ + t • χ + ddC n X (ψ t)
    let u := fun p : V × ℝ => f (e.val.symm p.1, p.2)
    (∀ t ∈ Ico 0 S, IsKahler (g t)) →
    SmoothScalarFamily (n := n) (fun p : X × ℝ =>
      derivWithin (fun r => ψ r p.1) (Ico 0 S) p.2 - kahlerLog (g p.2) Ω p.1) S →
    (∀ p ∈ U ×ˢ J, ContDiffAt ℝ ∞ (fun y => u (y, p.2)) p.1) →
    (∀ k, ContinuousOn (fun p : V × ℝ =>
      iteratedFDeriv ℝ k (fun y => u (y, p.2)) p.1) (U ×ˢ J)) →
    (∀ p ∈ U ×ˢ J,
      let A := metricMatrix (g p.2) e p.1
      let Y := chartLevi (fun y => f (y, p.2)) e p.1
      let x := e.val.symm p.1
      (A + Y).PosDef ∧ HasDerivWithinAt (fun r => ψ r x + f (x, r))
        (kahlerLog (g p.2) Ω x + Real.log ((A + Y).det.re / A.det.re)) J p.2) →
    ContDiffOn ℝ ∞ (fun p => ψ p.2 (e.val.symm p.1) + u p) (U ×ˢ J) := by
  intro g u hg hH hu hc he
  have sub : J ⊆ Ico 0 S := fun _ ht => ⟨ht.1, ht.2.trans_lt hS⟩
  have hA := from_extension (smoothMetricFamily_of_potential w₀ χ hψ e) sub hU
  refine (from_extension (hψ e) sub hU).add
    (contDiffOn_of_logDet_evolution ho hT hA (from_extension (hH e) sub hU).neg hu hc ?_ ?_ ?_)
  · exact fun p hp => metricMatrix_det_pos (hg p.2 (sub hp.2)) e (hU hp.1)
  · exact fun p hp => (Complex.pos_iff.mp (he p hp).1.det_pos).1
  · intro p hp
    let x := e.val.symm p.1
    have hd := ((hψ.contDiffOn_time x).differentiableOn (by simp)
      p.2 (sub hp.2)).hasDerivWithinAt.mono sub
    have h := (he p hp).2.sub hd
    convert h using 1
    · funext r
      exact (add_sub_cancel_left (ψ r x) (f (x, r))).symm
    · rw [neg_sub, sub_add_eq_add_sub]
      rfl

end KAWA
