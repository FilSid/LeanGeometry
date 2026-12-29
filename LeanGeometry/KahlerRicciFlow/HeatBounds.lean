module

public import LeanGeometry.KahlerRicciFlow.HeatFreezing
import all LeanGeometry.KahlerRicciFlow.HeatFreezing
import all LeanGeometry.KahlerRicciFlow.ShiftJets

/-!
# The Schauder bounds on the full cylinder

Both the single-solution bound and the difference bound follow from
the same inverse. No estimate for the autonomous metrics is an input.
The two exponents of the approximation argument use separate inverses.
-/

public section
namespace KAWA
open Matrix Set Filter LeanGeometry
open scoped Topology Manifold ContDiff ENNReal Matrix.Norms.Elementwise

set_option maxSynthPendingDepth 3
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 1700000

local notation "J" => (Icc (0 : ℝ) 1)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {s : Finset X} {e : X → Chart n X} {K U : X → Set (Fin n → ℂ)}
  {α S : ℝ} {w : ℝ → ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "P" => ChartPoints s K
local notation "D" => (potentialDomain s e K U α)
local notation "G" => (chartForcing s e K α)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "π" => (chartPoint (s := s) (K := K) e)

omit [T2Space X] [CompactSpace X] in
private theorem smooth_forcing
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (hα : 0 < α) (hl : α < 1) (F : X × ℝ → ℝ)
    (hF : ContMDiff (𝓘(ℝ,V).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ F) :
    ∃ f : ↥G, ∀ p : X × ↥J, f.val.1 p = F (p.1,p.2) := by
  apply (exists_chartForcing_iff (H := F) hc).mpr
  apply ENNReal.sum_lt_top.mpr
  intro i _
  let : IsManifold 𝓘(ℝ, V) ∞ X := real_smooth_manifold
  have hf : LocallySmoothOnProduct J (e i).val.target
      (fun t z ↦ F ((e i).val.symm z,t)) := by
    intro t z _ hz
    have he := IsManifold.subset_maximalAtlas (I := 𝓘(ℝ,V)) (n := ∞) (e i).property
    have hd := contMDiffAt_symm_of_mem_maximalAtlas he hz
    have hz' : ContMDiffAt 𝓘(ℝ, ℝ × V) 𝓘(ℝ,V) ∞ Prod.snd (t,z) :=
      contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
    have ht' : ContMDiffAt 𝓘(ℝ, ℝ × V) 𝓘(ℝ,ℝ) ∞ Prod.fst (t,z) :=
      contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst
    exact ⟨_,contMDiffAt_iff_contDiffAt.mp
      ((hF _).comp (t,z) ((hd.comp _ hz').prodMk ht')),EventuallyEq.rfl⟩
  exact parabolicSize_finite (hK i).1 (fun r t _ ↦
    mixed_lipschitz hf (e i).val.open_target (hK i).1 (hK i).2 r t) hα hl

/-- One constant at a prescribed exponent controls both solutions and
differences. The right hand side can be any chart forcing. -/
theorem SmoothMetricFamily.exists_heat_bounds (hw : SmoothMetricFamily w S)
    (hS : 1 < S) (hp : ∀ t ∈ J, IsKahler (w t))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i)
    (hα : 0 < α) (hl : α < 1)
    (hs : ∀ a : ↥J, ∀ f : ↥G, ∃ u : ↥D, ∀ p : P,
      chartHeat (fun q ↦ metricMatrix (w a.val) (e q.1) q.2.val.2) u p = f.val.1 (π p)) :
    let A := fun q : P ↦ metricMatrix (w q.2.val.1) (e q.1) q.2.val.2
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ u : ↥D, ∀ f : ↥G, (∀ p, chartHeat A u p = f.val.1 (π p)) → ‖u‖ ≤ C * ‖f‖) ∧
      (∀ u v : ↥D, ∀ f : ↥G, (∀ p, chartHeat A u p - chartHeat A v p = f.val.1 (π p)) →
        ‖u - v‖ ≤ C * ‖f‖) ∧
      (∀ f : ↥G, ∃! u : ↥D, ∀ p, chartHeat A u p = f.val.1 (π p)) ∧
      (∀ H : X × ℝ → ℝ, ContMDiff (𝓘(ℝ,V).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ H →
        ∃ u : ↥D, ∀ p, chartHeat A u p = H ((π p).1,p.2.val.1)) := by
  intro A
  refine (hw.exists_heat_equiv hS hp hK hc ho hk hα hl hs).elim fun F hF ↦ ?_
  let B := F.symm.toContinuousLinearMap
  have hb (u : ↥D) (f : ↥G) (h : F u = f) : ‖u‖ ≤ ‖B‖ * ‖f‖ := by
    have he : B f = u := (congrArg F.symm h.symm).trans (F.symm_apply_apply u)
    exact (congrArg norm he.symm).le.trans (B.le_opNorm f)
  have eq (u : ↥D) (f : ↥G) (h : ∀ p, chartHeat A u p = f.val.1 (π p)) : F u = f :=
    sub_eq_zero.mp (separates (α := α) hc (F u - f) fun p ↦
      sub_eq_zero.mpr ((hF u p).trans (h p)))
  have sol (f : ↥G) (p : P) : chartHeat A (F.symm f) p = f.val.1 (π p) :=
    (hF _ p).symm.trans (congrArg (fun y : ↥G ↦ y.val.1 (π p)) (F.apply_symm_apply f))
  refine ⟨‖B‖, norm_nonneg _, fun u f h ↦ hb u f (eq u f h), ?_, ?_, ?_⟩
  · intro u v f h
    apply hb
    refine (map_sub F u v).trans (sub_eq_zero.mp
      (separates (α := α) hc (F u - F v - f) fun p ↦ ?_))
    exact sub_eq_zero.mpr ((congrArg₂ (· - ·) (hF u p) (hF v p)).trans (h p))
  · exact fun f ↦ ⟨F.symm f,sol f, fun v hv ↦
      F.injective ((eq v f hv).trans (F.apply_symm_apply f).symm)⟩
  · exact fun H hH ↦ (smooth_forcing hK hc hα hl H hH).elim fun f hf ↦
      ⟨F.symm f,fun p ↦ (sol f p).trans (hf (π p))⟩

end KAWA
