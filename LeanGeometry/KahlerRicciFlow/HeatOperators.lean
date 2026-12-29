module

public import LeanGeometry.KahlerRicciFlow.HeatApproximation
import LeanGeometry.KahlerRicciFlow.HeatSlices
import LeanGeometry.Analysis.PDE.HolderTrace

/-!
# Time dependence in operator norm for the scalar Kähler heat equation

Clamp the metric path to a time interval while retaining the whole unit
time cylinder for the solution and forcing. No differentiability in the
two endpoints is used. Overlap compatibility is needed only for the trace.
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
local notation "H" => (chartPieces s K α)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "π" => (chartPoint (s := s) (K := K) e)

private theorem overlap_trace (hp : ∀ t ∈ J, IsKahler (w t))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i)
    (u : ↥D) (p q : P) (h : π p = π q) :
    let A := fun r : P ↦ metricMatrix (w r.2.val.1) (e r.1) r.2.val.2
    let B := fun r : P ↦ chartLevi (fun y ↦ potentialValue u (y,r.2.val.1))
      (e r.1) r.2.val.2
    ((A p)⁻¹ * B p).trace.re = ((A q)⁻¹ * B q).trace.re := by
  have hx : (e p.1).val.symm p.2.val.2 = (e q.1).val.symm q.2.val.2 := congrArg Prod.fst h
  have ht : p.2.val.1 = q.2.val.1 := congrArg (fun x ↦ x.2.val) h
  have hz := (hK q.1).2 q.2.property.2
  have hm : (e p.1).val.symm p.2.val.2 ∈ (e q.1).val.source := hx.symm ▸ (e q.1).val.map_target hz
  have hs := potentialValue_contDiffAt hc ho hk u _ p.2.property.1 (e q.1) _
    ((e q.1).val.map_source hm)
  have htr := trace_chartLevi_change (hp _ p.2.property.1) (e p.1) (e q.1)
    ((hK p.1).2 p.2.property.2) hm hs
  rw [hx, (e q.1).val.right_inv hz] at htr
  dsimp only
  rw [← ht, htr]

private theorem clamp_kahler (hp : ∀ t ∈ J, IsKahler (w t))
    (d : ↥J × ↥J) : ∀ t ∈ J, IsKahler (w (max d.1.val (min t d.2.val))) :=
  fun _ ht ↦ hp _ ⟨le_max_of_le_left d.1.property.1,
    max_le d.1.property.2 (min_le_of_left_le ht.2)⟩


omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X] in
private theorem trace_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] ↥G) (A : (↥J × ↥J) → P → M) (B : E → P → M)
    (hπ : Function.Surjective π)
    (hr : ∀ i j, ∃ R : (↥J × ↥J) → ↥H, Continuous R ∧
      ∀ t p, (R t).val.1 p = (A t p i j).re)
    (hi : ∀ i j, ∃ I : (↥J × ↥J) → ↥H, Continuous I ∧
      ∀ t p, (I t).val.1 p = (A t p i j).im)
    (hb : ∀ i j, ∃ L R : E →L[ℝ] ↥H, ∀ u p,
      (L u).val.1 p = (B u p i j).re ∧ (R u).val.1 p = (B u p i j).im)
    (hc : ∀ d u p q, π p = π q →
      (A d p * B u p).trace.re = (A d q * B u q).trace.re) :
    ∃ F : (↥J × ↥J) → E →L[ℝ] ↥G, Continuous F ∧
      ∀ d u p, (F d u).val.1 (π p) = (T u).val.1 (π p) - (A d p * B u p).trace.re := by
  obtain ⟨W,hW,he⟩ := holderGraph.exists_continuous_trace A B hr hi hb
  have hg (d) (u : E) (p q : P) (h : π p = π q) :
      (W d u).val.1 p = (W d u).val.1 q :=
    (he d u p).trans ((hc d u p q h).trans (he d u q).symm)
  obtain ⟨L,hL,hv⟩ := holderGraph.exists_continuous_descent hπ W hW hg
  let N : (↥J × ↥J) → E →L[ℝ] ↥G := L
  have hn : Continuous N := hL
  refine ⟨fun d ↦ T - N d,continuous_const.sub hn,fun d u p ↦ ?_⟩
  exact congrArg ((T u).val.1 (π p) - ·) ((hv d u p).trans (he d u p))

/-- The zero-initial heat operators for a smoothly varying metric clamped
to arbitrary subintervals vary continuously in operator norm. The unit
interval and the diagonal give the original and time-independent operators. -/
theorem SmoothMetricFamily.exists_heat_operators (hw : SmoothMetricFamily w S)
    (hS : 1 < S) (hp : ∀ t ∈ J, IsKahler (w t))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i)
    (hα : 0 < α) (hl : α < 1) :
    ∃ T : (↥J × ↥J) → ↥D →L[ℝ] ↥G, Continuous T ∧
      ∀ d u (p : P), (T d u).val.1 (π p) =
        chartHeat (fun q ↦ metricMatrix (w (max d.1.val (min q.2.val.1 d.2.val)))
          (e q.1) q.2.val.2) u p := by
  let A := fun (d : ↥J × ↥J) (p : P) ↦
    (metricMatrix (w (max d.1.val (min p.2.val.1 d.2.val))) (e p.1) p.2.val.2)⁻¹
  let B := fun (u : ↥D) (p : P) ↦ chartLevi (fun x ↦ potentialValue u (x,p.2.val.1))
    (e p.1) p.2.val.2
  let ev (i j : Fin n) : M →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) j).comp
      (ContinuousLinearMap.proj i)
  have hb (i j : Fin n) : ∃ L R : ↥D →L[ℝ] ↥H, ∀ u p,
      (L u).val.1 p = (B u p i j).re ∧ (R u).val.1 p = (B u p i j).im := by
    let F : ↥D →L[ℝ] ↥H × ↥H := potentialEntry i j
    exact ⟨(ContinuousLinearMap.fst ℝ _ _).comp F,(ContinuousLinearMap.snd ℝ _ _).comp F,
      fun u p ↦ potentialEntry_spec ho hk p u i j⟩
  have hπ : Function.Surjective π := by
    rintro ⟨x,t⟩
    obtain ⟨i,hi,hx,hz⟩ := hc x
    exact ⟨⟨⟨i,hi⟩,⟨(t,(e i).val x),t.property,interior_subset hz⟩⟩,
      Prod.ext ((e i).val.left_inv hx) rfl⟩
  exact trace_family (E := ↥D) (s := s) (e := e) (K := K) (α := α)
    (potentialTime (U := U)) A B hπ
    (fun i j ↦ hw.exists_inverse_slices hS hp hK hα hl (Complex.reCLM.comp (ev i j)))
    (fun i j ↦ hw.exists_inverse_slices hS hp hK hα hl (Complex.imCLM.comp (ev i j)))
    hb (fun d ↦ overlap_trace (w := fun t ↦ w (max d.1.val (min t d.2.val)))
      (clamp_kahler hp d) hK hc ho hk)

end KAWA
