module

public import LeanGeometry.KahlerRicciFlow.HeatOperators
import LeanGeometry.KahlerRicciFlow.HeatMaximum
import LeanGeometry.Analysis.PDE.TimeGluing
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Solving the time-dependent linear problem from the autonomous one

The lower-order term is controlled on each initial segment by comparison.
For time-independent metrics only existence is used. This produces both
operator bounds on the full cylinder, without a uniform choice of constants
for the family of fixed metrics. No condition is imposed on the forcing at zero.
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

local notation "Z" => (⟨0,by simp⟩ : ↥J)
local notation "O" => (⟨1,by simp⟩ : ↥J)

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X] in
private theorem separates
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (y : ↥G) (hy : ∀ p : P, y.val.1 (π p) = 0) : y = 0 := by
  apply holderGraph.ext
  rintro ⟨x,t⟩
  obtain ⟨i,hi,hx,hz⟩ := hc x
  let p : P := ⟨⟨i,hi⟩,⟨(t,(e i).val x),t.property,interior_subset hz⟩⟩
  have he : π p = (x,t) := Prod.ext ((e i).val.left_inv hx) rfl
  rw [← he]
  exact hy p

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X] in
private theorem full_eval
    (T : (↥J × ↥J) → ↥D →L[ℝ] ↥G)
    (he : ∀ d u (p : P), (T d u).val.1 (π p) =
      chartHeat (fun q ↦ metricMatrix (w (max d.1.val (min q.2.val.1 d.2.val)))
        (e q.1) q.2.val.2) u p)
    (u : ↥D) (p : P) :
    (T (Z,O) u).val.1 (π p) =
      chartHeat (fun q ↦ metricMatrix (w q.2.val.1) (e q.1) q.2.val.2) u p := by
  rw [he]
  unfold chartHeat
  dsimp only
  rw [min_eq_left p.2.property.1.2,max_eq_right p.2.property.1.1]

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X] in
private theorem frozen_eval
    (T : (↥J × ↥J) → ↥D →L[ℝ] ↥G)
    (he : ∀ d u (p : P), (T d u).val.1 (π p) =
      chartHeat (fun q ↦ metricMatrix (w (max d.1.val (min q.2.val.1 d.2.val)))
        (e q.1) q.2.val.2) u p)
    (a : ↥J) (u : ↥D) (p : P) :
    (T (a,a) u).val.1 (π p) =
      chartHeat (fun q ↦ metricMatrix (w a.val) (e q.1) q.2.val.2) u p := by
  rw [he]
  unfold chartHeat
  dsimp only
  rw [max_eq_left (min_le_right _ _)]

private theorem frozen_bijective
    (T : (↥J × ↥J) → ↥D →L[ℝ] ↥G)
    (he : ∀ d u (p : P), (T d u).val.1 (π p) =
      chartHeat (fun q ↦ metricMatrix (w (max d.1.val (min q.2.val.1 d.2.val)))
        (e q.1) q.2.val.2) u p)
    (hp : ∀ t ∈ J, IsKahler (w t))
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i)
    (hs : ∀ a : ↥J, ∀ f : ↥G, ∃ u : ↥D, ∀ p : P,
      chartHeat (fun q ↦ metricMatrix (w a.val) (e q.1) q.2.val.2) u p = f.val.1 (π p)) (a : ↥J) :
    Function.Bijective (T (a,a)) := by
  constructor
  · intro u v h
    apply sub_eq_zero.mp
    apply chartHeat_eq_zero (w := fun _ ↦ w a.val) (fun _ _ ↦ hp a a.property) hc ho hk
    intro p
    have hz : T (a,a) (u - v) = 0 := (map_sub _ _ _).trans (sub_eq_zero.mpr h)
    exact (frozen_eval T he a _ p).symm.trans
      (congrArg (fun b : ↥G ↦ b.val.1 (π p)) hz)
  · exact fun f ↦ (hs a f).elim fun u hu ↦
      ⟨u, sub_eq_zero.mp (separates (α := α) hc (T (a,a) u - f) fun p ↦
      sub_eq_zero.mpr ((frozen_eval T he a u p).trans (hu p)))⟩

/-- Autonomous solvability on the same atlas at each time suffices for
a Banach isomorphism for the nonautonomous equation. -/
theorem SmoothMetricFamily.exists_heat_equiv (hw : SmoothMetricFamily w S)
    (hS : 1 < S) (hp : ∀ t ∈ J, IsKahler (w t))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i)
    (hα : 0 < α) (hl : α < 1)
    (hs : ∀ a : ↥J, ∀ f : ↥G, ∃ u : ↥D, ∀ p : P,
      chartHeat (fun q ↦ metricMatrix (w a.val) (e q.1) q.2.val.2) u p = f.val.1 (π p)) :
    ∃ F : ↥D ≃L[ℝ] ↥G, ∀ u (p : P), (F u).val.1 (π p) =
      chartHeat (fun q ↦ metricMatrix (w q.2.val.1) (e q.1) q.2.val.2) u p := by
  have := potentialDomain_complete hc hα ho hk
  refine (hw.exists_heat_operators hS hp hK hc ho hk hα hl).elim fun T h ↦ ?_
  have hT := h.1
  have he := h.2
  let f (p : P) : ↥G →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ y.val.1 (π p)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hi : Function.Injective (T (Z,O)) := by
    intro u v h
    apply sub_eq_zero.mp
    apply chartHeat_eq_zero hp hc ho hk
    intro p
    have hz : T (Z,O) (u - v) = 0 := (map_sub _ _ _).trans (sub_eq_zero.mpr h)
    exact (full_eval T he _ p).symm.trans (congrArg (f p) hz)
  have hr : Function.Surjective (T (Z,O)) := by
    apply surjective_of_time_slices (fun p : P ↦ p.2.val.1) (fun p ↦ p.2.property.1)
      f (separates hc) T hT (frozen_bijective T he hp hc ho hk hs)
    · intro a b u p ha hb
      refine (he (a,b) u p).trans (Eq.trans ?_ (full_eval T he u p).symm)
      unfold chartHeat
      dsimp only
      rw [min_eq_left hb,max_eq_right ha]
    · intro a b u hh p ht
      refine (full_eval T he u p).trans ?_
      exact chartHeat_zero_of_chartHeat (w := fun t ↦ w (max a.val (min t b.val)))
        (fun _ h ↦ hp _ ⟨le_max_of_le_left a.property.1,
          max_le a.property.2 (min_le_of_left_le h.2)⟩) hc ho hk u a.property
        (fun q h ↦ (he (a,b) u q).symm.trans (hh q h)) _ p ht
  exact ⟨ContinuousLinearEquiv.ofBijective (T (Z,O)) (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hr), full_eval T he⟩

end KAWA
