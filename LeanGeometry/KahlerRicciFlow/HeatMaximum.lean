module

public import LeanGeometry.KahlerRicciFlow.HeatApproximation
import Mathlib.Topology.Order.ProjIcc

/-!
# Maximum principle and causality on the zero-trace potential domain

For Tosatti, KAWA §3.3, (3.10), a uniform operator bound on any prefix of
the cylinder controls the values on that prefix. The proof uses only the
positivity of the metric and works at every exponent. If the residual
vanishes through a time, the slices there vanish, so even changing the
coefficient cannot produce a residual on the earlier interval.
-/

public section
namespace KAWA

open Set Matrix
open scoped Manifold ContDiff ENNReal ComplexOrder

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 660000

local notation "J" => Icc (0 : ℝ) 1
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {s : Finset X} {e : X → Chart n X} {K U : X → Set (Fin n → ℂ)}
  {α β : ℝ} {w : ℝ → ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "P" => ChartPoints s K
local notation "D" => (potentialDomain s e K U α)
local notation "G" => (chartForcing s e K β)
local notation "clip" => (projIcc (0 : ℝ) 1 zero_le_one)
local notation "slice(" u "," t ")" => (fun y ↦ u (y,t))

private theorem heat_on_prefix
    (hp : ∀ t ∈ J, IsKahler (w t))
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    {T C : ℝ} (hT : T ≤ 1) (F : X × ℝ → ℝ)
    (hf : ContinuousOn F (univ ×ˢ Icc 0 T)) (h₀ : ∀ x, F (x,0) = 0)
    (hs : ∀ t ∈ J, ∀ i : Chart n X, ∀ z ∈ i.val.target,
      ContDiffAt ℝ 2 (slice(F,t) ∘ i.val.symm) z)
    (R : X × ↥J → ℝ) (hR : ∀ x, ∀ t : ↥J, 0 < t.val →
      HasDerivWithinAt (fun q ↦ F (x,q)) (R (x,t)) (Iio t.val) t.val)
    (he : ∀ p : P, p.2.val.1 ∈ Ioc 0 T → |R (chartPoint e p) -
      ((metricMatrix (w p.2.val.1) (e p.1) p.2.val.2)⁻¹ *
        chartLevi slice(F,p.2.val.1) (e p.1) p.2.val.2).trace.re| ≤ C)
    (x : X) {t : ℝ} (ht : t ∈ Icc 0 T) : |F (x,t)| ≤ t * C := by
  let c : X → Chart n X := fun x ↦ ⟨chartAt V x, chart_mem_atlas _ x⟩
  let a := fun p : X × ℝ ↦ metricMatrix (w p.2) (c p.1) ((c p.1).val p.1)
  let g := fun p : X × ℝ ↦ R (p.1,clip p.2) -
    ((a p)⁻¹ * chartLevi slice(F,p.2) (c p.1) ((c p.1).val p.1)).trace.re
  have hz (y : X) : (c y).val y ∈ (c y).val.target :=
    (c y).val.map_source (mem_chart_source _ _)
  have hJ {r : ℝ} (hr : r ∈ Ioc 0 T) : r ∈ J := ⟨hr.1.le, hr.2.trans hT⟩
  have hpos : ∀ r ∈ Ioc 0 T, ∀ y, (a (y,r)).PosDef :=
    fun r hr y ↦ metricMatrix_posDef (hp r (hJ hr)) (c y) (hz y)
  have hs' : ∀ r ∈ Ioc 0 T, ∀ y, ContDiffAt ℝ 2
      (slice(F,r) ∘ (chartAt V y).symm) (chartAt V y y) :=
    fun r hr y ↦ hs r (hJ hr) (c y) _ (hz y)
  rw [mul_comm, ← zero_add (C * t)]
  refine linear_heat_abs_le (h := g) hf (fun y ↦ abs_nonpos_iff.mpr (h₀ y)) ?_ hpos hs' ?_ x ht
  · intro r hr y
    obtain ⟨i,hi,hy,hy'⟩ := hc y
    let p : P := ⟨⟨i,hi⟩,⟨(r,(e i).val y),hJ hr,interior_subset hy'⟩⟩
    have hπ : chartPoint e p = (y,⟨r,hJ hr⟩) := Prod.ext ((e i).val.left_inv hy) rfl
    have hl : (c y).val.symm ((c y).val y) = y := (c y).val.left_inv (mem_chart_source _ _)
    have hh := trace_chartLevi_change (u := slice(F,r)) (hp r (hJ hr)) (c y) (e i) (hz y)
      (hl.symm ▸ hy) (hs r (hJ hr) (e i) _ ((e i).val.map_source (by rw [hl]; exact hy)))
    rw [hl] at hh
    have hb := he p hr
    rw [hπ] at hb
    dsimp only [g,a]
    rw [hh, projIcc_of_mem _ (hJ hr)]
    exact hb
  · intro r hr y
    change HasDerivWithinAt _ (((a (y,r))⁻¹ *
      chartLevi slice(F,r) (c y) ((c y).val y)).trace.re + g (y,r)) _ _
    dsimp only [g]
    rw [add_sub_cancel, projIcc_of_mem _ (hJ hr)]
    exact hR y ⟨r,hJ hr⟩ hr.1

/-- A residual bound through any earlier time suffices for the sharp
pointwise bound. Only positive times enter the comparison argument. -/
theorem chartHeat_abs_le_on
    (hp : ∀ t ∈ J, IsKahler (w t))
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i) (u : ↥D)
    {T C : ℝ} (hT : T ≤ 1)
    (he : ∀ p : P, p.2.val.1 ∈ Ioc 0 T → |chartHeat
      (fun q ↦ metricMatrix (w q.2.val.1) (e q.1) q.2.val.2) u p| ≤ C)
    (x : X) {t : ℝ} (ht : t ∈ Icc 0 T) : |potentialValue u (x,t)| ≤ t * C := by
  have hf : ContinuousOn (potentialValue u) (univ ×ˢ Icc 0 T) :=
    (u.val.1.continuous.comp
      (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd))).continuousOn
  exact heat_on_prefix hp hc hT _ hf (fun y ↦ (u.property.1 y).1)
    (potentialValue_contDiffAt hc ho hk u) u.val.2.1.val.1 (potentialTime_spec u) he x ht

/-- The sharp data-to-value estimate on the unit cylinder, including both
endpoints. The right hand side may be nonzero at time zero. -/
theorem chartHeat_abs_le
    (hp : ∀ t ∈ J, IsKahler (w t))
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i) (u : ↥D)
    (f : ↥G)
    (he : ∀ p : P, chartHeat
      (fun q ↦ metricMatrix (w q.2.val.1) (e q.1) q.2.val.2) u p = f.val.1 (chartPoint e p))
    (x : X) {t : ℝ} (ht : t ∈ J) : |potentialValue u (x,t)| ≤ t * ‖f.val.1‖ := by
  refine chartHeat_abs_le_on hp hc ho hk u le_rfl (fun p _ ↦ ?_) x ht
  rw [he, ← Real.norm_eq_abs]
  exact lp.norm_apply_le_norm ENNReal.top_ne_zero _ _

/-- Control of the zeroth-order norm in the potential graph by the
uniform norm of the forcing term. -/
theorem chartHeat_sup_le
    (hp : ∀ t ∈ J, IsKahler (w t))
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i) (u : ↥D)
    (f : ↥G)
    (he : ∀ p : P, chartHeat
      (fun q ↦ metricMatrix (w q.2.val.1) (e q.1) q.2.val.2) u p = f.val.1 (chartPoint e p)) :
    ‖u.val.1‖ ≤ ‖f.val.1‖ := by
  apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
  rintro ⟨x,t⟩
  have h := chartHeat_abs_le hp hc ho hk u f he x t.property
  unfold potentialValue at h
  dsimp only at h
  rw [projIcc_of_mem _ t.property] at h
  rw [Real.norm_eq_abs]
  exact h.trans (mul_le_of_le_one_left (norm_nonneg _) t.property.2)

/-- A zero residual on a closed time prefix forces zero slices there. -/
theorem potentialValue_zero_of_chartHeat
    (hp : ∀ t ∈ J, IsKahler (w t))
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i) (u : ↥D)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (he : ∀ p : P, p.2.val.1 ≤ t₀ → chartHeat
      (fun q ↦ metricMatrix (w q.2.val.1) (e q.1) q.2.val.2) u p = 0)
    (x : X) {t : ℝ} (ht : t ∈ Icc 0 t₀) : potentialValue u (x,t) = 0 := by
  have h := chartHeat_abs_le_on hp hc ho hk u ht₀.2 (C := 0)
    (fun p h ↦ abs_nonpos_iff.mpr (he p h.2)) x ht
  rw [mul_zero] at h
  exact abs_nonpos_iff.mp h

private theorem replace_matrix (a b : Matrix (Fin n) (Fin n) ℂ)
    {q : Matrix (Fin n) (Fin n) ℂ} (d : ℝ) (hq : q = 0)
    (h : d - (a⁻¹ * q).trace.re = 0) : d - (b⁻¹ * q).trace.re = 0 := by
  rw [hq, mul_zero] at h ⊢
  exact h

/-- Changing the metric preserves the zero residual through the same
time, including the interface. No regularity of the new matrix is needed. -/
theorem chartHeat_zero_of_chartHeat
    (hp : ∀ t ∈ J, IsKahler (w t))
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i) (u : ↥D)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (he : ∀ p : P, p.2.val.1 ≤ t₀ → chartHeat
      (fun q ↦ metricMatrix (w q.2.val.1) (e q.1) q.2.val.2) u p = 0)
    (B : P → Matrix (Fin n) (Fin n) ℂ) (p : P) (h : p.2.val.1 ≤ t₀) :
    chartHeat B u p = 0 := by
  have hslice : (fun y ↦ potentialValue u (y,p.2.val.1)) = 0 := funext fun x ↦
    potentialValue_zero_of_chartHeat hp hc ho hk u ht₀ he x ⟨p.2.property.1.1,h⟩
  have hz : chartLevi (fun y ↦ potentialValue u (y,p.2.val.1)) (e p.1) p.2.val.2 = 0 := by
    rw [hslice]
    ext i j
    simp [chartLevi, Function.comp_def, leviMatrix, leviValue]
    rfl
  exact replace_matrix (metricMatrix (w p.2.val.1) (e p.1) p.2.val.2) (B p)
    (u.val.2.1.val.1 (chartPoint e p)) hz (he p h)

/-- The kernel is trivial in the concrete potential domain. -/
theorem chartHeat_eq_zero
    (hp : ∀ t ∈ J, IsKahler (w t))
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i) (u : ↥D)
    (he : ∀ p : P, chartHeat
      (fun q ↦ metricMatrix (w q.2.val.1) (e q.1) q.2.val.2) u p = 0) : u = 0 := by
  apply potentialValue_eq_zero
  exact fun x t ht ↦ potentialValue_zero_of_chartHeat hp hc ho hk u
    ⟨zero_le_one,le_rfl⟩ (fun p _ ↦ he p) x ht

end KAWA
