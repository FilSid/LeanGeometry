module

public import LeanGeometry.Analysis.PDE.HolderGraph
public import LeanGeometry.KahlerRicciFlow.ShiftJets

/-!
# The Banach space for the forcing term in KAWA (3.7), k = 2

Use all space-time points and all pairs belonging to each compact subchart.
One common global value on chart overlaps is built into the domain.
The norm uses a maximum instead of a sum. We compare both gauges explicitly.
-/

public section
namespace KAWA
open Filter Set LeanGeometry
open scoped Topology ENNReal Manifold ContDiff

local notation "J" => Icc (0 : ℝ) 1

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
variable (s : Finset X) (e : X → Chart n X) (K : X → Set (Fin n → ℂ)) (α : ℝ)

/-- Spatial Hölder exponent α and temporal exponent α/2 on a finite atlas.
The diagonal is included and has quotient zero. -/
@[expose] noncomputable def chartForcing :=
  holderGraph
    (fun q : (Σ i : ↥s, ↥(J ×ˢ K i) × ↥(J ×ˢ K i)) ↦ ((e q.1).val.symm q.2.1.val.2, (⟨q.2.1.val.1, q.2.1.property.1⟩ : J)))
    (fun q : (Σ i : ↥s, ↥(J ×ˢ K i) × ↥(J ×ˢ K i)) ↦ ((e q.1).val.symm q.2.2.val.2, (⟨q.2.2.val.1, q.2.2.property.1⟩ : J)))
    (fun q : (Σ i : ↥s, ↥(J ×ˢ K i) × ↥(J ×ˢ K i)) ↦ (dist q.2.1.val.2 q.2.2.val.2 ^ 2 +
      |q.2.1.val.1 - q.2.2.val.1|) ^ (α / 2))

instance chartForcing_completeSpace : CompleteSpace ↥(chartForcing s e K α) := by
  unfold chartForcing
  infer_instance

variable {s e K α}

private theorem size_zero (D : Set (Fin n → ℂ)) (f : ℝ → (Fin n → ℂ) → ℝ) :
    chartParabolicSize D 0 α f =
      (⨆ p : J ×ˢ D, ENNReal.ofReal ‖f p.val.1 p.val.2‖) +
      ⨆ p : J ×ˢ D, ⨆ q : J ×ˢ D, ENNReal.ofReal
        ‖(f p.val.1 p.val.2 - f q.val.1 q.val.2) /
          (dist p.val.2 q.val.2 ^ 2 + |p.val.1 - q.val.1|) ^ (α / 2)‖ := by
  have h (r t : ℝ) : ‖(r ^ 2 + |t|) ^ (α / 2)‖ = (r ^ 2 + |t|) ^ (α / 2) :=
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)
  simp only [chartParabolicSize, Nat.zero_add, Finset.sum_range_one, Nat.mul_zero,
    le_refl, ite_true, decide_true, chartDerivativeSize, chartMixed,
    iteratedDerivWithin_zero, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
    ← map_sub, LinearIsometryEquiv.norm_map, norm_div, h]

variable (hc : ∀ y, ∃ i ∈ s, y ∈ (e i).val.source ∧ (e i).val y ∈ interior (K i))

include hc in
private theorem bounds (H : X × ℝ → ℝ) {C : ℝ}
    (h : ∀ i ∈ s, chartParabolicSize (K i) 0 α
      (fun t z ↦ H ((e i).val.symm z,t)) ≤ ENNReal.ofReal C) (hC : 0 ≤ C) :
    (∀ p : X × ↥J, ‖H (p.1,p.2)‖ ≤ C) ∧
    ∀ q : (Σ i : ↥s, ↥(J ×ˢ K i) × ↥(J ×ˢ K i)), ‖(H ((e q.1).val.symm q.2.1.val.2,q.2.1.val.1) -
      H ((e q.1).val.symm q.2.2.val.2,q.2.2.val.1)) /
      (dist q.2.1.val.2 q.2.2.val.2 ^ 2 + |q.2.1.val.1 - q.2.2.val.1|) ^ (α/2)‖ ≤ C := by
  simp_rw [size_zero] at h
  constructor
  · rintro ⟨x,t⟩
    obtain ⟨i,hi,hx,hz⟩ := hc x
    let p : J ×ˢ K i := ⟨(t,(e i).val x),t.property,interior_subset hz⟩
    have hv := iSup_le_iff.mp (le_trans le_self_add (h i hi)) p
    change ENNReal.ofReal ‖H ((e i).val.symm ((e i).val x),t)‖ ≤ _ at hv
    rw [(e i).val.left_inv hx] at hv
    exact (ENNReal.ofReal_le_ofReal_iff hC).mp hv
  · rintro ⟨i,p,q⟩
    exact (ENNReal.ofReal_le_ofReal_iff hC).mp (iSup_le_iff.mp
      (iSup_le_iff.mp (le_trans le_add_self (h i i.property)) p) q)

variable {H : X × ℝ → ℝ}

include hc in
/-- The graph norm is bounded by the finite sum of the order-zero chart gauges. -/
theorem chartForcing_norm_le (u : ↥(chartForcing s e K α))
    (hu : ∀ p : X × ↥J, u.val.1 p = H (p.1,p.2)) :
    ENNReal.ofReal ‖u‖ ≤ ∑ i ∈ s, chartParabolicSize (K i) 0 α
      (fun t z ↦ H ((e i).val.symm z,t)) := by
  by_cases ht : (∑ i ∈ s, chartParabolicSize (K i) 0 α
      (fun t z ↦ H ((e i).val.symm z,t))) = ⊤
  · rw [ht]; exact le_top
  apply (ENNReal.ofReal_le_iff_le_toReal ht).mpr
  apply (holderGraph.norm_le_iff u ENNReal.toReal_nonneg).mpr
  simp only [hu]
  apply bounds hc H _ ENNReal.toReal_nonneg
  intro i hi
  rw [ENNReal.ofReal_toReal ht]
  exact Finset.single_le_sum (f := fun j ↦ chartParabolicSize (K j) 0 α
    (fun t z ↦ H ((e j).val.symm z,t))) (fun _ _ ↦ zero_le) hi

/-- Each of the two summands per chart is controlled by the graph norm. -/
theorem chartParabolicSize_le_norm (u : ↥(chartForcing s e K α))
    (hu : ∀ p : X × ↥J, u.val.1 p = H (p.1,p.2)) (i : X) (hi : i ∈ s) :
    chartParabolicSize (K i) 0 α (fun t z ↦ H ((e i).val.symm z,t)) ≤
      ENNReal.ofReal ‖u‖ + ENNReal.ofReal ‖u‖ := by
  rw [size_zero]
  have h := (holderGraph.norm_le_iff u (norm_nonneg _)).mp le_rfl
  apply add_le_add
  · refine iSup_le fun p ↦ ENNReal.ofReal_le_ofReal ?_
    simpa only [hu] using! h.1 ((e i).val.symm p.val.2, ⟨p.val.1,p.property.1⟩)
  · refine iSup_le fun p ↦ iSup_le fun q ↦ ENNReal.ofReal_le_ofReal ?_
    simpa only [hu] using! h.2 ⟨⟨i,hi⟩,p,q⟩

include hc in
/-- Finite coordinate gauge is equivalent to membership, with no arbitrary
choices of extension outside the closed cylinder. -/
theorem exists_chartForcing_iff :
    (∃ u : ↥(chartForcing s e K α), ∀ p : X × ↥J, u.val.1 p = H (p.1,p.2)) ↔
      (∑ i ∈ s, chartParabolicSize (K i) 0 α (fun t z ↦ H ((e i).val.symm z,t))) < ⊤ := by
  constructor
  · rintro ⟨u,hu⟩
    exact ENNReal.sum_lt_top.mpr fun i hi ↦ (chartParabolicSize_le_norm u hu i hi).trans_lt
      (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)
  intro ht
  let C := ∑ i ∈ s, chartParabolicSize (K i) 0 α (fun t z ↦ H ((e i).val.symm z,t))
  have h : ∀ i ∈ s, chartParabolicSize (K i) 0 α
      (fun t z ↦ H ((e i).val.symm z,t)) ≤ ENNReal.ofReal C.toReal := by
    intro i hi
    rw [ENNReal.ofReal_toReal ht.ne]
    exact Finset.single_le_sum (f := fun j ↦ chartParabolicSize (K j) 0 α
      (fun t z ↦ H ((e j).val.symm z,t))) (fun _ _ ↦ zero_le) hi
  obtain ⟨hv,hd⟩ := bounds hc H h ENNReal.toReal_nonneg
  unfold chartForcing
  exact holderGraph.exists_of_bound (fun p : X × ↥J ↦ H (p.1,p.2)) hv hd

include hc in
/-- The zero-filled delay converges in a complete space of global functions,
under the precise spatial and temporal weights of the order-zero chart gauge.
Only vanishing at time zero is required for this order. -/
theorem SmoothScalarFamily.exists_chartForcing_shift {S : ℝ}
    (hH : SmoothScalarFamily (n := n) H S) (hS : 1 < S) (h0 : ∀ x, H (x,0) = 0)
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hα : 0 < α) (hα' : α < 1) :
    ∃ u : ↥(chartForcing s e K α), (∀ p : X × ↥J, u.val.1 p = H (p.1,p.2)) ∧
      ∃ v : ℝ → ↥(chartForcing s e K α),
        (∀ ε, 0 ≤ ε → ∀ p : X × ↥J,
          (v ε).val.1 p = rightTimeShift ε (fun r ↦ H (p.1,r)) p.2) ∧
        Tendsto v (𝓝[>] 0) (𝓝 u) := by
  let F := fun ε (p : X × ℝ) ↦ rightTimeShift ε (fun r ↦ H (p.1,r)) p.2
  have hj : ∀ j ≤ 0 / 2, ∀ x, iteratedDerivWithin j (fun t ↦ H (x,t)) (Ico 0 S) 0 = 0 := by
    intro j hj x
    have : j = 0 := by omega
    rw [this, iteratedDerivWithin_zero, h0]
  have hs (i : X) := hH.chartParabolic_shift (k := 0) hS hj hα hα' (e i) (hK i).1 (hK i).2
  obtain ⟨u,hu⟩ := (exists_chartForcing_iff (α := α) (H := H) hc).mpr
    (ENNReal.sum_lt_top.mpr fun i _ ↦ (hs i).1)
  have hx (ε : ℝ) : ∃ v : ↥(chartForcing s e K α),
      0 ≤ ε → ∀ p : X × ↥J, v.val.1 p = F ε (p.1,p.2) := by
    by_cases he : 0 ≤ ε
    · obtain ⟨v,hv⟩ := (exists_chartForcing_iff (α := α) (H := F ε) hc).mpr
        (ENNReal.sum_lt_top.mpr fun i _ ↦ (hs i).2.1 ε he)
      exact ⟨v,fun _ ↦ hv⟩
    exact ⟨0,fun h ↦ False.elim (he h)⟩
  choose v hv using hx
  refine ⟨u,hu,v,hv,?_⟩
  let D := fun i ε ↦ chartParabolicSize (K i) 0 α
    (fun t z ↦ F ε ((e i).val.symm z,t) - H ((e i).val.symm z,t))
  have hlim : Tendsto (fun ε ↦ ∑ i ∈ s, D i ε) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum (a := fun _ ↦ 0) (f := D) s (fun i _ ↦ (hs i).2.2))
  have he : Tendsto (fun ε ↦ ENNReal.ofReal ‖v ε - u‖) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    apply chartForcing_norm_le (H := F ε - H) hc
    intro p
    exact congrArg₂ (· - ·) (hv ε (le_of_lt hε) p) (hu p)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def, ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_zero]
    using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp he

end KAWA
