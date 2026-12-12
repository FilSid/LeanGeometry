module

public import LeanGeometry.GMT.QValued.DLSApproxNorm
public import LeanGeometry.GMT.QValued.LipschitzSobolev

/-! # Controlling the DLS distance of a Lipschitz truncation

Locality on the coincidence set removes its contribution. On the
remaining set each row is bounded by the input gradient size and the
Lipschitz constant. The value of the extension is bounded by comparing
to all points of agreement and using the norm on that set.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Filter Metric Set Topology Module TopologicalSpace
open scoped ENNReal NNReal
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {p : ℝ≥0∞} {Ω : Opens (Source m)}
    {T : ℕ → Sym (Source n) Q} {u v z : DLSProbeData (Ω : Set (Source m)) p}
    {f g : Source m → Sym (Source n) Q}
local notation "ν" => volume.restrict (Ω : Set (Source m))

/-- The scalar function G(f,Q⟦0⟧). -/
@[expose] def dlsValueSize (f : Source m → Sym (Source n) Q) (x : Source m) :=
  matchingDist (f x) (Sym.replicate Q 0)

theorem RepresentsDLSMap.valueSize_memLp (hf : RepresentsDLSMap T f u) :
    MemLp (dlsValueSize f) p ν := by
  obtain ⟨_,hb⟩ := hf.1.2.2
  exact (hb.2 _).1

theorem RepresentsDLSMap.mismatch_measurable (hT : DenseRange T)
    (hf : RepresentsDLSMap T f u) (hg : RepresentsDLSMap T g v) :
    NullMeasurableSet (dlsMismatch f g) ν := by
  refine (nullMeasurableSet_lt (aemeasurable_const (b := (0:ℝ)))
    (Lp.aestronglyMeasurable ((u none).gap (v none))).aemeasurable).congr ?_
  filter_upwards [hf.value_gap hg hT] with x hx
  exact propext (hx ▸ (show 0 < dist (f x) (g x) ↔ f x ≠ g x from dist_pos))

/-- The collapsed map has zero derivative size in the metric model. -/
theorem dls_size_zero (hb : Bornology.IsBounded (Ω : Set (Source m))) (hT : DenseRange T)
    (hz : RepresentsDLSMap T (fun _ => Sym.replicate Q 0) z) : dlsDerivativeSize z = 0 := by
  have hl : LipschitzWith 0 (fun _ : Source m => Sym.replicate Q (0 : Source n)) :=
    LipschitzWith.const' _
  have h := hz.least Ω.isOpen hb hT
  have hc := h.2 _ (memMetricSobolev_of_lipschitz Ω Ω.isOpen hb
    (K := 0) hl.dist_le_mul p hz.1.1).2
  have he (j : Fin m) : ∀ᵐ x ∂ν, (⨆ i, |(z (some j)).entry i x|) = 0 := by
    filter_upwards [hc j,(h.1.1 j).2] with x hx hy using le_antisymm hx hy
  apply Lp.ext
  filter_upwards [hz.derivativeSize_eq Ω.isOpen hb hT h,ae_all_iff.mpr he,Lp.coeFn_zero ℝ p ν]
    with x hx hy he'
  exact (show dlsDerivativeSize z x = 0 by simp [hx,hy]).trans he'.symm

variable [Fact (1 ≤ p)]

theorem RepresentsDLSMap.valueSize_le_dist (hf : RepresentsDLSMap T f u)
    (hz : RepresentsDLSMap T (fun _ => Sym.replicate Q 0) z) (hT : DenseRange T) :
    (eLpNorm (dlsValueSize f) p ν).toReal ≤ dist u z := by
  rw [hf.dist_eq hz hT]
  exact le_add_of_nonneg_right (by positivity)

theorem dls_size_le_dist (hb : Bornology.IsBounded (Ω : Set (Source m))) (hT : DenseRange T)
    (hz : RepresentsDLSMap T (fun _ => Sym.replicate Q 0) z) (u : DLSProbeData (Ω : Set (Source m)) p) :
    ‖dlsDerivativeSize u‖ ≤ dist u z := by
  simpa only [dls_size_zero hb hT hz,dist_zero_right,NNReal.coe_one,one_mul] using
    dls_derivativeSize_lipschitz.dist_le_mul u z

private theorem truncation_value (hb : Bornology.IsBounded (Ω : Set (Source m))) (hT : DenseRange T)
    (hf : RepresentsDLSMap T f u) (hg : RepresentsDLSMap T g v)
    (hz : RepresentsDLSMap T (fun _ => Sym.replicate Q 0) z) {K : ℝ≥0}
    (hl : LipschitzWith K g) (hm : g = (fun _ => Sym.replicate Q 0) ∨
      ν (dlsMismatch f g) < ν univ / 2) (x : Source m) (hx : x ∈ Ω) :
    dlsValueSize g x ≤ (min 1 ((ν).real univ / 2))⁻¹ * dist u z + K * diam (Ω : Set (Source m)) := by
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  rcases hm with rfl|hm
  · rw [dlsValueSize,matchingDist_self]
    positivity
  rw [← sub_le_iff_le_add]
  refine (dls_const_le_norm hf.1.1 hf.valueSize_memLp hm ?_
    (hf.mismatch_measurable hT hg)).trans
      (mul_le_mul_of_nonneg_left (hf.valueSize_le_dist hz hT) (by positivity))
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y hy he
  have he' : f y = g y := not_ne_iff.mp he
  rw [dlsValueSize,dlsValueSize,he',sub_le_iff_le_add,add_comm]
  exact (dist_triangle (g x) (g y) (Sym.replicate Q 0)).trans
    (add_le_add_left ((hl.dist_le_mul x y).trans
      (mul_le_mul_of_nonneg_left (dist_le_diam_of_mem hb hx hy) K.coe_nonneg)) _)

/-- Local error estimate for (4.3), with all input norms localized to the mismatch set.
The last two terms account for the values and derivatives of the extension. -/
theorem dls_truncation_distance (hb : Bornology.IsBounded (Ω : Set (Source m))) (hT : DenseRange T)
    (hf : RepresentsDLSMap T f u) (hg : RepresentsDLSMap T g v)
    (hz : RepresentsDLSMap T (fun _ => Sym.replicate Q 0) z) {K : ℝ≥0}
    (hl : LipschitzWith K g) (hm : g = (fun _ => Sym.replicate Q 0) ∨
      ν (dlsMismatch f g) < ν univ / 2) :
    dist u v ≤ dlsOnNorm p ν (dlsMismatch f g) (dlsValueSize f) +
      m * dlsOnNorm p ν (dlsMismatch f g) (dlsDerivativeSize u) +
      (min 1 ((ν).real univ / 2))⁻¹ * dist u z * dlsOnNorm p ν (dlsMismatch f g) (fun _ => 1) +
      (diam (Ω : Set (Source m)) + m) * (K * dlsOnNorm p ν (dlsMismatch f g) (fun _ => 1)) := by
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let S := dlsMismatch f g
  let a := (min 1 ((ν).real univ / 2))⁻¹ * dist u z + K * diam (Ω : Set (Source m))
  have hv : dist (u none) (v none) ≤ dlsOnNorm p ν S (dlsValueSize f) +
      a * dlsOnNorm p ν S (fun _ => 1) := by
    rw [DLSProbeRow.dist_eq]
    refine dlsOnNorm_gap_le hf.1.1 hf.valueSize_memLp (by unfold a; positivity) _ ?_ ?_
    · filter_upwards [hf.value_gap hg hT] with x hx he
      rw [hx,show f x = g x from not_ne_iff.mp he,matchingDist_self]
    filter_upwards [hf.value_gap hg hT,ae_restrict_mem Ω.isOpen.measurableSet] with x hx hx'
    rw [hx,abs_of_nonneg (show 0 ≤ matchingDist (f x) (g x) from dist_nonneg (x := f x) (y := g x))]
    exact (dist_triangle_right (f x) (g x) (Sym.replicate Q 0)).trans
      (add_le_add_right (truncation_value hb hT hf hg hz hl hm x hx') _)
  have hd (j : Fin m) : dist (u (some j)) (v (some j)) ≤ dlsOnNorm p ν S (dlsDerivativeSize u) +
      K * dlsOnNorm p ν S (fun _ => 1) := by
    rw [DLSProbeRow.dist_eq]
    exact dlsOnNorm_gap_le hf.1.1 (Lp.memLp _) K.coe_nonneg _
      ((hf.gap_zero_on_eq hb hg j).mono fun x hx he => hx (not_ne_iff.mp he))
      (hf.gap_le_size_add hb hT hg hl j)
  rw [dls_probeData_dist]
  refine (add_le_add hv (Finset.sum_le_sum fun j _ => hd j)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold a S
  ring

end LeanGeometry.QValued
