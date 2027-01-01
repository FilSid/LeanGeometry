module

public import LeanGeometry.Ilmanen1995.BranchedEndConstruction
public import LeanGeometry.Ilmanen1995.ExcisedSliceBuffers
public import LeanGeometry.Ilmanen1995.PuncturedEndStretch
public import LeanGeometry.Ilmanen1995.ScaledPuncturedCharts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! # Real coordinates on the smooth surface of a puncture filling

Ilmanen (1995), §4, Theorem 1(iii), pp. 20–21 and 24–25. The ends are constructed in the complex plane with real differentiability.
The material surface in Theorem 1(iii) uses the model ℝ × ℝ. The identity map
relates the two smooth structures without changing any point of the surface.
-/

namespace LeanGeometry.Ilmanen1995

open Function Filter Metric Set TopologicalSpace Topology TauCeti
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)

/-- With the transported real charts, the identification is smooth in both directions. -/
public theorem contMDiff_id_planeOfComplex (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] :
    letI : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
    ContMDiff IP IC ∞ (id : X → X) ∧ ContMDiff IC IP ∞ (id : X → X) := by
  let _ : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
  constructor
  · intro x
    rw [contMDiffAt_iff]
    refine ⟨continuousAt_id, ?_⟩
    have ht : complexToPlaneCLE.symm ⁻¹' (chartAt ℂ x).target ∈ 𝓝 (extChartAt IP x x) := by
      apply complexToPlaneCLE.symm.continuous.continuousAt.preimage_mem_nhds
      apply (chartAt ℂ x).open_target.mem_nhds
      change complexToPlaneCLE.symm (complexToPlaneCLE (chartAt ℂ x x)) ∈ _
      rw [complexToPlaneCLE.symm_apply_apply]
      exact (chartAt ℂ x).map_source (mem_chart_source ℂ x)
    apply complexToPlaneCLE.symm.contDiff.contDiffAt.contDiffWithinAt.congr_of_eventuallyEq
    · filter_upwards [mem_nhdsWithin_of_mem_nhds ht] with p hp
      exact (chartAt ℂ x).right_inv hp
    · exact (chartAt ℂ x).right_inv (show extChartAt IP x x ∈
        complexToPlaneCLE.symm ⁻¹' (chartAt ℂ x).target from mem_of_mem_nhds ht)
  · intro x
    rw [contMDiffAt_iff]
    refine ⟨continuousAt_id, ?_⟩
    have ht : (chartAt ℂ x).target ∈ 𝓝 (extChartAt IC x x) :=
      (chartAt ℂ x).open_target.mem_nhds ((chartAt ℂ x).map_source (mem_chart_source ℂ x))
    apply complexToPlaneCLE.contDiff.contDiffAt.contDiffWithinAt.congr_of_eventuallyEq
    · filter_upwards [mem_nhdsWithin_of_mem_nhds ht] with p hp
      exact congrArg complexToPlaneCLE ((chartAt ℂ x).right_inv hp)
    · exact congrArg complexToPlaneCLE ((chartAt ℂ x).right_inv (mem_of_mem_nhds ht))

local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})

variable {Y ι E : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y]
    [NormedAddCommGroup E] {f : Y → E} {Q A : Set E} {cap r : E → ℝ}
    {a b δ R : ℝ} {φ : ι → 𝔻* → Y} {c : ι → E} {w : ι → ℝ}

/-- Stretch the finitely many ends meeting the buffered cut. Ends over the
same point are separated using uniqueness of the label, even for sheets with
identical ambient image. The map fixes the exterior of the enlarged holes. -/
public theorem ExcisedSliceBuffer.exists_diffeomorph_punctured
    (H : ExcisedSliceBuffer Q cap A a b δ) (hR : R ∈ Ioo a b)
    (hr : ∀ q ∈ Q, r q ∈ Ioo (δ / 2) δ)
    (hf : Continuous f) (havoid : ∀ y, f y ∉ Q)
    (hφ : ∀ i, IsOpenEmbedding (φ i))
    (hat : ∀ i, PunctureFilling.puncturedDiscChart (hφ i) ∈ IsManifold.maximalAtlas IC ∞ Y)
    (hw : ∀ i, 0 < w i)
    (hrad : ∀ i (z : 𝔻*), ‖f (φ i z) - c i‖ = w i * ‖(z : ℂ)‖)
    (hfin : ∀ q ∈ Q, {i | c i = q}.Finite)
    (hcap : ∀ q ∈ Q, ∀ i, c i = q → cap q < w i)
    (hcov : ∀ q ∈ Q, ∀ y, f y ∈ ball q (cap q) → ∃! i, c i = q ∧ y ∈ range (φ i)) :
    letI : ChartedSpace Plane Y := chartedSpacePlaneOfComplex Y
    ∃ V U : Opens Y, (V : Set Y) = f ⁻¹' (ball 0 R \ ⋃ q ∈ Q, closedBall q (r q)) ∧
      (U : Set Y) = f ⁻¹' (ball 0 R \ Q) ∧
      ∃ F : Diffeomorph IP IP V U ∞,
        ∀ y : V, (∀ q ∈ A, f y.val ∉ ball q (3 * δ)) → (F y).val = y.val := by
  let _ : ChartedSpace Plane Y := chartedSpacePlaneOfComplex Y
  let J := ↥(c ⁻¹' A)
  have hj : (c ⁻¹' A).Finite :=
    (H.finite.biUnion (fun q hq ↦ hfin q (H.subset hq))).subset fun i hi ↦
      mem_iUnion₂.mpr ⟨c i, hi, rfl⟩
  let _ : Finite J := hj.to_subtype
  have hδ := H.width_pos
  have h3 : 0 < 3 * δ := by linarith
  have h4 : 3 * δ < 4 * δ := by linarith
  have hq (i : J) : c i.val ∈ Q := H.subset i.property
  let l (i : J) := 3 * δ / w i.val
  have hl (i : J) : 0 < l i := div_pos h3 (hw _)
  have hl1 (i : J) : l i < 1 := (div_lt_one (hw _)).mpr
    (h4.trans ((H.below _ i.property).trans (hcap _ (hq i) i.val rfl)))
  have hcharts (i : J) :
      ∃ e : OpenPartialHomeomorph Y ℂ, e.target = ball (0 : ℂ) 1 \ {0} ∧
        e.source = φ i.val '' {z | ‖(z : ℂ)‖ < l i} ∧
        ContMDiffOn IC IC ∞ e e.source ∧ ContMDiffOn IC IC ∞ e.symm e.target ∧
        ∀ z, e (φ i.val z) = (l i)⁻¹ • (z : ℂ) := by
    obtain ⟨e, ht, hs, he, he', heval⟩ := exists_scaledPuncturedCharts
      (l := fun _ ↦ l i) hφ hat (fun _ ↦ hl i) (fun _ ↦ hl1 i)
    exact ⟨e i.val, ht _, hs _, he _, he' _, heval _⟩
  choose e ht hs he he' heval using hcharts
  have hn (i : J) (y : Y) (hy : y ∈ (e i).source) :
      ‖f y - c i.val‖ = 3 * δ * ‖e i y‖ := by
    have h := norm_sub_eq_scaledPuncturedChart (hs i) (heval i) (hl i) (hrad i.val) y hy
    rwa [show w i.val * l i = 3 * δ by
      rw [mul_comm, show l i = 3 * δ / w i.val from rfl, div_mul_cancel₀ _ (hw _).ne']] at h
  have hsmall (i : J) (y : Y) (hy : y ∈ (e i).source) : f y ∈ ball (c i.val) (3 * δ) := by
    have hi := (e i).map_source hy
    rw [ht i] at hi
    rw [mem_ball, dist_eq_norm, hn i y hy]
    exact mul_lt_of_lt_one_right h3 (mem_ball_zero_iff.mp hi.1)
  have hrange (i : J) {y : Y} (hy : y ∈ (e i).source) : y ∈ range (φ i.val) := by
    rw [hs i] at hy
    exact image_subset_range _ _ hy
  have hd : Pairwise (Disjoint on fun i ↦ (e i).source) := by
    intro i j hij
    apply disjoint_left.mpr
    intro y hi hj'
    have hi' := hsmall i y hi
    have hj'' := hsmall j y hj'
    by_cases hc : c i.val = c j.val
    · have ht' := hcov _ (hq i) y (ball_subset_ball (h4.trans (H.below _ i.property)).le hi')
      exact hij (Subtype.ext (ht'.unique ⟨rfl, hrange i hi⟩ ⟨hc.symm, hrange j hj'⟩))
    · exact disjoint_left.mp (H.disjoint i.property j.property hc)
        (ball_subset_closedBall (ball_subset_ball h4.le hi'))
        (ball_subset_closedBall (ball_subset_ball h4.le hj''))
  let U : Opens Y := ⟨f ⁻¹' ball 0 R, isOpen_ball.preimage hf⟩
  have hu (i : J) : (e i).source ⊆ U := fun y hy ↦
    ball_subset_ball hR.1.le (H.inside _ i.property
      (ball_subset_closedBall (ball_subset_ball h4.le (hsmall i y hy))))
  let α (i : J) := r (c i.val) / (3 * δ)
  have hα (i : J) : 0 < α i := div_pos ((half_pos hδ).trans (hr _ (hq i)).1) h3
  have hα' (i : J) : α i < 1 / 2 :=
    (div_lt_iff₀ h3).mpr (by linarith [(hr _ (hq i)).2])
  have hc (i : J) := isClosed_scaledPuncturedChart (ht i) (hs i) (heval i) (hl i) hf
    (fun y heq ↦ havoid y (heq.symm ▸ hq i)) (hrad i.val)
  have hfwd (i : J) : ContMDiffOn IP IC ∞ (e i) (e i).source :=
    (he i).comp (contMDiff_id_planeOfComplex Y).1.contMDiffOn (mapsTo_id _)
  have hbwd (i : J) : ContMDiffOn IC IP ∞ (e i).symm (e i).target :=
    (contMDiff_id_planeOfComplex Y).2.comp_contMDiffOn (he' i)
  obtain ⟨V, hV, F, hF, _⟩ := exists_puncturedEnd_stretch U e α ht hu hd hfwd hbwd hα hα' hc
  refine ⟨V, U, ?_, ?_, F, fun y hy ↦ hF y (fun i hi ↦ (hy _ i.property
    (hsmall i y.val hi)).elim)⟩
  · have heq : (⋃ i, {y ∈ (e i).source | ‖e i y‖ ≤ α i}) =
        f ⁻¹' ⋃ q ∈ A, closedBall q (r q) := by
      ext y
      rw [mem_iUnion, mem_preimage, mem_iUnion₂]
      constructor
      · rintro ⟨i, hi, hle⟩
        refine ⟨c i.val, i.property, ?_⟩
        rw [mem_closedBall, dist_eq_norm, hn i y hi, mul_comm]
        exact (le_div_iff₀ h3).mp hle
      · rintro ⟨q, hqA, hy⟩
        have hqQ := H.subset hqA
        have hr3 : r q < 3 * δ := by linarith [(hr q hqQ).2]
        obtain ⟨i, ⟨hci, ⟨z, hz⟩⟩, _⟩ := hcov q hqQ y
          (closedBall_subset_ball (hr3.trans (h4.trans (H.below q hqA))) hy)
        subst q
        let j : J := ⟨i, hqA⟩
        rw [mem_closedBall, dist_eq_norm] at hy
        have hy' : y ∈ (e j).source := by
          rw [hs j]
          refine ⟨z, ?_, hz⟩
          change ‖(z : ℂ)‖ < 3 * δ / w i
          rw [lt_div_iff₀ (hw i), mul_comm, ← hrad i z, hz]
          exact hy.trans_lt hr3
        refine ⟨j, hy', (le_div_iff₀ h3).mpr ?_⟩
        rw [mul_comm, ← hn j y hy']
        exact hy
    rw [hV, heq, H.sdiff_biUnion (ball_subset_closedBall.trans
      (closedBall_subset_closedBall hR.2.le))
      (fun q hq' ↦ closedBall_subset_closedBall (by linarith [(hr q hq').2]))]
    rfl
  · ext y
    exact ⟨fun hy ↦ ⟨hy, havoid y⟩, fun hy ↦ hy.1⟩

end LeanGeometry.Ilmanen1995
