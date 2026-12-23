module
import LeanGeometry.Compat.Varifold.Integral
import LeanGeometry.Compat.Varifold.Plane
import Mathlib.MeasureTheory.Measure.Support

open LeanGeometry.Compat LeanGeometry.GMT LeanGeometry.GMT.Varifold MeasureTheory Set
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m : ℕ}

-- Delete a Hausdorff-null closed set even if it intersects the original carrier.
-- No change to the joint measure. This is an auxiliary client result only.
private theorem omit_closed {V : Measure (E × OpenGA.Grassmannian E m)}
    (h : IsIntegralOn univ V) (C : Set E) (hc : IsClosed C) (hn : μHE[m] C = 0) :
    IsIntegralOn Cᶜ V := by
  obtain ⟨M, θ, P, r, hi⟩ := h
  have ha : ∀ᵐ x ∂μHE[m], x ∈ Cᶜ := ae_iff.mpr (by simpa)
  have hM : (M ∩ Cᶜ : Set E) =ᵐ[μHE[m]] M := by
    filter_upwards [ha] with x hx
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx⟩⟩
  have hrestrict := Measure.restrict_congr_set hM
  have hzero : weight V C = 0 := by
    rw [r.weight_eq]
    exact withDensity_absolutelyContinuous _ _ (le_zero_iff.mp
      ((Measure.restrict_le_self (μ := μHE[m]) (s := M) C).trans hn.le))
  refine ⟨M ∩ Cᶜ, Cᶜ.indicator θ, P, ?_, ?_⟩
  · refine ⟨⟨hc.isOpen_compl, by simpa using hzero,
      fun K hK _ ↦ r.varifold.2.2 K hK (subset_univ _)⟩, inter_subset_right,
      r.measurableSet.inter hc.measurableSet.compl, r.rectifiable.mono inter_subset_left,
      ?_, r.measurableDensity.indicator hc.measurableSet.compl, ?_, ?_, r.measurablePlane,
      ?_, ?_⟩
    · intro K hK _
      exact lt_of_le_of_lt (measure_mono (show (M ∩ Cᶜ) ∩ K ⊆ M ∩ K from fun _ hx ↦ ⟨hx.1.1, hx.2⟩))
        (r.finiteArea K hK (subset_univ _))
    · refine (r.integrableDensity.mono_set (subset_univ _)).congr ?_
      filter_upwards [ae_restrict_mem hc.measurableSet.compl] with x hx
      rw [indicator_of_mem hx]
    · intro x
      by_cases hx : x ∈ Cᶜ
      · rw [indicator_of_mem hx, r.positive]
        exact ⟨fun h ↦ ⟨h, hx⟩, fun h ↦ h.1⟩
      · simp [hx]
    · filter_upwards [r.tangent] with x hx hm
      rw [HasUnitTangentAt, hrestrict]
      exact hx hm.1
    · rw [hrestrict, r.graph]
      refine congrArg (Measure.map (fun x ↦ (x, P x))) (withDensity_congr_ae ?_)
      filter_upwards [ae_restrict_of_ae ha] with x hx
      rw [indicator_of_mem hx]
  · filter_upwards [hi] with x hx hm
    rw [indicator_of_mem hm.2]
    exact hx hm.1

-- Tested at a genuine missing point. Ambient support can reach the boundary.
example (hm : 0 < m) (P : OpenGA.Grassmannian E m) :
    let W := toPaperLib (planeVarifold P)
    IsIntegralVarifoldOn m ({0}ᶜ : Set E) W ∧
    varifoldWeight m W {0} = 0 ∧ (0 : E) ∈ (varifoldWeight m W).support := by
  intro W
  have hn : μHE[m] ({0} : Set E) = 0 :=
    (Measure.euclideanHausdorffMeasure_zero_or_top hm {0}).resolve_right (by simp)
  have h := omit_closed (isIntegralOn_planeVarifold P) {0} isClosed_singleton hn
  refine ⟨toPaperLib_integral hm h, ?_⟩
  rw [show W = toPaperLib (planeVarifold P) from rfl, toPaperLib_weight, weight_planeVarifold]
  refine ⟨le_zero_iff.mp ((Measure.restrict_le_self _).trans hn.le), ?_⟩
  rw [restrict_plane_eq_map_volume, Measure.mem_support_iff_forall]
  intro U hU
  have he : MeasurableEmbedding (Subtype.val : P.plane → E) :=
    MeasurableEmbedding.subtype_coe P.plane.isClosed_of_finiteDimensional.measurableSet
  rw [he.map_apply]
  exact Measure.measure_pos_of_mem_nhds _ ((continuous_subtype_val.continuousAt
    (x := (0 : P.plane))).preimage_mem_nhds hU)

#print axioms omit_closed
