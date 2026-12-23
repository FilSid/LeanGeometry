module
import LeanGeometry.Compat.Varifold.FirstVariation.Basic
import Mathlib.Analysis.Calculus.FDeriv.Const

open LeanGeometry LeanGeometry.Compat MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E] {m : ℕ} {U : Set E}
  {V : Measure (E × OpenGA.Grassmannian E m)} {X : E → E}

-- Measurable opens suffice to rule out the nonintegrable fallback in both models.
example (hV : GMT.Varifold.IsOn U V) (hX : GMT.Varifold.IsTestFieldOn U X) :
    Integrable (GMT.Varifold.tangentialDivergence X) V ∧
    Integrable (fun q ↦ MeasureTheory.tangentialDivergence q.2 X q.1) (toPaperLib V) := by
  suffices hi : Integrable (GMT.Varifold.tangentialDivergence X) V from
    ⟨hi, measurableEmbedding_position_projection.integrable_map_iff.mpr hi⟩
  have hc : Continuous (GMT.Varifold.tangentialDivergence (m := m) X) :=
    (continuous_tangentialDivergence hX.1).comp
      (continuous_fst.prodMk (OpenGA.Grassmannian.continuous_projection.comp continuous_snd))
  let C : Set (E × OpenGA.Grassmannian E m) := tsupport X ×ˢ univ
  have hcpt : IsCompact C := hX.2.1.isCompact.prod isCompact_univ
  have hfinite : V C < ⊤ := by
    have hmeas := (isClosed_tsupport X).measurableSet
    simpa only [C, prod_univ, GMT.Varifold.weight_apply V hmeas] using
      hV.2.2 _ hX.2.1.isCompact hX.2.2
  have hsub : Function.support (GMT.Varifold.tangentialDivergence X) ⊆ C := by
    intro p hp
    refine ⟨?_, mem_univ _⟩
    by_contra hx
    apply hp
    simp [GMT.Varifold.tangentialDivergence, fderiv_of_notMem_tsupport ℝ hx]
  exact (integrableOn_iff_integrable_of_support_subset hsub).mp
    (hc.continuousOn.integrableOn_of_subset_isCompact hcpt hcpt.measurableSet Subset.rfl hfinite.ne)
