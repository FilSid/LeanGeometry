module
import LeanGeometry.Compat.Varifold.Stationary
import Mathlib.Analysis.Calculus.FDeriv.Const

open LeanGeometry LeanGeometry.GMT.Varifold LeanGeometry.Compat MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E] {m : ℕ}

-- The excluded point carries the whole mass, invisible to each interior test.
-- Reflection must still reject stationarity, even though the domain is open.
example (x : E) (P : OpenGA.Grassmannian E m) :
    IsOpen ({x}ᶜ : Set E) ∧
    (∀ ⦃X : E → E⦄, IsC1CompactlySupportedOn {x}ᶜ X →
      varifoldFirstVariation (toPaperLib (Measure.dirac (x, P))) X = 0) ∧
    ¬ IsStationaryVarifoldOn m {x}ᶜ (toPaperLib (Measure.dirac (x, P))) := by
  refine ⟨isClosed_singleton.isOpen_compl, ?_, ?_⟩
  · intro X hX
    have h : x ∉ tsupport X := fun hx ↦ hX.2.2 hx rfl
    rw [toPaperLib_firstVariation, firstVariation, integral_dirac]
    simp [GMT.Varifold.tangentialDivergence, fderiv_of_notMem_tsupport ℝ h]
  · intro h
    have hm := (toPaperLib_stationary_iff.mp h).1.2.1
    rw [weight, Measure.map_dirac' measurable_fst, compl_compl,
      Measure.dirac_apply_of_mem (mem_singleton x)] at hm
    exact one_ne_zero hm
