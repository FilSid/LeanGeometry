module
import LeanGeometry.Compat.Brakke.PaperLib
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real

open LeanGeometry.MeanCurvatureFlow.Brakke Set
open scoped Topology ContDiff

-- A slab test need not be the restriction of any globally nonnegative C¹ test.
-- At the initial time its right derivative can be positive at a zero.
private theorem nonextendible (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ φ : E × ℝ → ℝ, IsTestOn univ 0 1 φ ∧
      ¬ ∃ g : E × ℝ → ℝ, ContDiff ℝ 1 g ∧ (∀ p, 0 ≤ g p) ∧
        EqOn g φ (univ ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨f, _, hc, hd, hn, h1⟩ :=
    exists_contDiff_tsupport_subset (n := 1) (Filter.univ_mem : univ ∈ 𝓝 (0 : E))
  let φ : E × ℝ → ℝ := fun p ↦ p.2 * f p.1
  refine ⟨φ, ⟨?_, tsupport f, hc.isCompact, subset_univ _, ?_⟩, ?_⟩
  · exact fun p hp ↦ ⟨(contDiff_snd.mul (hd.comp contDiff_fst)).contDiffAt,
      mul_nonneg hp.2.1 (hn (mem_range_self p.1)).1⟩
  · intro t _ x _ hx
    simp [φ, image_eq_zero_of_notMem_tsupport hx]
  rintro ⟨g, hg, hg₀, he⟩
  let r := fun t : ℝ ↦ g (0, t)
  have hr : DifferentiableAt ℝ r 0 :=
    (hg.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero _
  have hrt (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : r t = t := by
    change g (0,t) = t
    rw [he (show ((0 : E), t) ∈ univ ×ˢ Icc (0 : ℝ) 1 from ⟨mem_univ _, ht⟩)]
    simp [φ, h1]
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hmin : IsLocalMin r 0 :=
    Filter.Eventually.of_forall fun t ↦ (hrt 0 h0).trans_le (hg₀ (0,t))
  have hi : HasDerivWithinAt r 1 (Icc 0 1) 0 :=
    (hasDerivAt_id' (0 : ℝ)).hasDerivWithinAt.congr_of_mem hrt h0
  have hu := uniqueDiffOn_Icc zero_lt_one 0 h0
  have heq := (hi.derivWithin hu).symm.trans (hr.hasDerivAt.hasDerivWithinAt.derivWithin hu)
  exact one_ne_zero (heq.trans hmin.deriv_eq_zero)

#print axioms nonextendible
