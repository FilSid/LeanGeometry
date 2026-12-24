module

import LeanGeometry.GMT.QValued.Dirichlet
import Mathlib.Util.AssertNoSorry

/-! Use Theorem 0.8 with a finite-dimensional normed target through the Dirichlet entry alone. -/

open LeanGeometry.QValued MeasureTheory TopologicalSpace Bornology

example {m Q : ℕ} {Ω : Opens (Source (m + 1))}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g : Source (m + 1) → Sym E Q} (h : IsDLSLipschitzDomain Ω)
    (hb : IsBounded (Ω : Set (Source (m + 1)))) (hg : MemMetricSobolev Ω 2 g) :
    ∃ (f a : Source (m + 1) → Sym E Q) (D : ℝ), MemMetricSobolev Ω 2 f ∧
      HasSobolevTrace Ω g a ∧ HasSobolevTrace Ω f a ∧ IsDirMinimizing Ω f ∧
      HasDirichletEnergy Ω f D ∧ ∀ (v b : Source (m + 1) → Sym E Q) (e : ℝ),
        HasDirichletEnergy Ω v e → HasSobolevTrace Ω v b → b =ᵐ[dlsBoundaryMeasure Ω] a → D ≤ e :=
  dls_theorem_0_8 h hb hg

assert_no_sorry LeanGeometry.QValued.dls_theorem_0_8
