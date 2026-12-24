module

import LeanGeometry.GMT.QValued.DLSCubeLineCounterexample
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedCubeLine
open LeanGeometry.QValued Metric
attribute [local instance] matchingMetric

assert_no_sorry LeanGeometry.QValued.dls_lemma_E_2_counterexample

example (C : ℝ) :
    ∃ (x : Source 1) (R : ℝ) (φ : Source 1 → Sym (Source 1) 1),
      0 < R ∧ 2 * R = 1 ∧ HasCubeBoundaryEnergy x R φ 0 ∧
      ¬ ∃ (g : Source 1 → Sym (Source 1) 1) (D : ℝ),
        HasDirichletEnergy (dlsOpenCube x R) g D ∧ HasSobolevTrace (dlsOpenCube x R) g φ ∧
        D ≤ C * (2*R) * 0 := by
  obtain ⟨x,R,φ,hR,hR',hφ,hpos⟩ := dls_lemma_E_2_counterexample
  refine ⟨x,R,φ,hR,hR',hφ,?_⟩
  rintro ⟨g,D,hg,ht,hd⟩
  rw [mul_zero] at hd
  exact (hpos g D hg ht).not_ge hd

assert_no_sorry LeanGeometry.QValued.dls_proposition_3_10_line_counterexample

example (C : ℝ) :
    ∃ (f a : Source 1 → Sym (Source 1) 1) (D : ℝ),
      IsDirMinimizing ⟨ball (0 : Source 1) (1/2),isOpen_ball⟩ f ∧
      HasDirichletEnergy (ball 0 (1/2)) f D ∧
      HasSobolevTrace ⟨ball 0 (1/2),isOpen_ball⟩ f a ∧
      HasSphereDirichletEnergy (1/2) (dlsSphereSlice 0 (1/2) a) 0 ∧
      C * (1/2) * 0 < D := by
  obtain ⟨f,a,D,hm,he,ht,hg,h⟩ := dls_proposition_3_10_line_counterexample
  exact ⟨f,a,D,hm,he,ht,hg,h C⟩

end LeanGeometryTests.QValuedCubeLine
