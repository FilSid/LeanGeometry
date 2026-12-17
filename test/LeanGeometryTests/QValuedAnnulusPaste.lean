module

import LeanGeometry.GMT.QValued.DLSAnnulusPaste
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedAnnulusPaste
open LeanGeometry.QValued Set Metric
open scoped NNReal
section
attribute [local instance] matchingMetric
open MeasureTheory TopologicalSpace
variable {d n Q : ℕ} [NeZero n] [NeZero Q] {a H W : ℝ}
    {f g : sphere (0:Source (d+1)) 1 → Sym (Source n) Q}
    {h w : Source (d+1) → Sym (Source n) Q}

example (hd : 3 ≤ d+1) (ha : 0 < a) (hR : a < 1)
    (hf : MemSphereSobolev 2 f) (hg : MemSphereSobolev 2 g)
    (hh : HasDirichletEnergy (ball 0 a) h H)
    (ht : HasSobolevTrace ⟨ball 0 a,isOpen_ball⟩ h (f ∘ dlsDirection 0))
    (hw : HasDirichletEnergy (dlsAnnulus (0:Source (d+1)) a 1) w W)
    (hw' : HasSobolevTrace (dlsAnnulus (0:Source (d+1)) a 1) w (dlsAnnulusData 0 a f g)) :
    ∃ u : Source (d+1) → Sym (Source n) Q, HasDirichletEnergy (ball 0 1) u (H + W) ∧
      HasSobolevTrace ⟨ball 0 1,isOpen_ball⟩ u (g ∘ dlsDirection 0) :=
  dls_annulus_paste hd ha hR hf hg hh ht hw hw'


end

assert_no_sorry LeanGeometry.QValued.dls_annulus_paste

end LeanGeometryTests.QValuedAnnulusPaste
