module

import LeanGeometry.Ilmanen1995.SheetOffsetDisk
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenSheetOffsetDisk

open LeanGeometry.Ilmanen1995
open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Z : Set E} {p q : E} {L : Submodule ℝ E} {H : L → E} {r s δ : ℝ}

theorem offset_disk_client
    (h : HasGraphEstimateOnBall Z p L H r (s/102400) δ) (hδ : δ ≤ 1 / 2)
    (hr : 0 < r) (hp : p ∈ ball q (s/409600)) (hs : s ≤ r) :
    Nonempty (↥(Z ∩ ball q (s/409600)) ≃ₜ ↥(ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hd⟩ :=
    h.offset_disk hδ hr hp (by linarith) (by linarith)
  exact hd

assert_no_sorry HasGraphEstimateOnBall.restrict_open
assert_no_sorry HasGraphEstimateOnBall.offset_disk
assert_no_sorry offset_disk_client

end LeanGeometryTests.IlmanenSheetOffsetDisk
