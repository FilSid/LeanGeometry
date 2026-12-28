module

public import LeanGeometry.Geometry.Kahler.ReebFlow
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.Group.ContinuousDiv
import Mathlib.Topology.DenseEmbedding

/-! # Extension and complex homogeneity of the normalized potential

Subtracting the value at the vertex gives a canonical continuous
extension from a dense regular locus. Its values are the upper limits
from that locus. Imaginary-time invariance turns real homogeneity into
a transformation formula on the entire complex action.
-/

public section
namespace LeanGeometry.Kahler

open Set Filter Topology

variable {X Y : Type*} [TopologicalSpace Y] {F : Y → ℝ} {j : X → Y} {o : Y}

/-- The normalized potential is proper and locally bounded, recovers
its values from regular points by upper limits, and is unique among
continuous extensions of its regular restriction. -/
theorem normalized_potential_extension (hF : IsProperMap F) (hd : DenseRange j) (o : Y) :
    let G := fun y ↦ F y - F o
    Continuous G ∧ IsProperMap G ∧
      (∀ y, ∃ B : ℝ, ∀ᶠ z in 𝓝 y, |G z| ≤ B) ∧
      (∀ y, G y = limsup G (𝓝[range j] y)) ∧
      ∀ H : Y → ℝ, Continuous H → (∀ x, H (j x) = G (j x)) → H = G := by
  intro G
  have hp : IsProperMap G := (Homeomorph.subRight (F o)).isProperMap.comp hF
  have hc := hp.continuous
  refine ⟨hc, hp, fun y ↦ ?_, fun y ↦ ?_, fun H hH he ↦ hd.equalizer hH hc (funext he)⟩
  · refine ⟨|G y| + 1, ?_⟩
    have hlt : |G y| < |G y| + 1 := lt_add_one _
    exact (hc.abs.continuousAt.eventually (gt_mem_nhds hlt)).mono fun _ h ↦ h.le
  · have := mem_closure_iff_nhdsWithin_neBot.mp (hd y)
    exact (hc.continuousAt.continuousWithinAt.tendsto.limsup_eq).symm

/-- The real scaling law for a shift vanishing at the vertex and
invariance under the Reeb rotations determine the normalized potential
at all complex times. -/
theorem normalized_potential_complex_time (P : Flow ℂ Y) {c : ℝ}
    (ho : c + F o = 0)
    (hreal : ∀ y t, c + F (realTime P t y) = Real.exp (2 * t) * (c + F y))
    (hrot : ∀ y (s : ℝ), F (P (s * Complex.I) y) = F y) :
    ∀ y z, F (P z y) - F o = Real.exp (2 * z.re) * (F y - F o) := by
  intro y z
  have he : P z y = P (z.re : ℂ) (P (z.im * Complex.I) y) := by
    rw [← P.map_add, Complex.re_add_im]
  have hc (a) : F a - F o = c + F a := by
    rw [eq_neg_of_add_eq_zero_left ho, sub_eq_add_neg, add_comm]
  rw [hc, hc, he]
  change c + F (realTime P z.re (P (z.im * Complex.I) y)) = _
  rw [hreal, hrot]

end LeanGeometry.Kahler
