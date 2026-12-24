module

import LeanGeometry.GMT.QValued.DLSCylindricalTangent
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedCylindrical
open LeanGeometry.QValued TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped Topology
attribute [local instance] matchingMetric
variable {m n Q : ℕ} {f g : Source m → Sym (Source n) Q}
  {x z : Source m} {ρ : ℕ → ℝ} {R α β : ℝ}
local notation "X" => Source m
local notation "Z" => Sym (Source n) Q
local notation "𝓝₊" => 𝓝[>] (0:ℝ)
variable {Ω : Opens (Source m)}
example (h : IsDLSHomogeneous f 0 R α) (hz : z ∈ ball (0:X) R)
    (hρ : Tendsto ρ atTop 𝓝₊) (hg : Continuous g)
    (ht : TendstoLocallyUniformly (fun j => dlsBlowup f z (ρ j)) g atTop)
    (x : X) (s : ℝ) : g (x + s • z) = g x := dls_blowup_invariant h hz hρ hg ht x s
example [NeZero m] (hb : IsBounded (Ω : Set X)) (hmin : IsDirMinimizing Ω f)
    (hc : ContinuousOn f Ω) (hx : ball x R ⊆ (Ω : Set X)) (hz : f x = Sym.replicate Q 0)
    (hy : ∃ y ∈ ball x R, f y ≠ Sym.replicate Q 0) {r : ℝ} (hr : r ∈ Ioo 0 R) :
    0 < dlsBallEnergy f x r := dls_ball_energy_pos hb hmin hc hx hz hy hr
example [NeZero m] [NeZero n] [NeZero Q]
    (hmin : IsDirMinimizing ⟨ball (0:X) R,isOpen_ball⟩ f) (hc : ContinuousOn f (ball (0:X) R))
    (hh : IsDLSHomogeneous f 0 R α) (hD : 0 < dlsBallEnergy f 0 R)
    (hz : z ∈ ball (0:X) R) (hf : f z = Sym.replicate Q 0) :
    ∃ β : ℝ, 0 < β ∧ HasDLSBlowupLimit f z β ∧
      ∀ (ρ : ℕ → ℝ) (g : X → Z), Tendsto ρ atTop 𝓝₊ →
        TendstoLocallyUniformly (fun j => dlsBlowup f z (ρ j)) g atTop →
        IsDLSTangent g β ∧ (∀ s : ℝ, g (s • z) = Sym.replicate Q 0) ∧
          ∀ (y : X) (s : ℝ), g (y + s • z) = g y :=
  dls_cylindrical_blowup hmin hc hh hD hz hf

assert_no_sorry LeanGeometry.QValued.dls_tendsto_dilate
assert_no_sorry LeanGeometry.QValued.dls_blowup_invariant
assert_no_sorry LeanGeometry.QValued.dls_blowup_preserves_invariance
assert_no_sorry LeanGeometry.QValued.dls_ball_height_pos
assert_no_sorry LeanGeometry.QValued.dls_ball_energy_pos
assert_no_sorry LeanGeometry.QValued.dls_no_open_zero
assert_no_sorry LeanGeometry.QValued.dls_ball_energy_pos_connected
assert_no_sorry LeanGeometry.QValued.HasDLSBlowupLimit.tangent
assert_no_sorry LeanGeometry.QValued.HasDirichletEnergy.exists_nonzero
assert_no_sorry LeanGeometry.QValued.dls_blowup_at_zero
assert_no_sorry LeanGeometry.QValued.dls_cylindrical_blowup

end LeanGeometryTests.QValuedCylindrical
