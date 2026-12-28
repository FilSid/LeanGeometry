module

import LeanGeometry.Geometry.Kahler.EmbeddedRegular
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler Filter Set Topology
open scoped ContDiff

variable {d k m : ℕ} {Y : Type*} [TopologicalSpace Y]
local notation "V(" n ")" => (Fin n → ℂ)
variable {p : Y → V(d)} {e : OpenPartialHomeomorph Y V(k)} {y : Y}

example : IsEmbeddedChartAt p e y ↔
    y ∈ e.source ∧ ContDiffAt ℂ ω (p ∘ e.symm) (e y) ∧
      ∃ l : V(d) → V(k), ContDiffAt ℂ ω l (p y) ∧ (l ∘ p) =ᶠ[𝓝 y] e :=
  Iff.rfl

example : y ∈ regularBase p k ↔ ∃ e : OpenPartialHomeomorph Y V(k), IsEmbeddedChartAt p e y :=
  Iff.rfl

example (he : IsEmbeddedChartAt p e y) (hp : Continuous p) :
    ∀ᶠ x in 𝓝 y, IsEmbeddedChartAt p e x :=
  he.eventually hp

example (hp : Continuous p) (k : ℕ) : IsOpen (regularBase p k) :=
  isOpen_regularBase hp k

variable {Ψ : Flow ℝ Y}

example (hΨ : ∀ t y, HasHolomorphicGerm p (Ψ t) y) (t : ℝ) (he : IsEmbeddedChartAt p e y)
    {g : OpenPartialHomeomorph Y V(m)} (hg : IsEmbeddedChartAt p g (Ψ t y)) :
    ContDiffAt ℂ ω (g ∘ Ψ t ∘ e.symm) (e y) :=
  (hΨ t y).contDiffAt_chart (Ψ.continuous_toFun t).continuousAt he hg

example (he : IsEmbeddedChartAt p e y) (hΨ : ∀ t y, HasHolomorphicGerm p (Ψ t) y) (t : ℝ) :
    IsEmbeddedChartAt p ((Ψ.toHomeomorph t).symm.toOpenPartialHomeomorph.trans e) (Ψ t y) :=
  he.transport hΨ t

example (hΨ : ∀ t y, HasHolomorphicGerm p (Ψ t) y) (t : ℝ) :
    Ψ t y ∈ regularBase p k ↔ y ∈ regularBase p k :=
  mem_regularBase_flow_iff hΨ t

assert_no_sorry LeanGeometry.Kahler.IsEmbeddedChartAt
assert_no_sorry LeanGeometry.Kahler.regularBase
assert_no_sorry LeanGeometry.Kahler.IsEmbeddedChartAt.eventually
assert_no_sorry LeanGeometry.Kahler.isOpen_regularBase
assert_no_sorry LeanGeometry.Kahler.HasHolomorphicGerm.contDiffAt_chart
assert_no_sorry LeanGeometry.Kahler.IsEmbeddedChartAt.transport
assert_no_sorry LeanGeometry.Kahler.mem_regularBase_flow_iff
