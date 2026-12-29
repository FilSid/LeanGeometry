module

import LeanGeometry.Geometry.Kahler.PrimitiveFiberDensity
import Mathlib.Util.AssertNoSorry

/-! # Volume induced in adapted fiber charts -/

open KAWA Set Function IsManifold
open scoped ContDiff Manifold Topology
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
variable {n m d : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace V(n) X] [ChartedSpace V(m) Y] [IsManifold I(n) ω X]
  {f : X → Y} {y : Y} {P : V(n) ≃L[ℂ] (V(m) × V(d))}
  {z : OpenPartialHomeomorph X V(n)}
  {u : OpenPartialHomeomorph {p // f p = y} V(d)}
  (Ω : PositiveVolume n X)

example (h : IsFiberSlice f y P z u) {v : V(d)} (hv : v ∈ u.target) :
    ContDiffAt ℝ ∞ (fun t ↦ Ω.atlasDensity z (u.symm t).val) v :=
  atlasDensity_fiber_smooth Ω h hv
assert_no_sorry KAWA.atlasDensity_fiber_smooth

variable [ChartedSpace V(d) {p // f p = y}]
  (A B : Chart d {p // f p = y} → OpenPartialHomeomorph X V(n))
  (hA : ∀ e, IsFiberSlice f y P (A e) e.val)
  (hB : ∀ e, IsFiberSlice f y P (B e) e.val)

example : ∃ V : PositiveVolume d {p // f p = y}, V = inducedFiberVolume Ω A hA :=
  ⟨inducedFiberVolume Ω A hA, rfl⟩

example (e : Chart d {p // f p = y}) {v : V(d)} (hv : v ∈ e.val.target) :
    (inducedFiberVolume Ω A hA).density e v = Ω.atlasDensity (A e) (e.val.symm v).val :=
  inducedFiberVolume_density Ω A hA e hv
assert_no_sorry KAWA.inducedFiberVolume
assert_no_sorry KAWA.inducedFiberVolume_density

example (e : Chart d {p // f p = y}) {v : V(d)} (hv : v ∈ e.val.target)
    {a : OpenPartialHomeomorph X V(n)} (ha : IsFiberSlice f y P a e.val) :
    (inducedFiberVolume Ω A hA).density e v = Ω.atlasDensity a (e.val.symm v).val :=
  inducedFiberVolume_density_eq Ω A hA e hv ha
assert_no_sorry KAWA.inducedFiberVolume_density_eq

example : inducedFiberVolume Ω A hA = inducedFiberVolume Ω B hB :=
  inducedFiberVolume_eq Ω A B hA hB
assert_no_sorry KAWA.inducedFiberVolume_eq
