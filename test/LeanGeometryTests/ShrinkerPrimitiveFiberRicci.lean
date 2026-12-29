module

import LeanGeometry.Geometry.Kahler.PrimitiveFiberRicci
import Mathlib.Util.AssertNoSorry

/-! # Ricci form of the induced fiber volume -/

open KAWA Set IsManifold
open scoped ContDiff Manifold Topology
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
variable {n m d : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace V(n) X] [ChartedSpace V(m) Y] [IsManifold I(n) ω X]
  {f : X → Y} {y : Y} {P : V(n) ≃L[ℂ] (V(m) × V(d))}
  [ChartedSpace V(d) {p // f p = y}] [IsManifold I(d) ω {p // f p = y}]

example (Ω : PositiveVolume n X)
    (A : Chart d {p // f p = y} → OpenPartialHomeomorph X V(n))
    (hA : ∀ e, IsFiberSlice f y P (A e) e.val)
    (e : Chart d {p // f p = y}) (g : Chart n X) {v : V(d)}
    (hv : v ∈ e.val.target) (hg : (e.val.symm v).val ∈ g.val.source)
    (a b : V(d)) :
    (ricciVolume (inducedFiberVolume Ω A hA)).val e v ![a, b] =
      (ricciVolume Ω).val g (g.val (e.val.symm v).val)
        ![fderiv ℂ (fun t ↦ g.val (e.val.symm t).val) v a,
          fderiv ℂ (fun t ↦ g.val (e.val.symm t).val) v b] :=
  ricciVolume_inducedFiber_apply Ω A hA e g hv hg a b
assert_no_sorry KAWA.ricciVolume_inducedFiber_apply
