module

import LeanGeometry.Geometry.Complex.HolomorphicRetractionChart
import Mathlib.Util.AssertNoSorry

open KAWA Function Filter Set
open scoped ContDiff Manifold Topology

section Model

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

example {r : WithTop ℕ∞} (hr : r ≠ 0) {Z : E → F} {R : E → E} {x : E}
    (hZ : ContDiffAt 𝕜 r Z x) (hR : ContDiffAt 𝕜 r R x) (hs : Surjective (fderiv 𝕜 Z x))
    (hc : (fderiv 𝕜 Z x).ker.ClosedComplemented) (hx : Z x = 0)
    (hzero : ∀ᶠ y in 𝓝 x, Z (R y) = 0) (hfix : ∀ᶠ y in 𝓝 x, Z y = 0 → R y = y) :
    ∃ e : OpenPartialHomeomorph E (F × (fderiv 𝕜 Z x).ker),
      x ∈ e.source ∧ e x = (0, 0) ∧ ContDiffAt 𝕜 r e x ∧
        ContDiffAt 𝕜 r e.symm (0, 0) ∧ (∀ y, (e y).1 = Z y) ∧
        ∀ᶠ y in 𝓝 x, R y ∈ e.source ∧ e (R y) = (0, (e y).2) :=
  exists_local_retraction_coordinates hr hZ hR hs hc hx hzero hfix

end Model

section Manifold

local notation "V(" m ")" => (Fin m → ℂ)
variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold 𝓘(ℂ, V(n)) ω X] {Z : X → V(d)} {R : X → X} {x : X}

example (a : Chart n X) (ha : x ∈ a.val.source) (hRc : ContinuousAt R x)
    (hZ : ContDiffAt ℂ ω (Z ∘ a.val.symm) (a.val x))
    (hR : ContDiffAt ℂ ω (a.val ∘ R ∘ a.val.symm) (a.val x))
    (hs : Surjective (fderiv ℂ (Z ∘ a.val.symm) (a.val x)))
    (hzero : ∀ᶠ y in 𝓝 x, Z (R y) = 0)
    (hfix : ∀ᶠ y in 𝓝 x, Z y = 0 → R y = y) (hx : Z x = 0) :
    ∃ (U : Set X) (L : V(d) → X), IsOpen U ∧ x ∈ U ∧ L 0 = x ∧ ContinuousAt L 0 ∧
      (∀ e : Chart n X, x ∈ e.val.source → ContDiffAt ℂ ω (e.val ∘ L) 0) ∧
      (∀ᶠ t in 𝓝 0, Z (L t) = t ∧ R (L t) = x) ∧
      ∀ y ∈ U, R y = x → L (Z y) = y :=
  exists_holomorphic_local_section_of_retraction_at a ha hRc hZ hR hs hzero hfix hx

example (hRc : Continuous R)
    (hZ : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (hR : ∀ (e q : Chart n X) z, z ∈ e.val.target → R (e.val.symm z) ∈ q.val.source →
      ContDiffAt ℂ ω (q.val ∘ R ∘ e.val.symm) z)
    (hs : ∀ (e : Chart n X) z, z ∈ e.val.target →
      Surjective (fderiv ℂ (Z ∘ e.val.symm) z))
    (hzero : ∀ y, Z (R y) = 0) (hfix : ∀ y, Z y = 0 → R y = y) (hx : Z x = 0) :
    ∃ (U : Set X) (L : V(d) → X), IsOpen U ∧ x ∈ U ∧ L 0 = x ∧ ContinuousAt L 0 ∧
      (∀ e : Chart n X, x ∈ e.val.source → ContDiffAt ℂ ω (e.val ∘ L) 0) ∧
      (∀ᶠ t in 𝓝 0, Z (L t) = t ∧ R (L t) = x) ∧
      ∀ y ∈ U, R y = x → L (Z y) = y :=
  exists_holomorphic_local_section_of_retraction hRc hZ hR hs hzero hfix hx

end Manifold

assert_no_sorry KAWA.exists_local_retraction_coordinates
assert_no_sorry KAWA.exists_holomorphic_local_section_of_retraction_at
assert_no_sorry KAWA.exists_holomorphic_local_section_of_retraction
