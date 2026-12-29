module

import LeanGeometry.Geometry.Kahler.AnticanonicalImageFiber
import Mathlib.Util.AssertNoSorry

/-! # Change of base, compact fibers and the actual submersion -/

open KAWA LeanGeometry.Kahler Function Filter IsManifold Module
open scoped ContDiff Manifold TensorProduct Topology

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "Fib(" f "," y ")" => {p // f p = y}
variable {n r d : ℕ}

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace V(n) X] [ChartedSpace V(d) Y] {f : X → Y} {y : Y}
    {P : V(n) ≃L[ℂ] (V(d) × V(r))}
    {a b : OpenPartialHomeomorph X V(n)} {u v : OpenPartialHomeomorph Fib(f,y) V(r)}
    {c : OpenPartialHomeomorph Y V(d)} {p : Fib(f,y)}

example (h : IsFiberSlice f y P a u)
    (hb : b ∈ maximalAtlas I(n) ω X) (hc : c ∈ maximalAtlas I(d) ω Y)
    (hc₀ : y ∈ c.source) (hp : p ∈ u.source) (hb₀ : p.val ∈ b.source)
    (hbase : ∀ᶠ x in 𝓝 p.val, (P (b x)).1 = c (f x))
    (hvert : ∀ᶠ q in 𝓝 p, (P (b q.val)).2 = v q)
    [IsManifold I(d) ω Y] :
    canonicalTransition a b p.val =
      canonicalTransition (chartAt V(d) y) c y * canonicalTransition u v p :=
  canonicalTransition_fiber_base h hb hc hc₀ hp hb₀ hbase hvert

section Adapted
variable [IsManifold I(n) ω X] [ChartedSpace V(r) Fib(f,y)] [IsManifold I(r) ω Fib(f,y)]
    (A : Chart r Fib(f,y) → OpenPartialHomeomorph X V(n))
    (hA : ∀ e, IsFiberSlice f y P (A e) e.val)

include hA in
example [CompactSpace Fib(f,y)] [ConnectedSpace Fib(f,y)] :
    ∃ E : ℂ ≃ₗ[ℂ] ↥(anticanonicalImage (Subtype.val : Fib(f,y) → X)),
      ∀ c (e : Chart r Fib(f,y)) q, q ∈ e.val.source →
        (E c).val q = c • (canonicalFrame e.val q ⊗ₜ[ℂ] anticanonicalFrame (A e) q.val) :=
  exists_anticanonicalImage_of_fiber A hA

variable [IsManifold I(d) ω Y]

include hA in
example [CompactSpace Fib(f,y)] [ConnectedSpace Fib(f,y)] :
    ∃ E : Dual ℂ (CanonicalLine d Y y) ≃ₗ[ℂ]
        ↥(anticanonicalImage (Subtype.val : Fib(f,y) → X)),
      ∀ (β : Dual ℂ (CanonicalLine d Y y)) (p : Fib(f,y)),
      ∀ c ∈ maximalAtlas I(d) ω Y, y ∈ c.source →
      ∀ b ∈ maximalAtlas I(n) ω X, p.val ∈ b.source →
      ∀ v ∈ maximalAtlas I(r) ω Fib(f,y), p ∈ v.source →
        (∀ᶠ x in 𝓝 p.val, (P (b x)).1 = c (f x)) →
        (∀ᶠ q in 𝓝 p, (P (b q.val)).2 = v q) →
        (E β).val p = β (canonicalFrame c y) •
          (canonicalFrame v p ⊗ₜ[ℂ] anticanonicalFrame b p.val) :=
  exists_anticanonicalImage_baseEquiv A hA

end Adapted

example [IsManifold I(n) ω X] [IsManifold I(d) ω Y]
    (hf : ContMDiff I(n) I(d) ω f) (hs : ∀ x, Surjective (mfderiv I(n) I(d) f x))
    (hk : IsCompact (f ⁻¹' {y})) (hc : IsConnected (f ⁻¹' {y})) :
    ∃ (P : V(n) ≃L[ℂ] (V(d) × V(n - d))) (M : ChartedSpace V(n - d) Fib(f,y)),
      letI := M
      IsManifold I(n - d) ω Fib(f,y) ∧
      (∃ A : Chart (n - d) Fib(f,y) → OpenPartialHomeomorph X V(n),
        ∀ e, IsFiberSlice f y P (A e) e.val) ∧
      ∃ E : Dual ℂ (CanonicalLine d Y y) ≃ₗ[ℂ]
          ↥(anticanonicalImage (Subtype.val : Fib(f,y) → X)),
        ∀ (β : Dual ℂ (CanonicalLine d Y y)) (p : Fib(f,y)),
        ∀ c ∈ maximalAtlas I(d) ω Y, y ∈ c.source →
        ∀ b ∈ maximalAtlas I(n) ω X, p.val ∈ b.source →
        ∀ v ∈ maximalAtlas I(n - d) ω Fib(f,y), p ∈ v.source →
          (∀ᶠ x in 𝓝 p.val, (P (b x)).1 = c (f x)) →
          (∀ᶠ q in 𝓝 p, (P (b q.val)).2 = v q) →
          (E β).val p = β (canonicalFrame c y) •
            (canonicalFrame v p ⊗ₜ[ℂ] anticanonicalFrame b p.val) :=
  exists_anticanonicalImage_of_submersion hf hs hk hc

assert_no_sorry LeanGeometry.Kahler.canonicalTransition_fiber_base
assert_no_sorry LeanGeometry.Kahler.exists_anticanonicalImage_of_fiber
assert_no_sorry LeanGeometry.Kahler.exists_anticanonicalImage_baseEquiv
assert_no_sorry LeanGeometry.Kahler.exists_anticanonicalImage_of_submersion
