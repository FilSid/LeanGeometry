module

import LeanGeometry.Geometry.Kahler.AnticanonicalImageMetric
import Mathlib.Util.AssertNoSorry

/-! # Intrinsic Hermitian norm and the tensor frame identity -/

open KAWA LeanGeometry.Kahler Complex IsManifold Module
open scoped ContDiff Manifold TensorProduct

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
variable {n r : ℕ} {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]
    [ChartedSpace V(n) X] [ChartedSpace V(r) N]
    [IsManifold I(n) ω X] [IsManifold I(r) ω N]
    (Θ : PositiveVolume n X) (Γ : PositiveVolume r N)
    {p : N} {x : X} {u : OpenPartialHomeomorph N V(r)} {a : OpenPartialHomeomorph X V(n)}

example (s : CanonicalLine r N p ⊗[ℂ] Dual ℂ (CanonicalLine n X x)) :
    anticanonicalNormSq Θ Γ p x s =
      normSq (anticanonicalCoeff (chartAt V(r) p) (chartAt V(n) x) p x s) *
        Θ.atlasDensity (chartAt V(n) x) x / Γ.atlasDensity (chartAt V(r) p) p := rfl

example (hu : u ∈ maximalAtlas I(r) ω N) (ha : a ∈ maximalAtlas I(n) ω X)
    (hp : p ∈ u.source) (hx : x ∈ a.source)
    (s : CanonicalLine r N p ⊗[ℂ] Dual ℂ (CanonicalLine n X x)) :
    anticanonicalNormSq Θ Γ p x s =
      normSq (anticanonicalCoeff u a p x s) * Θ.atlasDensity a x / Γ.atlasDensity u p :=
  anticanonicalNormSq_eq Θ Γ hu ha hp hx s

example (Ω : PositiveVolume r N) (e : Chart r N) (hp : p ∈ e.val.source)
    (ha : a ∈ maximalAtlas I(n) ω X) (hx : x ∈ a.source)
    (hΩ : Ω.density e (e.val p) = Θ.atlasDensity a x) (c : ℂ) :
    anticanonicalNormSq Θ Γ p x (c • (canonicalFrame e.val p ⊗ₜ[ℂ] anticanonicalFrame a x)) =
      normSq c * Real.exp (volumeLogRatio Ω Γ p) :=
  anticanonicalNormSq_smul_frame Θ Γ Ω e hp ha hx hΩ c

assert_no_sorry LeanGeometry.Kahler.anticanonicalNormSq
assert_no_sorry LeanGeometry.Kahler.anticanonicalNormSq_eq
assert_no_sorry LeanGeometry.Kahler.anticanonicalNormSq_smul_frame
