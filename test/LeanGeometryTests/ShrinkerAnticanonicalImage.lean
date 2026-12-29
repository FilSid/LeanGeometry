module

import LeanGeometry.Geometry.Kahler.AnticanonicalImage
import Mathlib.Util.AssertNoSorry

/-! # Anticanonical tensor coefficients and the holomorphic section space -/

open KAWA LeanGeometry.Kahler Function IsManifold Module
open scoped ContDiff Manifold TensorProduct

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
variable {n r : ℕ} {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]
    [ChartedSpace V(n) X] [ChartedSpace V(r) N]
    {u v : OpenPartialHomeomorph N V(r)} {a b : OpenPartialHomeomorph X V(n)}
    {p : N} {x : X} {ι : N → X}

example (α : CanonicalLine n X x) : anticanonicalFrame a x α = canonicalCoeff a x α := rfl

noncomputable example : (CanonicalLine r N p ⊗[ℂ] Dual ℂ (CanonicalLine n X x)) →ₗ[ℂ] ℂ :=
  anticanonicalCoeff u a p x

example (α : CanonicalLine r N p) (β : Dual ℂ (CanonicalLine n X x)) :
    anticanonicalCoeff u a p x (α ⊗ₜ[ℂ] β) = canonicalCoeff u p α * β (canonicalFrame a x) :=
  anticanonicalCoeff_tmul u a p x α β

example (s : ∀ p : N, CanonicalLine r N p ⊗[ℂ] Dual ℂ (CanonicalLine n X (ι p))) :
    s ∈ anticanonicalImage ι ↔ ∀ u ∈ maximalAtlas I(r) ω N, ∀ a ∈ maximalAtlas I(n) ω X,
      ∀ p ∈ u.source, ι p ∈ a.source →
        MDifferentiableAt I(r) 𝓘(ℂ, ℂ) (fun q ↦ anticanonicalCoeff u a q (ι q) (s q)) p :=
  Iff.rfl

variable [IsManifold I(n) ω X] [IsManifold I(r) ω N]
    (hu : u ∈ maximalAtlas I(r) ω N) (hv : v ∈ maximalAtlas I(r) ω N)
    (ha : a ∈ maximalAtlas I(n) ω X) (hb : b ∈ maximalAtlas I(n) ω X)
    (hp : p ∈ u.source) (hp' : p ∈ v.source) (hx : x ∈ a.source) (hx' : x ∈ b.source)

include ha hx in
noncomputable example : Dual ℂ (CanonicalLine n X x) ≃ₗ[ℂ] ℂ := anticanonicalCoordinates ha hx

example (β : Dual ℂ (CanonicalLine n X x)) :
    anticanonicalCoordinates ha hx β = β (canonicalFrame a x) :=
  anticanonicalCoordinates_apply ha hx β

include hu ha hp hx in
example : Bijective (anticanonicalCoeff u a p x) := anticanonicalCoeff_bijective hu ha hp hx

include hu hv ha hb hp hp' hx hx' in
example (s : CanonicalLine r N p ⊗[ℂ] Dual ℂ (CanonicalLine n X x)) :
    anticanonicalCoeff u a p x s =
      canonicalTransition u v p * canonicalTransition b a x * anticanonicalCoeff v b p x s :=
  anticanonicalCoeff_change hu hv ha hb hp hp' hx hx' s

include hu ha hp hx in
example :
    anticanonicalCoeff u a p x (canonicalFrame u p ⊗ₜ[ℂ] anticanonicalFrame a x) = 1 :=
  anticanonicalCoeff_frame hu ha hp hx

variable (A : Chart r N → OpenPartialHomeomorph X V(n))
    (hA : ∀ e, A e ∈ maximalAtlas I(n) ω X)
    (hmem : ∀ (e : Chart r N) q, q ∈ e.val.source → ι q ∈ (A e).source)
    (hdet : ∀ (e g : Chart r N) q, q ∈ e.val.source → q ∈ g.val.source →
      canonicalTransition (A e) (A g) (ι q) = canonicalTransition e.val g.val q)

include hA hmem hdet

example [CompactSpace N] [PreconnectedSpace N] (s : ↥(anticanonicalImage ι)) :
    ∃ c : ℂ, ∀ (e : Chart r N) q, q ∈ e.val.source →
      anticanonicalCoeff e.val (A e) q (ι q) (s.val q) = c :=
  anticanonicalImage_exists_eq_const A hA hmem hdet s

example (hι : MDifferentiable I(r) I(n) ι) :
    ∃ s : ↥(anticanonicalImage ι), ∀ (e : Chart r N) q, q ∈ e.val.source →
      s.val q = canonicalFrame e.val q ⊗ₜ[ℂ] anticanonicalFrame (A e) (ι q) :=
  exists_anticanonicalImage_frame A hA hmem hdet hι

example [CompactSpace N] [PreconnectedSpace N] [Nonempty N]
    (hι : MDifferentiable I(r) I(n) ι) :
    ∃ E : ℂ ≃ₗ[ℂ] ↥(anticanonicalImage ι), ∀ c (e : Chart r N) q, q ∈ e.val.source →
      (E c).val q = c • (canonicalFrame e.val q ⊗ₜ[ℂ] anticanonicalFrame (A e) (ι q)) :=
  exists_anticanonicalImage_equiv A hA hmem hdet hι

assert_no_sorry LeanGeometry.Kahler.anticanonicalFrame
assert_no_sorry LeanGeometry.Kahler.anticanonicalCoeff
assert_no_sorry LeanGeometry.Kahler.anticanonicalCoeff_tmul
assert_no_sorry LeanGeometry.Kahler.anticanonicalImage
assert_no_sorry LeanGeometry.Kahler.anticanonicalCoordinates
assert_no_sorry LeanGeometry.Kahler.anticanonicalCoordinates_apply
assert_no_sorry LeanGeometry.Kahler.anticanonicalCoeff_bijective
assert_no_sorry LeanGeometry.Kahler.anticanonicalCoeff_change
assert_no_sorry LeanGeometry.Kahler.anticanonicalCoeff_frame
assert_no_sorry LeanGeometry.Kahler.anticanonicalImage_exists_eq_const
assert_no_sorry LeanGeometry.Kahler.exists_anticanonicalImage_frame
assert_no_sorry LeanGeometry.Kahler.exists_anticanonicalImage_equiv
