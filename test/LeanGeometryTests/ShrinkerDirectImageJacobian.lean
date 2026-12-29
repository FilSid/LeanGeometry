module

import LeanGeometry.Geometry.Kahler.DirectImageJacobian
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler Complex Filter Set
open scoped Manifold ContDiff Topology

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))

variable {n m d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X]

example (Θ : PositiveVolume n X) (q : Chart n X)
    {z : V(m)} {H : V(m) → V(n)} {j : V(m) → ℂ} {ρ : V(m) → ℝ}
    (hH : ContDiffAt ℂ ω H z) (hq : H z ∈ q.val.target)
    (hj : ContDiffAt ℂ ω j z) (hp : 0 < ρ z)
    (he : ρ =ᶠ[𝓝 z] fun u ↦ normSq (j u) * Θ.density q (H u)) :
    ContDiffAt ℝ ∞ (Real.log ∘ ρ) z ∧ ∀ a b,
      -(localDDC (Real.log ∘ ρ) z ![a,b]) =
        (ricciVolume Θ).val q (H z) ![fderiv ℂ H z a,fderiv ℂ H z b] :=
  curvature_of_log_density_germ Θ q hH hq hj hp he

variable {N : Type*} [TopologicalSpace N] [ChartedSpace V(r) N]

example (P : V(n) ≃L[ℂ] (V(d) × V(r)))
    (Θ : PositiveVolume n X) (T : V(d) × N → X) (Ω : V(d) → PositiveVolume r N)
    {s : Set V(d)} (hs : IsOpen s) (hc : ∀ y ∈ s, ∀ x, ContinuousAt T (y,x))
    (hΩ : ∀ y ∈ s, ∀ (e : Chart r N) (v : V(r)), v ∈ e.val.target →
      ∀ q : Chart n X, T (y,e.val.symm v) ∈ q.val.source →
        let F := fun p : V(d) × V(r) ↦ q.val (T (p.1,e.val.symm p.2))
        ContDiffAt ℂ ω F (y,v) ∧
          (Ω y).density e v =
            normSq (fderiv ℂ (F ∘ P) (P.symm (y,v))).toLinearMap.det *
              Θ.density q (F (y,v)))
    (e : Chart r N) {p : V(n)} (hy : (P p).1 ∈ s) (hz : (P p).2 ∈ e.val.target)
    (q : Chart n X) (hq : T ((P p).1,e.val.symm (P p).2) ∈ q.val.source) :
    let g := fun b : V(n) ↦ Real.log ((Ω (P b).1).density e (P b).2)
    let H := fun b : V(n) ↦ q.val (T ((P b).1,e.val.symm (P b).2))
    ContDiffAt ℝ ∞ g p ∧ ∀ a b,
      -(localDDC g p ![a,b]) =
        (ricciVolume Θ).val q (H p) ![fderiv ℂ H p a,fderiv ℂ H p b] :=
  directFamily_log_density_curvature P Θ T Ω hs hc hΩ e hy hz q hq

assert_no_sorry LeanGeometry.Kahler.curvature_of_log_density_germ
assert_no_sorry LeanGeometry.Kahler.directFamily_log_density_curvature
