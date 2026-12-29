module

import LeanGeometry.Geometry.Complex.HolomorphicLimit
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler Filter
open scoped ContDiff Topology

variable {ι E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    {l : Filter ι} [l.NeBot] {F : ι → E → G} {f : E → G} {U : Set E}

example (hU : IsOpen U) (hlim : TendstoLocallyUniformlyOn F f l U)
    (hd : ∀ᶠ i in l, DifferentiableOn ℂ (F i) U) :
    AnalyticOnNhd ℂ f U ∧ TendstoLocallyUniformlyOn (fun i ↦ fderiv ℂ (F i)) (fderiv ℂ f) l U :=
  analyticOnNhd_and_tendstoLocallyUniformlyOn_fderiv hU hlim hd

example (hU : IsOpen U)
    (hlim : ∀ y ∈ U, Tendsto (fun p : ι × E ↦ F p.1 p.2) (l ×ˢ 𝓝 y) (𝓝 (f y)))
    (hd : ∀ᶠ i in l, ∀ y ∈ U, DifferentiableAt ℂ (F i) y) {y : E} (hy : y ∈ U) :
    ContDiffAt ℂ ω f y ∧ ∀ v, Tendsto (fun i ↦ fderiv ℂ (F i) y v) l (𝓝 (fderiv ℂ f y v)) :=
  contDiffAt_and_tendsto_fderiv_apply_of_tendsto_prod hU hlim hd hy

-- Backward time in complex charts, allowing distinct source and target dimensions.
example {n m : ℕ} {P : ℝ → (Fin n → ℂ) → Fin m → ℂ} {p : (Fin n → ℂ) → Fin m → ℂ}
    {V : Set (Fin n → ℂ)} (hV : IsOpen V)
    (hlim : ∀ y ∈ V, Tendsto (fun q : ℝ × (Fin n → ℂ) ↦ P q.1 q.2) (atBot ×ˢ 𝓝 y) (𝓝 (p y)))
    (hd : ∀ᶠ t in atBot, ∀ y ∈ V, DifferentiableAt ℂ (P t) y) {y : Fin n → ℂ} (hy : y ∈ V) :
    ContDiffAt ℂ ω p y ∧ ∀ v, Tendsto (fun t ↦ fderiv ℂ (P t) y v) atBot (𝓝 (fderiv ℂ p y v)) :=
  contDiffAt_and_tendsto_fderiv_apply_of_tendsto_prod hV hlim hd hy

assert_no_sorry LeanGeometry.Kahler.analyticOnNhd_and_tendstoLocallyUniformlyOn_fderiv
assert_no_sorry LeanGeometry.Kahler.contDiffAt_and_tendsto_fderiv_apply_of_tendsto_prod
