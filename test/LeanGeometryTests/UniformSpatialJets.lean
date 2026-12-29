module

import LeanGeometry.Analysis.PDE.UniformSpatialJets
import Mathlib.Util.AssertNoSorry

open LeanGeometry Filter Set
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s : Set E} {f : ℕ → E → F} {g : E → F}
  {D : ℕ → E → E →L[ℝ] F} {D₂ : ℕ → E → E →L[ℝ] E →L[ℝ] F}
  {L : E → E →L[ℝ] F} {H : E → E →L[ℝ] E →L[ℝ] F}
  (hs : IsOpen s)
  (hf : ∀ n, ∀ x ∈ s, HasFDerivAt (f n) (D n x) x)
  (hd : ∀ n, ∀ x ∈ s, HasFDerivAt (D n) (D₂ n x) x)
  (hc : ∀ n, ContinuousOn (D₂ n) s)
  (hg : ∀ x ∈ s, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)))
  (hL : TendstoUniformlyOn D L atTop s)
  (hH : TendstoUniformlyOn D₂ H atTop s)

include hs hf hd hc hg hL hH

example : ∀ x ∈ s, ContDiffAt ℝ 2 g x ∧ HasFDerivAt g (L x) x ∧ HasFDerivAt L (H x) x :=
  spatialJets_of_tendstoUniformlyOn hs hf hd hc hg hL hH

-- Recover the second jet used in the chart formula without extending the limit off s.
example {x : E} (hx : x ∈ s) : fderiv ℝ (fderiv ℝ g) x = H x := by
  have h := spatialJets_of_tendstoUniformlyOn hs hf hd hc hg hL hH
  have he : fderiv ℝ g =ᶠ[𝓝 x] L :=
    (hs.eventually_mem hx).mono (fun y hy ↦ (h y hy).2.1.fderiv)
  exact he.fderiv_eq.trans (h x hx).2.2.fderiv

assert_no_sorry LeanGeometry.spatialJets_of_tendstoUniformlyOn
