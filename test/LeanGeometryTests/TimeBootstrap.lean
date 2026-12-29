module

import LeanGeometry.Analysis.PDE.TimeBootstrap
import Mathlib.Util.AssertNoSorry

open LeanGeometry Set
open scoped ContDiff

section
universe v
variable {E F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Set E} {T : ℝ}
local notation "S" => Set.prod Ω (Icc (0 : ℝ) T)

example {G : Type v} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {u : E × ℝ → F} (ho : IsOpen Ω) (hT : 0 < T)
    (w : E × ℝ → G) (hw : ContDiffOn ℝ ∞ w S)
    (φ : G × F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F) → F)
    (hu : ∀ p ∈ S, ContDiffAt ℝ ∞ (fun y => u (y, p.2)) p.1)
    (hc : ∀ n, ContinuousOn (fun p : E × ℝ =>
      iteratedFDeriv ℝ n (fun y => u (y, p.2)) p.1) S)
    (hφ : ∀ p ∈ S, ContDiffAt ℝ ∞ φ
      (w p, u p, fderiv ℝ (fun y => u (y, p.2)) p.1,
        fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1))
    (ht : ∀ p ∈ S, HasDerivWithinAt (fun s => u (p.1, s))
      (φ (w p, u p, fderiv ℝ (fun y => u (y, p.2)) p.1,
        fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1)) (Icc 0 T) p.2) :
    ContDiffOn ℝ ∞ u S :=
  contDiffOn_of_spatial_jets_evolution_with_coefficients ho hT w hw φ hu hc hφ ht

example {u : E × ℝ → F} (ho : IsOpen Ω) (hT : 0 < T)
    (φ : (E × ℝ) × F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F) → F)
    (hu : ∀ p ∈ S, ContDiffAt ℝ ∞ (fun y => u (y, p.2)) p.1)
    (hc : ∀ n, ContinuousOn (fun p : E × ℝ =>
      iteratedFDeriv ℝ n (fun y => u (y, p.2)) p.1) S)
    (hφ : ∀ p ∈ S, ContDiffAt ℝ ∞ φ
      (p, u p, fderiv ℝ (fun y => u (y, p.2)) p.1,
        fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1))
    (ht : ∀ p ∈ S, HasDerivWithinAt (fun s => u (p.1, s))
      (φ (p, u p, fderiv ℝ (fun y => u (y, p.2)) p.1,
        fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1)) (Icc 0 T) p.2) :
    ContDiffOn ℝ ∞ u S :=
  contDiffOn_of_spatial_jets_evolution ho hT φ hu hc hφ ht

end

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Set E} {T : ℝ}
local notation "S" => Set.prod Ω (Icc (0 : ℝ) T)

-- A nonlinear equation with a second spatial derivative, including t = 0.
example {u : E × ℝ → ℝ} (ho : IsOpen Ω) (hT : 0 < T) (v : E)
    (hu : ∀ p ∈ S, ContDiffAt ℝ ∞ (fun y => u (y, p.2)) p.1)
    (hc : ∀ n, ContinuousOn (fun p : E × ℝ =>
      iteratedFDeriv ℝ n (fun y => u (y, p.2)) p.1) S)
    (ht : ∀ p ∈ S, HasDerivWithinAt (fun s => u (p.1, s))
      ((u p)^2 + fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 v v)
      (Icc 0 T) p.2) {x : E} (hx : x ∈ Ω) :
    ContDiffWithinAt ℝ ∞ u S (x, 0) := by
  apply contDiffOn_of_spatial_jets_evolution ho hT
    (fun z => z.2.1 ^ 2 + z.2.2.2 v v) hu hc _ ht _ ⟨hx, left_mem_Icc.mpr hT.le⟩
  intro p _
  exact ((contDiffAt_snd.fst.pow 2).add
    ((contDiffAt_snd.snd.snd.clm_apply contDiffAt_const).clm_apply contDiffAt_const))

assert_no_sorry LeanGeometry.contDiffOn_of_spatial_jets_evolution
assert_no_sorry LeanGeometry.contDiffOn_of_spatial_jets_evolution_with_coefficients
