module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleAnalyticTransition
import LeanGeometry.Bridges.Kahler.ShrinkerCircleOrbitAnalytic
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open Filter Set Topology KAWA MulAction
open scoped Manifold ContDiff Classical

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (n + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω X] {w : ↥(closedForms (n + 1) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (n + 1) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (n + 1) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x) (D : hw.CircleQuotientChart u hgen t x')
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) ω
      (fun y : X ↦ g • y))

local notation "E" => (Fin n → ℂ)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

include hh

local notation "H" => (stabilizer Circle x.val)
local notation "K" => (stabilizer Circle x'.val)
local notation "Y" => ((H ⊕ H → Option (Fin n)) → ℂ)
local notation "Z" => ((K ⊕ K → Option (Fin n)) → ℂ)

-- Choose the two moment embeddings before choosing the point or function.
example :
    letI := C.finite
    letI := D.finite
    letI := Fintype.ofFinite H
    letI := Fintype.ofFinite K
    ∃ (P : Q → Y) (R : Q → Z),
      IsEmbedding (fun q : C.V ↦ P q.val) ∧ IsEmbedding (fun q : D.V ↦ R q.val) ∧
      (∀ z ∈ C.U, P (C.proj z) = orbitMoments C.ρ z) ∧
      (∀ v ∈ D.U, R (D.proj v) = orbitMoments D.ρ v) ∧
      ∀ q ∈ C.V ∩ D.V, ∀ f : Q → ℂ,
        (∃ F : Y → ℂ, AnalyticAt ℂ F (P q) ∧ ∀ᶠ r in 𝓝 q, F (P r) = f r) ↔
        (∃ G : Z → ℂ, AnalyticAt ℂ G (R q) ∧ ∀ᶠ r in 𝓝 q, G (R r) = f r) := by
  let := C.finite
  let := D.finite
  let := Fintype.ofFinite H
  let := Fintype.ofFinite K
  obtain ⟨P, -, -, hi, hP, -, -, -, hC⟩ := C.exists_orbitMoments_analyticAt_iff
  obtain ⟨R, -, -, hj, hR, -, -, -, hD⟩ := D.exists_orbitMoments_analyticAt_iff
  refine ⟨P, R, hi, hj, hP, hR, fun q hq f ↦ ?_⟩
  obtain ⟨z, hz, hzq⟩ := C.image_proj.symm.subset hq.1
  obtain ⟨v, hv, hvq⟩ := D.image_proj.symm.subset hq.2
  have h := C.analyticAt_comp_proj_iff_of_proj_eq D hh f hz hv (hzq.trans hvq.symm)
  rw [hC z hz f, hD v hv f, hzq, hvq] at h
  exact h

assert_no_sorry analyticAt_comp_proj_iff_of_proj_eq

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
