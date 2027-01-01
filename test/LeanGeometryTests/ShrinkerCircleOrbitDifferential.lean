module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleOrbitDifferential
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open Filter Set Topology
open KAWA MulAction
open scoped Manifold ContDiff Classical

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (n + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω X] {w : ↥(closedForms (n + 1) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (n + 1) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (n + 1) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)

local notation "E" => (Fin n → ℂ)
local notation "H" => (stabilizer Circle x.val)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

local notation "Y" => ((H ⊕ H → Option (Fin n)) → ℂ)

example (D : Submodule ℂ E) (z : D) (hz : (z : E) ∈ C.U)
    (hd : letI := C.finite
      D ∈ (ContRepresentation.toRepresentation ℂ H E C.ρ).reflectingHyperplanes)
    (B : C.BranchPowerChart D) (hB : C.proj z.val ∈ B.chart.source) :
    letI := C.finite
    letI := Fintype.ofFinite H
    ∃ P : Q → Y, IsEmbedding (fun q : C.V ↦ P q.val) ∧
      ∃ G : Y → D, ContDiffAt ℂ ω G (P (C.proj z.val)) ∧
        ∀ᶠ y : D in 𝓝 z, G (P (C.proj y.val)) = y := by
  let := C.finite
  let := Fintype.ofFinite H
  obtain ⟨P, he, hP, -⟩ := C.exists_orbitMoments_extend_of_free
  have hb : C.proj z.val ∈ C.branch D := ⟨z.val, ⟨hz, z.property⟩, rfl⟩
  have hc := (C.orbitStabilizer_eq_iff_card_of_mem_branch D hb).mp
    ((B.orbitStabilizer_eq hd ⟨C.proj z.val, hB⟩).1 hb)
  obtain ⟨-, G, hG, h⟩ := C.exists_leftInverse_orbitMoments_of_card_eq D (z := z) hz hc
  refine ⟨P, he, G, by rwa [hP z.val hz], ?_⟩
  filter_upwards [(D.subtypeL.continuous.continuousAt (x := z)).eventually (C.isOpen_U.mem_nhds hz), h]
    with y hy hy'
  rw [hP y.val hy, hy']

assert_no_sorry exists_leftInverse_orbitMoments_of_free
assert_no_sorry exists_leftInverse_orbitMoments_of_card_eq
assert_no_sorry exists_orbitMoments_extend_of_free

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
