module

public import LeanGeometry.Bridges.Kahler.ShrinkerCirclePowerTransition

/-! # Tangential parameters on the branch of an ordinary power chart -/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart

open KAWA Set MulAction
open scoped Manifold ContDiff

variable {n m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (n + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω X] {w : ↥(closedForms (n + 1) X)}
    [MulAction Circle X] [ContinuousSMul Circle X] {hw : IsPositiveForm w}
    {u : C^∞⟮𝓘(ℝ, Fin (n + 1) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (n + 1) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t}
    {C : hw.CircleQuotientChart u hgen t x} {D : Submodule ℂ (Fin n → ℂ)}
    (P : C.BranchPowerChart D)

local notation "E" => (Fin n → ℂ)
local notation "H" => (stabilizer Circle x.val)
local notation "σ" => (ContRepresentation.toRepresentation ℂ H E C.ρ)

private theorem normalPower_subtype (z : D) : P.B.normalPower z.val = z.val := by
  let := C.finite
  rw [ReflectionCoordinates.normalPower, P.B.powerMap_subtype, ← P.B.map_subtype,
    P.B.e.symm_apply_apply]

/-- On the hyperplane, the inverse power chart is the original orbit projection. -/
theorem chart_symm_apply_of_mem (z : D) (hz : (z : E) ∈ P.U) :
    P.chart.symm (z : E) = C.proj z.val := by
  simpa only [P.normalPower_subtype z] using P.chart_symm_normalPower hz

/-- The inverse chart in tangential coordinates parametrizes precisely the
part of the branch in the chart source. -/
theorem bijOn_chart_symm_branch (B : D ≃L[ℂ] (Fin m → ℂ))
    (hD : letI := C.finite
      D ∈ (σ).reflectingHyperplanes) :
    BijOn (fun p ↦ P.chart.symm (B.symm p : E)) ((fun p ↦ (B.symm p : E)) ⁻¹' P.U)
      (C.branch D ∩ P.chart.source) := by
  let := C.finite
  refine ⟨fun p hp ↦ ?_, ?_, ?_⟩
  · dsimp only
    rw [P.chart_symm_apply_of_mem (B.symm p) hp]
    exact ⟨⟨_, ⟨P.subset hp, (B.symm p).property⟩, rfl⟩, mem_image_of_mem _ hp⟩
  · have ht (p : Fin m → ℂ) (hp : (B.symm p : E) ∈ P.U) :
        (B.symm p : E) ∈ P.chart.target :=
      ⟨_, hp, P.normalPower_subtype (B.symm p)⟩
    intro p hp q hq he
    exact B.symm.injective (Subtype.ext (P.chart.symm.injOn (ht p hp) (ht q hq) he))
  · rintro q ⟨hq, z, hz, rfl⟩
    have he := (P.mem_branch_iff hD ⟨_, mem_image_of_mem _ hz⟩).mp hq
    rw [P.e_proj ⟨z, hz⟩] at he
    have hn : (P.B.e z).1 = 0 := (pow_eq_zero_iff Nat.card_pos.ne').mp he
    let y : D := (P.B.e z).2
    have hy : y.val = z := by
      apply P.B.e.injective
      rw [P.B.map_subtype]
      exact Prod.ext hn.symm rfl
    refine ⟨B y, ?_, ?_⟩
    · simpa only [mem_preimage, B.symm_apply_apply, hy] using hz
    · dsimp only
      rw [B.symm_apply_apply, P.chart_symm_apply_of_mem y (hy.symm ▸ hz), hy]

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart
