module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchOrder

/-! # Tangent directions fixed by the stabilizer of a lift -/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA MulAction Set
open scoped Manifold ContDiff

section

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (n + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω X] {w : ↥(closedForms (n + 1) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (n + 1) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (n + 1) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x) (D : Submodule ℂ (Fin n → ℂ))

local notation "E" => (Fin n → ℂ)
local notation "H" => (stabilizer Circle x.val)
local notation "K" => (linearFixingSubgroup C.ρ D)
local notation "σ" => (ContRepresentation.toRepresentation ℂ H E C.ρ)

/-- The transverse stabilizer of a lift of a free orbit is trivial. -/
theorem eq_one_of_fix_of_orbitStabilizer_eq_bot {z : E} (hz : z ∈ C.U)
    (hs : orbitStabilizer (C.proj z) = ⊥) :
    ∀ g : H, C.ρ g z = z → g = 1 := by
  intro g hg
  have h : g.val ∈ orbitStabilizer (C.proj z) := by
    rw [C.orbitStabilizer_proj hz]
    exact ⟨g, hg, rfl⟩
  rw [hs, Subgroup.mem_bot] at h
  exact Subtype.ext h

/-- If the projected orbit has the pointwise stabilizer of the hyperplane,
every element fixing the lift fixes each tangent vector. -/
theorem fix_tangent_of_orbitStabilizer_eq {z : E} (hz : z ∈ C.U)
    (hs : orbitStabilizer (C.proj z) = (K).map (H).subtype) :
    ∀ v ∈ D, ∀ g : H, C.ρ g z = z → C.ρ g v = v := by
  have he : (σ).stabilizer z = K :=
    Subgroup.map_injective (H).subtype_injective ((C.orbitStabilizer_proj hz).symm.trans hs)
  intro v hv g hg
  have hm : g ∈ (σ).stabilizer z := hg
  rw [he] at hm
  exact (mem_linearFixingSubgroup C.ρ).mp hm hv

/-- At a lift on the hyperplane it suffices to know the stabilizer order. -/
theorem fix_tangent_of_card_orbitStabilizer_eq {z : E} (hz : z ∈ C.U) (hd : z ∈ D)
    (hc : Nat.card (orbitStabilizer (C.proj z)) = Nat.card K) :
    ∀ v ∈ D, ∀ g : H, C.ρ g z = z → C.ρ g v = v := by
  have hq : C.proj z ∈ C.branch D := ⟨z, ⟨hz, hd⟩, rfl⟩
  exact C.fix_tangent_of_orbitStabilizer_eq D hz
    ((C.orbitStabilizer_eq_iff_card_of_mem_branch D hq).mpr hc)

/-- The stabilizer of any lift over the source of an ordinary power chart
fixes the tangent directions of its branch, even on another sheet. -/
theorem fix_tangent_of_mem_chart_source (hD : letI := C.finite
    D ∈ (σ).reflectingHyperplanes) (P : C.BranchPowerChart D)
    {z : E} (hz : z ∈ C.U) (hp : C.proj z ∈ P.chart.source) :
    ∀ v ∈ D, ∀ g : H, C.ρ g z = z → C.ρ g v = v := by
  by_cases hb : C.proj z ∈ C.branch D
  · exact C.fix_tangent_of_orbitStabilizer_eq D hz
      ((C.mem_iUnion_chart_source_iff_orbitStabilizer_eq D hD hb).mp (mem_iUnion.mpr ⟨P, hp⟩))
  have hf := (P.orbitStabilizer_eq hD ⟨C.proj z, hp⟩).2 hb
  intro v _ g hg
  rw [C.eq_one_of_fix_of_orbitStabilizer_eq_bot hz hf g hg, map_one]
  rfl

end

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
