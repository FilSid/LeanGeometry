import LeanGeometry.Bridges.Kahler.ShrinkerZeroProduct
import LeanGeometry.Bridges.Kahler.DiracDenseRange
import LeanGeometry.Bridges.Kahler.DiracRellichCompact
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler LeanGeometry.Kahler.PolySection
open scoped Manifold ContDiff
namespace TopologyPointReviewer

local notation "P" => (Fin 0 → ℂ)
private noncomputable abbrev w₀ : ↥(closedForms 0 P) := 0
local notation "f₀" => (0 : C^∞⟮𝓘(ℝ, P), P; ℝ⟯)

theorem zero_dimensional_case (a : ℝ) (ha : 0 < a) :
    ∃ hs : IsKahlerRicciShrinker w₀ f₀ a,
      DenseRange (gradeDirac hs.positive f₀ 0) ∧
      TotallyBounded {u : ↥(grade hs.positive f₀ 0) | ‖u‖ ≤ 1 ∧
        ‖gradeDirac hs.positive f₀ 0 u‖ ≤ 1} ∧
      ∃ d ≤ 0, ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T3Space Y)
        (_ : CompactSpace Y) (_ : ConnectedSpace Y) (_ : ChartedSpace P Y)
        (_ : IsManifold 𝓘(ℂ, P) ω Y) (b : ↥(closedForms 0 Y))
        (F : C^∞⟮𝓘(ℝ, P), Y; ℝ⟯) (σ : Fin 0 ≃ Fin d ⊕ Fin 0)
        (φ : P ≃ₜ (Fin d → ℂ) × Y) (hb : IsKahlerRicciShrinker b F a),
        IsHolomorphicProduct w₀ b σ φ ∧
        ∀ (e : Chart 0 Y) z, z ∈ e.val.target → ∀ v,
          0 ≤ hb.positive.ricci.val e z ![v, Complex.I • v] := by
  have hw : IsPositiveForm w₀ := fun _ _ _ v h ↦ (h (Subsingleton.elim v 0)).elim
  have hr : hw.ricci = w₀ := by
    apply closedForm_ext
    intro e z _
    apply ContinuousAlternatingMap.ext
    intro t
    exact (hw.ricci.val e z).map_coord_zero (0 : Fin 2) (Subsingleton.elim _ _)
  have hs : IsKahlerRicciShrinker w₀ f₀ a := by
    refine (isKahlerRicciShrinker_zero_iff hw ha).2 ⟨isCompleteMetric_of_compact hw, ?_⟩
    rw [hr, smul_zero]
  have hn : ∀ (e : Chart 0 P) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v] := by
    intro e z _ v
    change 0 ≤ hw.ricci.val e z ![v, Complex.I • v]
    rw [hr]
    exact le_rfl
  refine ⟨hs, denseRange_gradeDirac hs, totallyBounded_gradeDirac_unit_graph_ball hs 0, ?_⟩
  obtain ⟨d, hd, hprod⟩ := hs.exists_product_of_simplyConnected hn
  have he : d = 0 := Nat.eq_zero_of_le_zero hd
  subst d
  exact ⟨0, le_rfl, hprod⟩

assert_no_sorry zero_dimensional_case
#print axioms zero_dimensional_case
end TopologyPointReviewer
