module

public import LeanGeometry.Bridges.Kahler.DiracLocalization
public import LeanGeometry.Geometry.Kahler.DiracFirstOrder
import LeanGeometry.Bridges.Kahler.DiracMultiplierDual
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Localized weak equation for an annihilator of the even Dirac range

The functional on odd sections and the induced functional on even sections
have L² densities supported inside one chart. A cutoff equal to one on the
support of the original multiplier allows us to localize the second functional
without changing its action on the Dirac tests.
-/

public section
namespace LeanGeometry.Kahler.PolySection

open KAWA MeasureTheory Set
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
    {w : ↥(closedForms n X)} {hw : IsPositiveForm w} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}

local notation "V" => (Fin n → ℂ)
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯

private theorem exists_cutoff (e : Chart n X) (h : FunC)
    (hs : tsupport (h : X → ℂ) ⊆ e.val.source) :
    ∃ ψ : FunC, tsupport (ψ : X → ℂ) ⊆ e.val.source ∧
      ∀ x ∈ tsupport (h : X → ℂ), ψ x = 1 := by
  let : IsManifold 𝓘(ℝ, V) ∞ X := real_smooth_manifold
  obtain ⟨K, hK, hK₁, hK₂⟩ :=
    exists_compact_between (isClosed_tsupport _).isCompact e.val.open_source hs
  obtain ⟨ρ, hzero, hone, _⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, V)
    (n := ⊤) isOpen_interior.isClosed_compl (isClosed_tsupport (h : X → ℂ))
    (show Disjoint (interior K)ᶜ (tsupport (h : X → ℂ)) from disjoint_compl_left.mono_right hK₁)
  let ψ : FunC := ⟨fun x ↦ (ρ x : ℂ), Complex.ofRealCLM.contDiff.comp_contMDiff ρ.contMDiff⟩
  refine ⟨ψ, Subset.trans (closure_minimal ?_ hK.isClosed) hK₂, fun x hx ↦ ?_⟩
  · intro x hx
    by_contra hn
    apply hx
    change (ρ x : ℂ) = 0
    rw [show ρ x = 0 from hzero (fun h' ↦ hn (interior_subset h')), Complex.ofReal_zero]
  · change (ρ x : ℂ) = 1
    rw [show ρ x = 1 from hone hx, Complex.ofReal_one]

/-- The localization of a dual annihilator and its weak transpose admit L² densities
with a common compact support in the chart, in the bilinear coordinate pairing. -/
theorem exists_dual_densities (μ : Measure V) [μ.IsAddHaarMeasure]
    (e : Chart n X) (h : FunC) (hs : tsupport (h : X → ℂ) ⊆ e.val.source)
    (ℓ : ↥(grade hw f 1) →L[ℂ] ℂ) (hℓ : ∀ t, ℓ (gradeDirac hw f 0 t) = 0) :
    ∃ (K : Set V) (u : PolyIndex n 1 → V → ℂ) (g : PolyIndex n 0 → V → ℂ),
      IsCompact K ∧ K ⊆ e.val.target ∧
      (∀ i, MemLp (u i) 2 μ) ∧ (∀ j, MemLp (g j) 2 μ) ∧
      (∀ i, Function.support (u i) ⊆ K) ∧ (∀ j, Function.support (g j) ⊆ K) ∧
      (∀ t : ↥(grade hw f 1), ℓ (gradeMultiplier hw f 1 h t) =
        ∫ z, ∑ i, u i z * t.val.coeff e z i.val ∂μ) ∧
      ∀ t : ↥(grade hw f 0),
        (∫ z, ∑ i, u i z * (gradeDirac hw f 0 t).val.coeff e z i.val ∂μ) =
          ∫ z, ∑ j, g j z * t.val.coeff e z j.val ∂μ := by
  obtain ⟨ψ, hψs, hψ⟩ := exists_cutoff e h hs
  obtain ⟨ℓ', hℓ'⟩ := exists_dual_multiplier ℓ hℓ h
  obtain ⟨K, u, hK, hKU, hu, huK, heq⟩ := exists_gradeMultiplier_density μ e h hs ℓ
  obtain ⟨L, g, hL, hLU, hg, hgL, heq'⟩ := exists_gradeMultiplier_density μ e ψ hψs ℓ'
  refine ⟨K ∪ L, u, g, hK.union hL, union_subset hKU hLU, hu, hg,
    fun i ↦ (huK i).trans subset_union_left, fun j ↦ (hgL j).trans subset_union_right,
    heq, fun t ↦ ?_⟩
  exact (heq (gradeDirac hw f 0 t)).symm.trans ((hℓ' ψ hψ t).trans (heq' t))

end LeanGeometry.Kahler.PolySection
