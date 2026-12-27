module

public import LeanGeometry.KahlerRicciFlow.Noncollapse
public import LeanGeometry.Geometry.Kahler.NefAndBig
public import LeanGeometry.KahlerRicciFlow.EndpointApprox

/-! # The terminal nef and big criterion for noncollapse -/

public section
namespace KAWA
open Set
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w₀ b a : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T : ℝ}

theorem IsKahlerRicciFlow.noncollapsed_iff_nefAndBig
    (hw : IsKahlerRicciFlow w₀ w T) (hT : 0 < T) (h₀ : IsKahler w₀) :
    (∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (ht : t ∈ Ico 0 T),
      C⁻¹ ≤ kahlerMetricVolume (hw.2.2.choose t ht)) ↔
      IsNefAndBig h₀ (classOf n X w₀ - (2 * Real.pi * T) • firstChernClass w₀ h₀) := by
  let Ω := kahlerVolume w₀ h₀
  obtain ⟨hn, he⟩ := flow_endpoint_nef h₀ hT hw Ω (neg_neg (ricciVolume Ω)).symm
  have hb := eq_sub_iff_add_eq.mpr he
  exact (hw.noncollapsed_iff_topPower_pos hT h₀ hb).trans
    ((isNefAndBig_iff h₀ hn).symm.trans (iff_of_eq (congrArg (IsNefAndBig h₀) hb)))

end KAWA
