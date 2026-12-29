module

public import LeanGeometry.Geometry.Kahler.DiracMultiplier
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Finite localization of smooth sections on a compact manifold -/

public section
namespace LeanGeometry.Kahler.PolySection

open KAWA Set Filter
open scoped ContDiff Manifold Topology

noncomputable section

local notation "V(" n ")" => (Fin n → ℂ)

/-- A finite resolution of the identity by smooth functions supported in single charts. -/
theorem exists_multiplier_partition (n : ℕ) (X : Type*) [TopologicalSpace X]
    [ChartedSpace V(n) X] [IsManifold 𝓘(ℂ, V(n)) ω X] [T2Space X] [CompactSpace X] :
    ∃ k : ℕ, ∃ (e : Fin k → Chart n X) (h : Fin k → C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℂ), ℂ⟯),
      (∀ i, tsupport (h i : X → ℂ) ⊆ (e i).val.source) ∧ ∀ x, ∑ i, h i x = 1 := by
  let : IsManifold 𝓘(ℝ, V(n)) ∞ X := real_smooth_manifold
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X ↦ (chartAt V(n) x).source) (fun _ ↦ (chartAt _ _).open_source)
    (fun x _ ↦ mem_iUnion.mpr ⟨x, mem_chart_source _ _⟩)
  let e := fun i : Fin s.card ↦ achart V(n) (s.equivFin.symm i).val
  have hcov : univ ⊆ ⋃ i, (e i).val.source := by
    intro x hx
    obtain ⟨y, hy, h⟩ := mem_iUnion₂.mp (hs hx)
    refine mem_iUnion.mpr ⟨s.equivFin ⟨y, hy⟩, ?_⟩
    simp only [e, Equiv.symm_apply_apply]
    exact h
  obtain ⟨p, hp⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, V(n)) isClosed_univ
    (fun i ↦ (e i).val.source) (fun _ ↦ (e _).val.open_source) hcov
  let h := fun i ↦ (⟨fun x ↦ (p i x : ℂ),
    Complex.ofRealCLM.contDiff.comp_contMDiff (p i).contMDiff⟩ :
      C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℂ), ℂ⟯)
  refine ⟨s.card, e, h, fun i ↦ ?_, fun x ↦ ?_⟩
  · refine Subset.trans (closure_mono ?_) (hp i)
    intro x hx
    exact fun hp' ↦ hx (show (p i x : ℂ) = 0 by rw [show p i x = 0 from hp', Complex.ofReal_zero])
  · have he := p.sum_eq_one (mem_univ x)
    rw [finsum_eq_sum_of_fintype] at he
    change ∑ i, (p i x : ℂ) = 1
    rw [← Complex.ofReal_sum, he, Complex.ofReal_one]

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "FunC" => C^∞⟮𝓘(ℝ, V(n)), X; 𝓘(ℝ, ℂ), ℂ⟯
variable (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯)

/-- Sum of the pieces of a section for any scalar resolution of one. -/
theorem sum_multiplier {ι : Type*} [Fintype ι] (h : ι → FunC) (hsum : ∀ x, ∑ i, h i x = 1)
    (u : PolySection hw f) : ∑ i, multiplier hw f (h i) u = u := by
  refine ext fun e z _ ↦ ?_
  let ev : PolySection hw f →ₗ[ℂ] (Finset (Fin n) → ℂ) :=
    { toFun := fun v ↦ v.coeff e z
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  change ev (∑ i, multiplier hw f (h i) u) = ev u
  rw [map_sum]
  have he (v : PolySection hw f) : ev v = v.coeff e z := rfl
  simp only [he, multiplier_coeff, ← Finset.sum_smul, hsum, one_smul]

variable {hw f}

/-- The coefficients of a localized section are supported in the compact
image of the cutoff support in the chosen chart. -/
theorem multiplier_chart_support [CompactSpace X] (h : FunC) (u : PolySection hw f)
    (e : Chart n X) (hh : tsupport (h : X → ℂ) ⊆ e.val.source) :
    HasCompactSupport ((multiplier hw f h u).coeff e) ∧
      tsupport ((multiplier hw f h u).coeff e) ⊆ e.val.target := by
  have hc := (isClosed_tsupport (h : X → ℂ)).isCompact.image_of_continuousOn
    (e.val.continuousOn.mono hh)
  have hs : tsupport ((multiplier hw f h u).coeff e) ⊆ e.val '' tsupport (h : X → ℂ) := by
    apply closure_minimal _ hc.isClosed
    intro z hz
    have hn := Function.mem_support.mp hz
    rw [multiplier_coeff] at hn
    by_cases ht : z ∈ e.val.target
    · refine ⟨e.val.symm z, subset_tsupport _ (Function.mem_support.mpr ?_), e.val.right_inv ht⟩
      intro hh'
      exact hn (by rw [hh', zero_smul])
    · exact (hn (by rw [u.coeff_mem.1 e z ht, smul_zero])).elim
  refine ⟨hc.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact e.val.map_source (hh hx)

end
end LeanGeometry.Kahler.PolySection
