module

public import LeanGeometry.Bridges.Kahler.DiracMultiplierNorm

/-!
# Localizing an annihilator of the Dirac range

The commutator with a multiplier vanishes away from its topological support.
A cutoff equal to one on this support can therefore be inserted before
applying the commutator. This localizes the induced continuous functional
on the source parity.
-/

public section
noncomputable section
namespace LeanGeometry.Kahler.PolySection

open KAWA Matrix Filter
open scoped ContDiff Manifold Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
    {w : ↥(closedForms n X)} {hw : IsPositiveForm w} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}
local notation "V" => (Fin n → ℂ)
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯

/-- The bounded commutator of Dirac with multiplication between opposite parities. -/
@[expose] def gradeCommutator (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, V), X; ℝ⟯)
    (b : ℕ) (h : FunC) : ↥(grade hw f b) →L[ℂ] ↥(grade hw f ((b + 1) % 2)) :=
  ((gradeDirac hw f b).comp (gradeMultiplier hw f b h).toLinearMap -
    (gradeMultiplier hw f ((b + 1) % 2) h).toLinearMap.comp
      (gradeDirac hw f b)).mkContinuousOfExistsBound
    (exists_bound_gradeDirac_multiplier_sub hw f b h)

theorem gradeCommutator_apply (b : ℕ) (h : FunC) (u : ↥(grade hw f b)) :
    gradeCommutator hw f b h u = gradeDirac hw f b (gradeMultiplier hw f b h u) -
      gradeMultiplier hw f ((b + 1) % 2) h (gradeDirac hw f b u) := rfl

theorem gradeCommutator_coeff (b : ℕ) (h : FunC) (u : ↥(grade hw f b))
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    (gradeCommutator hw f b h u).val.coeff e z =
      diracSymbol (metricMatrix w e) (h ∘ e.val.symm) z *ᵥ u.val.coeff e z :=
  dirac_multiplier_sub_coeff h u.val e hz

/-- The commutator vanishes where the multiplier vanishes on a neighborhood. -/
theorem gradeCommutator_coeff_eq_zero (b : ℕ) (h : FunC) (u : ↥(grade hw f b))
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hx : e.val.symm z ∉ tsupport (h : X → ℂ)) :
    (gradeCommutator hw f b h u).val.coeff e z = 0 := by
  have he : (h ∘ e.val.symm) =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) :=
    (e.val.continuousAt_symm hz).eventually (notMem_tsupport_iff_eventuallyEq.mp hx)
  rw [gradeCommutator_coeff b h u e hz]
  simp only [diracSymbol, raisedBar, wirtingerBar, wirtinger, he.fderiv_eq,
    fderiv_const_apply, _root_.zero_apply, smul_zero, add_zero, sub_zero,
    Finset.sum_const_zero, zero_smul, zero_mulVec]

theorem gradeCommutator_cutoff (b : ℕ) (h ψ : FunC)
    (hψ : ∀ x ∈ tsupport (h : X → ℂ), ψ x = 1) (u : ↥(grade hw f b)) :
    gradeCommutator hw f b h (gradeMultiplier hw f b ψ u) = gradeCommutator hw f b h u := by
  refine Subtype.ext (ext fun e z hz ↦ ?_)
  by_cases hx : e.val.symm z ∈ tsupport (h : X → ℂ)
  · rw [gradeCommutator_coeff b h _ e hz, gradeCommutator_coeff b h _ e hz,
      gradeMultiplier_apply, multiplier_coeff, hψ _ hx, one_smul]
  · rw [gradeCommutator_coeff_eq_zero b h _ e hz hx,
      gradeCommutator_coeff_eq_zero b h _ e hz hx]

/-- A continuous functional annihilating the range of Dirac gives a continuous
functional on sections of the source parity after localization. The functional
is independent of the choice of cutoff. -/
theorem exists_dual_multiplier (ℓ : ↥(grade hw f 1) →L[ℂ] ℂ)
    (hℓ : ∀ t, ℓ (gradeDirac hw f 0 t) = 0) (h : FunC) :
    ∃ ℓ' : ↥(grade hw f 0) →L[ℂ] ℂ, ∀ ψ : FunC,
      (∀ x ∈ tsupport (h : X → ℂ), ψ x = 1) → ∀ t,
        ℓ (gradeMultiplier hw f 1 h (gradeDirac hw f 0 t)) = ℓ' (gradeMultiplier hw f 0 ψ t) := by
  refine ⟨-(ℓ.comp (gradeCommutator hw f 0 h)), fun ψ hψ t ↦ ?_⟩
  rw [_root_.neg_apply, ContinuousLinearMap.comp_apply, gradeCommutator_cutoff _ _ _ hψ,
    gradeCommutator_apply, map_sub, hℓ, zero_sub, neg_neg]

end LeanGeometry.Kahler.PolySection
end
end
