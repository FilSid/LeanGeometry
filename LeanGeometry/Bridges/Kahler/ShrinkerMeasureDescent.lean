module

public import LeanGeometry.Geometry.Kahler.SubmersionRegular
public import LeanGeometry.Geometry.Kahler.FiberRegular

/-! # Regular values under equivariant flows in homogeneous coordinates -/

public section
namespace LeanGeometry.Kahler

open KAWA Function Filter Set
open scoped Manifold ContDiff
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
variable {n m : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace V(n) X] [IsManifold I(n) ω X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯}
    {π : X → Y} {i : Y → V(m)}

/-- Equivariance and infinitesimal homogeneity yield the coordinate action,
ambient holomorphic germs and invariance of regular values. Coordinates on
the base need not separate all points. -/
theorem IsPositiveForm.homogeneous_base_flow_of_equivariant (hw : IsPositiveForm w)
    (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hΦ : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source → DifferentiableAt ℂ (q.val ∘ Φ t ∘ e.val.symm) z)
    (hπ : Continuous π) (honto : Surjective π)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((i ∘ π) ∘ e.val.symm) z)
    (c : Fin m → ℂ)
    (hRate : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ j,
      fderiv ℂ ((i ∘ π) ∘ e.val.symm) z (hw.chartGradient f e z) j =
        c j * i (π (e.val.symm z)) j)
    (Ψ : Flow ℝ Y) (heq : ∀ t x, π (Φ t x) = Ψ t (π x)) :
    (∀ t y, i (Ψ t y) = diagonalFlow c t (i y)) ∧
      (∀ t y, HasHolomorphicGerm i (Ψ t) y) ∧ ∀ k, IsInvariant Ψ (regularValues n k π i) := by
  have hi : ContMDiff I(n) I(m) ω (i ∘ π) := by
    intro x
    rw [contMDiffAt_iff_source, ModelWithCorners.range_eq_univ,
      contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt]
    exact hh (achart V(n) x) _ ((chartAt V(n) x).map_source (mem_chart_source _ _))
  have hdiag (t : ℝ) (y : Y) : i (Ψ t y) = diagonalFlow c t (i y) := by
    obtain ⟨x,rfl⟩ := honto y
    rw [← heq]
    exact hw.diagonalFlow_equivariant_of_gradient Φ hγ hi c hRate t x
  have hhol (t : ℝ) (y : Y) : HasHolomorphicGerm i (Ψ t) y := by
    refine ⟨diagonalFlow c t, contDiffAt_pi.mpr ?_, Eventually.of_forall fun z ↦ (hdiag t z).symm⟩
    exact fun j ↦ contDiffAt_const.mul (contDiffAt_apply ℂ (fun _ : Fin m ↦ ℂ) j (i y))
  exact ⟨hdiag, hhol, regularValues_invariant hπ
    (fun e z hz ↦ (hh e z hz).differentiableAt (by simp)) hΦ heq hhol⟩

end LeanGeometry.Kahler
