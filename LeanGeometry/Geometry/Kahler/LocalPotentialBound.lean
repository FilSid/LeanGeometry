module

public import LeanGeometry.Geometry.Kahler.SingularBound
public import LeanGeometry.Geometry.Kahler.RicciDensity
import Mathlib.Tactic.Linarith

/-! # Comparing a global potential with bounded local potentials

If ψ is bounded near a singular point and has the same complex Hessian
as φ on the regular locus, apply the upper estimate to φ and ψ−(φ−ψ).
This supplies both signs without assuming any extension of φ.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm
open KAWA Filter Set Topology
open scoped Manifold ContDiff

variable {n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {j : X → Y}
  {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- Local boundedness at a regular or singular ambient point. The
dimension restriction on a finite projection is needed only in the
singular case. The local representative ψ is used only on j⁻¹(U). -/
theorem bounded_of_local_potential [T2Space Y] [LocallyCompactSpace Y]
    (hw : IsPositiveForm w) {φ : FunR} (hφ : ddC n X φ = w)
    (hj : IsEmbedding j) {o : Y}
    {ι : Type*} [Fintype ι] (h : Y → ι → ℂ) (hc : Continuous h)
    (hr : ∀ y, h y ≠ 0 ↔ y ∈ range j)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ 2 ((h ∘ j) ∘ e.val.symm) z)
    (hproj : o ∉ range j → ∃ (s : ℕ) (u : Y → Fin s → ℂ), Continuous u ∧ s + 1 < n ∧
      (∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ 2 ((u ∘ j) ∘ e.val.symm) z) ∧
      {y | y ∉ range j ∧ u y = u o}.Finite)
    {U : Set Y} (ho : U ∈ 𝓝 o) (ψ : X → ℝ) (hp : ContinuousOn ψ (j ⁻¹' U))
    {B : ℝ} (hb : ∀ x, j x ∈ U → |ψ x| ≤ B)
    (hd : ∀ (e : Chart n X) z, z ∈ e.val.target → j (e.val.symm z) ∈ U →
      ContDiffAt ℝ 2 (ψ ∘ e.val.symm) z ∧ localDDC (ψ ∘ e.val.symm) z = w.val e z) :
    ∃ D : ℝ, ∀ᶠ y in 𝓝 o, ∀ x, j x = y → |φ x| ≤ D := by
  by_cases hreg : o ∈ range j
  · obtain ⟨x,rfl⟩ := hreg
    have hne : ∀ᶠ z in 𝓝 x, |φ z| < |φ x| + 1 :=
      φ.contMDiff.continuous.abs.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
    rw [hj.isInducing.nhds_eq_comap] at hne
    obtain ⟨s,hs,ht⟩ := mem_comap.mp hne
    exact ⟨|φ x| + 1,Eventually.mono hs fun y hy z hz ↦
      le_of_lt (ht (show z ∈ j ⁻¹' s by rw [mem_preimage,hz]; exact hy))⟩
  obtain ⟨s,u,hu,hn,hu',hfin⟩ := hproj hreg
  have hdφ (e : Chart n X) (z : V) (hz : z ∈ e.val.target) :
      ContDiffAt ℝ 2 (φ ∘ e.val.symm) z ∧ localDDC (φ ∘ e.val.symm) z = w.val e z := by
    refine ⟨(smooth_in_chart φ e hz).of_le (by simp),?_⟩
    rw [← hφ,ddC_apply φ e hz]
  obtain ⟨C,hC⟩ := boundedAbove_of_finite_singular_fiber hj h hc hr hh hu hn hu' hfin ho
    φ φ.contMDiff.continuous.continuousOn (by
      intro e z hz _
      obtain ⟨h1,h2⟩ := hdφ e z hz
      exact ⟨h1,by rw [h2]; exact hw e z hz⟩)
  let P := ψ - ((φ : X → ℝ) - ψ)
  have hP : ContinuousOn P (j ⁻¹' U) := hp.sub (φ.contMDiff.continuous.continuousOn.sub hp)
  obtain ⟨A,hA⟩ := boundedAbove_of_finite_singular_fiber hj h hc hr hh hu hn hu' hfin ho
    P hP (by
      intro e z hz hx
      obtain ⟨h1,h2⟩ := hdφ e z hz
      obtain ⟨h3,h4⟩ := hd e z hz hx
      have heq : localDDC (P ∘ e.val.symm) z = w.val e z := by
        change localDDC ((ψ ∘ e.val.symm) - ((φ ∘ e.val.symm) - (ψ ∘ e.val.symm))) z = _
        rw [localDDC_sub (h := (φ ∘ e.val.symm) - (ψ ∘ e.val.symm)) h3 (h1.sub h3),localDDC_sub h1 h3,h2,h4,sub_self,sub_zero]
      exact ⟨h3.sub (h1.sub h3),by rw [heq]; exact hw e z hz⟩)
  refine ⟨max C (A + 2 * B),?_⟩
  filter_upwards [hC,hA,ho] with y hy hy' hyU
  rintro x rfl
  have hlow := (abs_le.mp (hb x hyU)).1
  have ht : ψ x - (φ x - ψ x) ≤ A := hy' x rfl
  exact abs_le.mpr ⟨by linarith only [hlow,ht,le_max_right C (A + 2 * B)],
    (hy x rfl).trans (le_max_left _ _)⟩

end LeanGeometry.Kahler.IsPositiveForm
