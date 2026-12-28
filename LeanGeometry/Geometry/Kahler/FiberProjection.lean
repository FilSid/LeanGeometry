module

public import LeanGeometry.Geometry.Kahler.PrimitiveHorizontal
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
import LeanGeometry.Geometry.Kahler.PrimitiveFrames
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # Product coordinates and sections for a holomorphic submersion

Use the linear frame adapted to the given horizontal projection. A
holomorphic correction enforces the desired horizontal coordinates
exactly without changing the derivative of the frame at the center.
-/

public section
namespace LeanGeometry.Kahler

open Function Filter Matrix Topology
open scoped ContDiff

variable {n k r : ℕ}
local notation "V(" j ")" => (Fin j → ℂ)

private theorem projection_rightInverse (σ : Fin n ≃ Fin k ⊕ Fin r) :
    ∃ i : V(k) →L[ℂ] V(n), ∀ y, horizontalProjection σ (i y) = y := by
  let i : V(k) →L[ℂ] V(n) := ContinuousLinearMap.pi fun j ↦
    Sum.elim (fun a ↦ ContinuousLinearMap.proj a) (fun _ ↦ 0) (σ j)
  refine ⟨i, fun y ↦ ?_⟩
  funext a
  simp [horizontalProjection, i]

private theorem projection_coordinates (σ : Fin n ≃ Fin k ⊕ Fin r) {F : V(n) → V(k)}
    {z : V(n)} (ha : ContDiffAt ℂ ω F z) (hs : Surjective (fderiv ℂ F z)) :
    ∃ (G : V(n) → V(n)) (L : V(n) ≃L[ℂ] V(n)),
      ContDiffAt ℂ ω G z ∧ HasFDerivAt G (L : V(n) →L[ℂ] V(n)) z ∧
      ∀ x, horizontalProjection σ (G x) = F x := by
  let D := fderiv ℂ F z
  obtain ⟨J, hJ, hD⟩ := exists_projection_frame σ D hs
  let T := (LinearEquiv.ofBijective J.mulVecLin
    ⟨hJ, LinearMap.injective_iff_surjective.mp hJ⟩).toContinuousLinearEquiv
  have hT (x : V(n)) : D (T x) = horizontalProjection σ x := by
    have h := congrArg (fun A ↦ A *ᵥ x) hD
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec] at h
    exact h
  obtain ⟨i, hi⟩ := projection_rightInverse σ
  let G := fun x ↦ T.symm x + i (F x - D x)
  refine ⟨G, T.symm, ?_, ?_, ?_⟩
  · exact T.symm.contDiff.contDiffAt.add
      (i.contDiff.contDiffAt.comp _ (ha.sub D.contDiff.contDiffAt))
  · have hd : HasFDerivAt F D z := (ha.differentiableAt (by simp)).hasFDerivAt
    have hzero : HasFDerivAt (fun x ↦ F x - D x) (0 : V(n) →L[ℂ] V(k)) z := by
      have h := hd.sub D.hasFDerivAt
      rw [sub_self] at h
      exact h
    have h := T.symm.hasFDerivAt.add (i.hasFDerivAt.comp z hzero)
    rw [ContinuousLinearMap.comp_zero, add_zero] at h
    exact h
  · intro x
    dsimp only [G]
    rw [map_add, hi, ← hT, T.apply_symm_apply, add_comm, sub_add_cancel]

/-- Product coordinates for a holomorphic submersion in any prescribed
ordering. The forward map is a parametrization of a neighborhood of z.
The section passes through z and is defined near the given base point. -/
theorem exists_projection_chart (σ : Fin n ≃ Fin k ⊕ Fin r) {F : V(n) → V(k)}
    {z : V(n)} (ha : ContDiffAt ℂ ω F z) (hs : Surjective (fderiv ℂ F z)) :
    ∃ (P : OpenPartialHomeomorph V(n) V(n)) (S : V(k) → V(n)),
      z ∈ P.target ∧ ContDiffAt ℂ ω P.symm z ∧ ContDiffAt ℂ ω P (P.symm z) ∧
      (∀ w ∈ P.source, F (P w) = horizontalProjection σ w) ∧
      S (F z) = z ∧ ContDiffAt ℂ ω S (F z) ∧
      (∀ᶠ v in 𝓝 (F z), S v ∈ P.target ∧ F (S v) = v) := by
  obtain ⟨G, L, hG, hD, he⟩ := projection_coordinates σ ha hs
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let Q := hG.toOpenPartialHomeomorph G hD hn
  have hz : z ∈ Q.source := hG.mem_toOpenPartialHomeomorph_source hD hn
  have hh : ContDiffAt ℂ ω Q.symm (Q z) := hG.to_localInverse hD hn
  obtain ⟨i, hi⟩ := projection_rightInverse σ
  let A : V(k) → V(n) := fun v ↦ Q z + i (v - F z)
  have hA : ContDiff ℂ ω A := contDiff_const.add
    (i.contDiff.comp (contDiff_id.sub contDiff_const))
  have hAz : A (F z) = Q z := by simp [A]
  have hB : ContDiffAt ℂ ω Q.symm (A (F z)) := by rwa [hAz]
  refine ⟨Q.symm, Q.symm ∘ A, hz, hG, hh, ?_, ?_, hB.comp _ hA.contDiffAt, ?_⟩
  · intro w hw
    change F (Q.symm w) = _
    rw [← he]
    exact congrArg (horizontalProjection σ) (Q.right_inv hw)
  · rw [Function.comp_apply, hAz, Q.left_inv hz]
  · have ht : A (F z) ∈ Q.target := hAz.symm ▸ Q.map_source hz
    filter_upwards [hA.continuous.continuousAt.eventually (Q.open_target.eventually_mem ht)]
      with v hv
    refine ⟨Q.map_target hv, ?_⟩
    change F (Q.symm (A v)) = v
    rw [← he]
    change horizontalProjection σ (Q (Q.symm (A v))) = v
    rw [Q.right_inv hv]
    dsimp only [A]
    rw [map_add, hi]
    change horizontalProjection σ (G z) + (v - F z) = v
    rw [he, add_comm, sub_add_cancel]

end LeanGeometry.Kahler
