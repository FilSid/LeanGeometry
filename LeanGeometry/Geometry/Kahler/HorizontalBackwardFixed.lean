module

public import LeanGeometry.Geometry.Kahler.HorizontalBackwardVertical
public import LeanGeometry.Geometry.Kahler.HorizontalBackwardTransport
import LeanGeometry.Geometry.Kahler.FiberVarianceDerivative

/-! # Vanishing of the antiholomorphic derivative at a fixed point

A holomorphic symmetry of a projection acts by a nonreal dilation on
its image and fixes its kernel. The two input slots of the derivative
transform by conjugate and ordinary scalars, respectively. This rules
out each component by comparing the factors on the two sides.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Filter
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

private theorem bar_smul_matrix {P : V → M} {z : V}
    (hd : DifferentiableAt ℝ P z) (c : ℂ) (v : V) :
    wirtingerBar P z (c • v) = star c • wirtingerBar P z v := by
  apply Matrix.ext
  intro i j
  rw [Matrix.smul_apply, ← wirtingerBar_apply hd, ← wirtingerBar_apply hd,
    ← barCoeffs_dotProduct, ← barCoeffs_dotProduct, star_smul, smul_dotProduct]

/-- A single holomorphic germ preserving the raised closed form suffices
when its differential dilates and rotates the image at a fixed point. -/
theorem IsPositiveForm.wirtingerBar_projection_eq_zero_of_fixed (hw : IsPositiveForm w)
    (b : ↥(closedForms n X)) (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hp : ∀ y ∈ e.val.target, let P := (metricMatrix w e y)⁻¹ * metricMatrix b e y
      P ^ 2 = P)
    {F : V → V} (hF : ContDiffAt ℂ 2 F z) (hfix : F z = z)
    (he : ∀ᶠ x in 𝓝 z, let J := LinearMap.toMatrix' (fderiv ℂ F x).toLinearMap
      let P := fun y ↦ (metricMatrix w e y)⁻¹ * metricMatrix b e y
      J * P x = P (F x) * J)
    {c : ℂ} (hc : c ≠ star c) (hn : c * star c ≠ 1)
    (hD : ∀ v : V, let P := (metricMatrix w e z)⁻¹ * metricMatrix b e z
      fderiv ℂ F z v = c • (P *ᵥ v) + (v - P *ᵥ v)) :
    ∀ v, wirtingerBar (fun y ↦ (metricMatrix w e y)⁻¹ * metricMatrix b e y) z v = 0 := by
  let P := fun y ↦ (metricMatrix w e y)⁻¹ * metricMatrix b e y
  let A := wirtingerBar P z
  let D := fderiv ℂ F z
  obtain ⟨hd, ha⟩ := hw.wirtingerBar_projection b e hz hp
  have h (v u : V) : D (A v *ᵥ u) = A (D v) *ᵥ D u := by
    have ht := wirtingerBar_intertwine (P := P) (Q := P) hd (by rwa [hfix]) hF he v u
    rwa [hfix] at ht
  have hH {v : V} (hv : P z *ᵥ v = v) : D v = c • v := by
    have ht : D v = c • (P z *ᵥ v) + (v - P z *ᵥ v) := hD v
    rwa [hv, sub_self, add_zero] at ht
  have hV {v : V} (hv : P z *ᵥ v = 0) : D v = v := by
    have ht : D v = c • (P z *ᵥ v) + (v - P z *ᵥ v) := hD v
    rwa [hv, smul_zero, zero_add, sub_zero] at ht
  have hA (v : V) : A (c • v) = star c • A v := bar_smul_matrix hd c v
  have h₁ : c ≠ 1 := fun h ↦ hc (by rw [h, star_one])
  have hh (v u : V) (hu : P z *ᵥ u = u) : P z *ᵥ (A v *ᵥ u) = 0 := by
    have ht : A v *ᵥ (P z *ᵥ u) + P z *ᵥ (A v *ᵥ u) = A v *ᵥ u := (ha v u).1
    rwa [hu, add_eq_left] at ht
  have hv (v u : V) (hu : P z *ᵥ u = 0) : P z *ᵥ (A v *ᵥ u) = A v *ᵥ u := by
    have ht : A v *ᵥ (P z *ᵥ u) + P z *ᵥ (A v *ᵥ u) = A v *ᵥ u := (ha v u).1
    rwa [hu, mulVec_zero, zero_add] at ht
  have hHH (v u : V) (hv' : P z *ᵥ v = v) (hu : P z *ᵥ u = u) : A v *ᵥ u = 0 := by
    have ht := h v u
    rw [hV (hh v u hu), hH hv', hH hu, hA, mulVec_smul, smul_mulVec, smul_smul] at ht
    by_contra hne
    exact hn (smul_left_injective ℂ hne (ht.symm.trans (one_smul ℂ _).symm))
  have hHV (v u : V) (hv' : P z *ᵥ v = v) (hu : P z *ᵥ u = 0) : A v *ᵥ u = 0 := by
    have ht := h v u
    rw [hH (hv v u hu), hH hv', hV hu, hA, smul_mulVec] at ht
    by_contra hne
    exact hc (smul_left_injective ℂ hne ht)
  have hVH (v u : V) (hv' : P z *ᵥ v = 0) (hu : P z *ᵥ u = u) : A v *ᵥ u = 0 := by
    have ht := h v u
    rw [hV (hh v u hu), hV hv', hH hu, mulVec_smul] at ht
    by_contra hne
    exact h₁ (smul_left_injective ℂ hne (ht.symm.trans (one_smul ℂ _).symm))
  have him (v : V) : P z *ᵥ (P z *ᵥ v) = P z *ᵥ v := by
    rw [mulVec_mulVec, ← sq, show P z ^ 2 = P z from hp z hz]
  have hker (v : V) : P z *ᵥ (v - P z *ᵥ v) = 0 := by rw [mulVec_sub, him, sub_self]
  intro v
  refine Matrix.ext_iff_mulVec.mpr fun u ↦ ?_
  have hadd : A v = A (P z *ᵥ v) + A (v - P z *ᵥ v) := by
    have hs (s t : V) : A (s + t) = A s + A t := by
      simp only [A, wirtingerBar, smul_add, map_add]
      exact add_add_add_comm _ _ _ _
    rw [← hs, add_sub_cancel]
  have hsum : u = P z *ᵥ u + (u - P z *ᵥ u) := (add_sub_cancel _ _).symm
  change A v *ᵥ u = _
  rw [zero_mulVec, hadd, hsum, add_mulVec, mulVec_add, mulVec_add, hHH _ _ (him _) (him _),
    hHV _ _ (him _) (hker _), hVH _ _ (hker _) (him _), (ha _ _).2 (hker v) (hker u),
    add_zero, add_zero]

end LeanGeometry.Kahler
