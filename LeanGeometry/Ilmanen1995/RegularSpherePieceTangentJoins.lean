module

public import LeanGeometry.Ilmanen1995.RegularSphereTangentJoins
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Matched unit tangents of the closed material sphere pieces -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Function Set

local notation "Plane" => ℝ × ℝ
local notation "J" => Icc (0 : ℝ) 1

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : ProperImmersedSurfaceSlice M E) {y : E} {r : ℝ}

set_option maxHeartbeats 500000 in
/-- The two actual closed phase readouts next to a join of the material
sphere have the same normalized immersed endpoint derivative. Each jet
uses the ambient immersion in one true chart containing the join. The
second readout may be the first piece reached by wrapping the period. -/
public theorem unitTangent_eq_at_regularSphere_pieceJoin
    {β α γ : ℝ → ↥(S.position ⁻¹' Metric.sphere y r)} {p x : ℝ}
    (hβ : Continuous β) (hx : 0 < x) (hxp : x ≤ p)
    (hPeriod : Periodic β p) (hInj : InjOn β (Ioc 0 p))
    (hLeft : ∀ t ∈ J, β (x-1+t) = α t) (hRight : ∀ t ∈ J, β (x+t) = γ t)
    (j : ℕ) (hj : (β x).val ∈ (S.charts j).source)
    (hReg : fderiv ℝ (fun z ↦ ‖S.position (S.inverse j z)-y‖^2) ((S.charts j) (β x).val) ≠ 0)
    (hα : DifferentiableAt ℝ (fun t ↦ materialComplexChart (S.charts j) (α t).val) 1)
    (hγ : DifferentiableAt ℝ (fun t ↦ materialComplexChart (S.charts j) (γ t).val) 0)
    (hα0 : deriv (fun t ↦ materialComplexChart (S.charts j) (α t).val) 1 ≠ 0)
    (hγ0 : deriv (fun t ↦ materialComplexChart (S.charts j) (γ t).val) 0 ≠ 0) :
    let P := S.position ∘ S.inverse j
    let A := (S.charts j : M → Plane) ∘ Subtype.val ∘ α
    let G := (S.charts j : M → Plane) ∘ Subtype.val ∘ γ
    NormedSpace.normalize (deriv (P ∘ A) 1) = NormedSpace.normalize (deriv (P ∘ G) 0) := by
  intro P A G
  let z := (S.charts j) (β x).val
  let W := (S.charts j : M → Plane) ∘ Subtype.val ∘ β
  let C := Complex.equivRealProdCLM
  let v := C (deriv (fun t ↦ materialComplexChart (S.charts j) (α t).val) 1)
  let w := C (deriv (fun t ↦ materialComplexChart (S.charts j) (γ t).val) 0)
  have hv : HasDerivAt A v 1 := by
    have h := C.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 1 hα.hasDerivAt
    have hA : (fun t ↦ C (materialComplexChart (S.charts j) (α t).val)) = A := by
      funext t
      exact C.apply_symm_apply _
    exact hA ▸ h
  have hw : HasDerivAt G w 0 := by
    have h := C.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hγ.hasDerivAt
    have hG : (fun t ↦ C (materialComplexChart (S.charts j) (γ t).val)) = G := by
      funext t
      exact C.apply_symm_apply _
    exact hG ▸ h
  have hv0 : v ≠ 0 := fun h ↦ hα0 (C.injective (h.trans C.map_zero.symm))
  have hw0 : w ≠ 0 := fun h ↦ hγ0 (C.injective (h.trans C.map_zero.symm))
  have hv' : HasDerivWithinAt W v (Icc (x-1) x) x := by
    have hd : HasDerivAt A v (x-(x-1)) := by
      rw [show x-(x-1) = 1 by ring]
      exact hv
    refine (hd.comp_sub_const x (x-1)).hasDerivWithinAt.congr_of_mem (fun t ht ↦ ?_) (by simp)
    have h := hLeft (t-(x-1)) (show t-(x-1) ∈ J from ⟨by linarith [ht.1],by linarith [ht.2]⟩)
    rw [show x-1+(t-(x-1)) = t by ring] at h
    exact congrArg (fun u : ↥(S.position ⁻¹' Metric.sphere y r) ↦ (S.charts j) u.val) h
  have hw' : HasDerivWithinAt W w (Icc x (x+1)) x := by
    have hd : HasDerivAt G w (x-x) := by simpa only [sub_self] using hw
    refine (hd.comp_sub_const x x).hasDerivWithinAt.congr_of_mem (fun t ht ↦ ?_) (by simp)
    have h := hRight (t-x) (show t-x ∈ J from ⟨by linarith [ht.1],by linarith [ht.2]⟩)
    rw [show x+(t-x) = t by ring] at h
    exact congrArg (fun u : ↥(S.position ⁻¹' Metric.sphere y r) ↦ (S.charts j) u.val) h
  have ha : z = A 1 := by
    have h := hLeft 1 (by simp)
    rw [sub_add_cancel] at h
    exact congrArg (fun u : ↥(S.position ⁻¹' Metric.sphere y r) ↦ (S.charts j) u.val) h
  have hg : z = G 0 := by
    have h := hRight 0 (by simp)
    rw [add_zero] at h
    exact congrArg (fun u : ↥(S.position ⁻¹' Metric.sphere y r) ↦ (S.charts j) u.val) h
  have hP : DifferentiableAt ℝ P z :=
    ((S.smooth j).contDiffAt ((S.charts j).open_target.mem_nhds ((S.charts j).map_source hj)))
      |>.differentiableAt (by decide)
  rw [(hP.hasFDerivAt.comp_hasDerivAt_of_eq 1 hv ha).deriv,
    (hP.hasFDerivAt.comp_hasDerivAt_of_eq 0 hw hg).deriv]
  exact S.unitTangent_eq_at_regularSphere_join hβ hx hxp (by norm_num : (0:ℝ)<1) hPeriod hInj
    j hj hReg hv' hw' hv0 hw0

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
