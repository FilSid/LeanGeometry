module

public import LeanGeometry.Ilmanen1995.MaterialChartImmersionJets
import LeanGeometry.Ilmanen1995.SharedEdgeConormal
import Mathlib.Tactic.Module

/-! # Inward conormals for orientation-reversing material chart transitions -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set
open scoped ContDiff InnerProductSpace Topology

local notation "Plane" => ℝ × ℝ
local notation "std" => (Module.Basis.finTwoProd ℝ)

variable {M E : Type*} [TopologicalSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Oppositely oriented orthonormal frames in one material tangent plane
induce opposite quarter-turns. Exchanging the two vectors of the negative
frame reduces the comparison to positive frames. -/
public theorem frameLeftTurn_eq_neg_of_opposite_material_frames
    (L : Plane →ₗ[ℝ] E) (hL : Injective L) (a b c : Module.Basis (Fin 2) ℝ Plane)
    (hb : Orthonormal ℝ (fun j ↦ L (b j))) (hc : Orthonormal ℝ (fun j ↦ L (c j)))
    (hbNeg : a.det b < 0) (hcPos : 0 < a.det c) (u : Plane) :
    frameLeftTurn (L (b 0)) (L (b 1)) (L u) =
      -frameLeftTurn (L (c 0)) (L (c 1)) (L u) := by
  let σ := Equiv.swap (0 : Fin 2) 1
  let b' := b.reindex σ
  have hb' : (b' : Fin 2 → Plane) = b ∘ σ := by
    funext j
    simp only [b', Module.Basis.reindex_apply, σ, Equiv.symm_swap, comp_apply]
  have hbPos : 0 < a.det b' := by
    rw [hb', (a.det).map_swap (b : Fin 2 → Plane) (show (0 : Fin 2) ≠ 1 by decide)]
    exact neg_pos.mpr hbNeg
  have hbO : Orthonormal ℝ (fun j ↦ L (b' j)) := hb'.symm ▸ hb.comp σ σ.injective
  have h := frameLeftTurn_eq_of_positive_material_frames L hL a b' c hbO hc hbPos hcPos u
  rw [hb'] at h
  simp only [σ, comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at h
  have hSwap : frameLeftTurn (L (b 1)) (L (b 0)) (L u) =
      -frameLeftTurn (L (b 0)) (L (b 1)) (L u) := by
    simp only [frameLeftTurn]
    module
  simpa only [neg_neg] using congrArg Neg.neg (hSwap.symm.trans h)

/-- In a negative chart transition, matching positively rescaled ambient
velocities have opposite canonical conormals. -/
public theorem planarImmersionPathConormal_neg_of_negative_chart_change
    {F G : Plane → E} {p q : ℝ → Plane} {s t : ℝ} (D : Plane ≃L[ℝ] Plane)
    (hD : fderiv ℝ F (p s) = (fderiv ℝ G (q t)).comp (D : Plane →L[ℝ] Plane))
    (hNeg : D.toLinearEquiv.toLinearMap.det < 0)
    (hG : DifferentiableAt ℝ G (q t)) (hImm : Injective (fderiv ℝ G (q t)))
    (hq : DifferentiableAt ℝ q t) {r : ℝ} (hr : 0 < r)
    (hVel : deriv (F ∘ p) s = r • deriv (G ∘ q) t) :
    planarImmersionPathConormal F p s = -planarImmersionPathConormal G q t := by
  let L := fderiv ℝ G (q t)
  have hI : Injective (fderiv ℝ F (p s)) := hD.symm ▸ hImm.comp D.injective
  let P : Fin 2 → Plane := fun j ↦ chartGramSchmidtFrame F j (p s)
  let Q : Fin 2 → Plane := fun j ↦ chartGramSchmidtFrame G j (q t)
  have hP : Orthonormal ℝ (fun j ↦ fderiv ℝ F (p s) (P j)) := orthonormal_chartGramSchmidtFrame hI
  have hP' : Orthonormal ℝ (fun j ↦ L ((D ∘ P) j)) := by
    simpa only [L,hD,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,comp_apply] using hP
  have hQ : Orthonormal ℝ (fun j ↦ L (Q j)) := orthonormal_chartGramSchmidtFrame hImm
  have hDim : Fintype.card (Fin 2) = Module.finrank ℝ Plane := by simp [Module.finrank_prod]
  let b : Module.Basis (Fin 2) ℝ Plane := basisOfLinearIndependentOfCardEqFinrank
    (hP'.linearIndependent.of_comp L.toLinearMap) hDim
  let c : Module.Basis (Fin 2) ℝ Plane := basisOfLinearIndependentOfCardEqFinrank
    (hQ.linearIndependent.of_comp L.toLinearMap) hDim
  have hb : (b : Fin 2 → Plane) = D ∘ P := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have hc : (c : Fin 2 → Plane) = Q := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have hbNeg : (std).det b < 0 := by
    rw [hb, show (D : Plane → Plane) = D.toLinearEquiv.toLinearMap from rfl, Module.Basis.det_comp]
    exact mul_neg_of_neg_of_pos hNeg (det_chartGramSchmidtFrame_pos hI)
  have hcPos : 0 < (std).det c := hc.symm ▸ det_chartGramSchmidtFrame_pos hImm
  have hbO : Orthonormal ℝ (fun j ↦ L (b j)) := hb.symm ▸ hP'
  have hcO : Orthonormal ℝ (fun j ↦ L (c j)) := hc.symm ▸ hQ
  let u := ‖deriv (G ∘ q) t‖⁻¹ • deriv q t
  have hu : NormedSpace.normalize (deriv (G ∘ q) t) = L u := by
    rw [NormedSpace.normalize, map_smul, (hG.hasFDerivAt.comp_hasDerivAt t hq.hasDerivAt).deriv]
  have hTurn := frameLeftTurn_eq_neg_of_opposite_material_frames L.toLinearMap hImm std b c
    hbO hcO hbNeg hcPos u
  rw [hb,hc] at hTurn
  change frameLeftTurn (fderiv ℝ F (p s) (P 0)) (fderiv ℝ F (p s) (P 1))
      (NormedSpace.normalize (deriv (F ∘ p) s)) =
    -frameLeftTurn (L (Q 0)) (L (Q 1)) (NormedSpace.normalize (deriv (G ∘ q) t))
  rw [hD,hVel,NormedSpace.normalize_smul_of_pos hr,hu]
  exact hTurn

/-- Under a negative overlap Jacobian, two actual germs of the same
material edge that run in the same direction have opposite canonical
conormals. Together with the positive-chart reversal case, this permits
independent orientations of the material charts on the two sides. -/
public theorem planarImmersionPathConormal_neg_of_negative_material_chart_overlap
    (a b : OpenPartialHomeomorph M Plane) {p q : Plane → M}
    (hp : EqOn p a.symm a.target) (hq : EqOn q b.symm b.target)
    (hab : ContDiffOn ℝ 1 (a.symm.trans b) (a.symm.trans b).source)
    (hba : ContDiffOn ℝ 1 (b.symm.trans a) (b.symm.trans a).source)
    (X : M → E) {x : M} (hx : x ∈ a.source ∩ b.source)
    (hNeg : (fderiv ℝ (a.symm.trans b) (a x)).toLinearMap.det < 0)
    (hG : DifferentiableAt ℝ (X ∘ q) (b x)) (hImm : Injective (fderiv ℝ (X ∘ q) (b x)))
    {η ζ : ℝ → Plane} {s t : ℝ} (hη : η s = a x) (hζ : ζ t = b x)
    (hζD : DifferentiableAt ℝ ζ t) {φ : ℝ → ℝ} {r : ℝ}
    (hφ : HasDerivAt φ r s) (hφt : φ s = t) (hr : 0 < r)
    (hPath : p ∘ η =ᶠ[𝓝 s] (q ∘ ζ) ∘ φ) :
    planarImmersionPathConormal (X ∘ p) η s = -planarImmersionPathConormal (X ∘ q) ζ t := by
  obtain ⟨D,hD,hF,_⟩ := exists_materialChartImmersionFirstJet a b hp hq hab hba
    (show EqOn (X ∘ p) (X ∘ p) a.target from fun _ _ ↦ rfl)
    (show EqOn (X ∘ q) (X ∘ q) b.target from fun _ _ ↦ rfl) hx hG
  have hDNeg : D.toLinearEquiv.toLinearMap.det < 0 := by
    have hEq : ((D : Plane →L[ℝ] Plane).toLinearMap) =
        (fderiv ℝ (a.symm.trans b) (a x)).toLinearMap := congrArg _ hD.fderiv.symm
    change (D : Plane →L[ℝ] Plane).toLinearMap.det < 0
    rw [hEq]
    exact hNeg
  have hDiff : DifferentiableAt ℝ ((X ∘ q) ∘ ζ) (φ s) := by
    rw [hφt]
    exact (hζ.symm ▸ hG).comp t hζD
  have hP : (X ∘ p) ∘ η =ᶠ[𝓝 s] ((X ∘ q) ∘ ζ) ∘ φ := hPath.mono fun _ h ↦ congrArg X h
  have hVel := hP.deriv_eq.trans (hDiff.hasDerivAt.scomp s hφ).deriv
  exact planarImmersionPathConormal_neg_of_negative_chart_change D
    (by rw [hη,hζ,hF.fderiv]) hDNeg (hζ.symm ▸ hG) (hζ.symm ▸ hImm) hζD hr
    (by simpa only [hφt] using hVel)

end LeanGeometry.Ilmanen1995
