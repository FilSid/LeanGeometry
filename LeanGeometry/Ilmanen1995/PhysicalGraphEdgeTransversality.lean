module

public import LeanGeometry.Ilmanen1995.RegularClosedInwardTrack
public import LeanGeometry.Ilmanen1995.PhysicalBoundaryGraphSwitchLocal
public import LeanGeometry.Ilmanen1995.StrictMaterialInward
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.DimOne

/-! # Actual one-sided tangent bounds in a physical boundary graph -/

namespace LeanGeometry.Ilmanen1995

open Function Filter Set Topology
open scoped ComplexConjugate NNReal Topology

local notation "I" => unitInterval
local notation "J₀" => Icc (0 : ℝ) 1

private theorem abs_derivWithin_le_of_lipschitz_graph
    {φ u v : ℝ → ℝ} {L : ℝ≥0} {D T : Set ℝ} {x a b : ℝ}
    (hφ : LipschitzOnWith L φ D) (hxD : u x ∈ D)
    (hxGraph : v x = φ (u x))
    (hu : HasDerivWithinAt u a T x) (hv : HasDerivWithinAt v b T x)
    (hUnique : UniqueDiffWithinAt ℝ T x)
    (hGraph : ∀ᶠ t in 𝓝[T] x, u t ∈ D ∧ v t = φ (u t)) :
    |b| ≤ (L : ℝ) * |a| := by
  have : NeBot (𝓝[T \ {x}] x) := accPt_principal_iff_nhdsWithin.mp hUnique.accPt
  have hU := (hasDerivWithinAt_iff_tendsto_slope.mp hu).abs
  have hV := (hasDerivWithinAt_iff_tendsto_slope.mp hv).abs
  apply le_of_tendsto_of_tendsto hV (tendsto_const_nhds.mul hU)
  have hNear := hGraph.filter_mono (nhdsWithin_mono _ (sdiff_subset : T \ {x} ⊆ T))
  filter_upwards [hNear] with t ht
  have h := hφ.dist_le_mul (u t) ht.1 (u x) hxD
  rw [Real.dist_eq,Real.dist_eq,← ht.2,← hxGraph] at h
  simp only [slope_fun_def_field,abs_div]
  have h' := div_le_div_of_nonneg_right h (abs_nonneg (t-x))
  rwa [mul_div_assoc] at h'

section ActualBoundary

variable {B : Type*} [TopologicalSpace B] {p : B → ℂ} {V : Set B} {q : B}
  (G : PhysicalBoundaryGraph p V q)

/-- A regular boundary parameter in an actual visit graph satisfies
the Lipschitz tangent bound, including at either closed endpoint.
The derivative is read from the same labelled visit, even when its
physical point lies on another shore. -/
public theorem PhysicalBoundaryGraph.closedEdge_tangent_slope
    (b : I → B) (hb : Continuous b) (hbV : ∀ t, b t ∉ V)
    (γ : ℝ → ℂ) (hRead : ∀ t : I, γ t.val = p (b t))
    {x : ℝ} (hx : x ∈ J₀) (hxPatch : b ⟨x,hx⟩ ∈ G.patch)
    (hγ : DifferentiableWithinAt ℝ γ J₀ x) {L : ℝ≥0}
    (hLip : LipschitzOnWith L G.height (Ioo (-G.r) G.r)) :
    let u := G.linear.symm (derivWithin γ J₀ x)
    |u.2| ≤ (L : ℝ) * |u.1| := by
  intro u
  let c (t : ℝ) := G.linear.symm (γ t - p q)
  have hCoord (t : ℝ) (ht : t ∈ J₀) (hB : b ⟨t,ht⟩ ∈ G.patch) :
      (c t).1 ∈ Ioo (-G.r) G.r ∧ (c t).2 = G.height (c t).1 := by
    let z := G.coord.symm ⟨b ⟨t,ht⟩,hB⟩
    have hz : (G.coord z).val = b ⟨t,ht⟩ := congrArg Subtype.val (G.coord.apply_symm_apply _)
    have h := G.read z
    rw [hz,← hRead ⟨t,ht⟩] at h
    have hC : c t = z.val := by
      change G.linear.symm (γ t - p q) = z.val
      rw [h,add_sub_cancel_left,G.linear.symm_apply_apply]
    have hWeak : G.height z.val.1 ≤ z.val.2 := z.property.2
    have hNot : ¬ G.height z.val.1 < z.val.2 := by
      intro hStrict
      exact hbV ⟨t,ht⟩ (hz ▸ (G.side z).mpr hStrict)
    rw [hC]
    exact ⟨G.window_x z.property.1,le_antisymm (le_of_not_gt hNot) hWeak⟩
  have hDiff : HasDerivWithinAt c u J₀ x := by
    have hOuter := G.linear.symm.toContinuousLinearMap.hasFDerivAt
      (x := γ x - p q)
    exact hOuter.comp_hasDerivWithinAt x (hγ.hasDerivWithinAt.sub_const (p q))
  have hPull : Continuous (b ∘ projIcc (0 : ℝ) 1 zero_le_one) :=
    hb.comp (continuous_projIcc)
  have hNear : ∀ᶠ t in 𝓝 x, (b ∘ projIcc (0 : ℝ) 1 zero_le_one) t ∈ G.patch := by
    have hCenter : (b ∘ projIcc (0 : ℝ) 1 zero_le_one) x ∈ G.patch := by
      rwa [Function.comp_apply,projIcc_of_mem _ hx]
    exact ((G.patch_open.preimage hPull).mem_nhds hCenter)
  have hLocal : ∀ᶠ t in 𝓝[J₀] x, (c t).1 ∈ Ioo (-G.r) G.r ∧ (c t).2 = G.height (c t).1 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hNear, self_mem_nhdsWithin] with t hB ht
    rw [Function.comp_apply,projIcc_of_mem _ ht] at hB
    exact hCoord t ht hB
  have hAt := hCoord x hx hxPatch
  have hX := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt x hDiff
  have hY := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt x hDiff
  exact abs_derivWithin_le_of_lipschitz_graph hLip hAt.1 hAt.2 hX hY
    (uniqueDiffOn_Icc_zero_one x hx) hLocal

private theorem im_conj_mul_realLinearEquiv (L : (ℝ × ℝ) ≃L[ℝ] ℂ) (u v : ℝ × ℝ) :
    (conj (L u) * L v).im = (conj (L (1,0)) * L (0,1)).im * (u.1 * v.2 - u.2 * v.1) := by
  have hL (z : ℝ × ℝ) : L z = z.1 • L (1,0) + z.2 • L (0,1) := by
    have hz : z.1 • ((1,0) : ℝ × ℝ) + z.2 • ((0,1) : ℝ × ℝ) = z := by
      ext <;> simp
    conv_lhs => rw [← hz]
    rw [map_add,map_smul,map_smul]
  rw [hL u,hL v]
  simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.add_im,Complex.add_re,
    Complex.smul_im,Complex.smul_re,smul_eq_mul]
  ring

/-- A strict inward slope margin gives a positive common-coordinate
determinant for the actual oriented edge, including at its endpoints.
The orientation condition is the sign of the edge's horizontal
tangent in the actual affine graph frame. -/
public theorem PhysicalBoundaryGraph.closedEdge_inwardDet_pos
    (b : I → B) (hb : Continuous b) (hbV : ∀ t, b t ∉ V)
    (γ : ℝ → ℂ) (hRead : ∀ t : I, γ t.val = p (b t))
    {x : ℝ} (hx : x ∈ J₀) (hxPatch : b ⟨x,hx⟩ ∈ G.patch)
    (hγ : DifferentiableWithinAt ℝ γ J₀ x) {L : ℝ≥0}
    (hLip : LipschitzOnWith L G.height (Ioo (-G.r) G.r))
    (v : ℂ)
    (hDirection : (L : ℝ) * |(G.linear.symm v).1| < (G.linear.symm v).2)
    (hOrientation : 0 < (conj (G.linear (1,0)) * G.linear (0,1)).im *
      (G.linear.symm (derivWithin γ J₀ x)).1) :
    0 < (conj (derivWithin γ J₀ x) * v).im := by
  let A := (conj (G.linear (1,0)) * G.linear (0,1)).im
  let u := G.linear.symm (derivWithin γ J₀ x)
  let w := G.linear.symm v
  have hSlope : |u.2| ≤ (L : ℝ) * |u.1| := G.closedEdge_tangent_slope b hb hbV γ hRead hx hxPatch hγ hLip
  have hOrientation' : 0 < A * u.1 := hOrientation
  have hAbs : |A * u.2| ≤ (L : ℝ) * (A * u.1) := by
    calc
      |A * u.2| = |A| * |u.2| := abs_mul _ _
      _ ≤ |A| * ((L : ℝ) * |u.1|) := mul_le_mul_of_nonneg_left hSlope (abs_nonneg A)
      _ = (L : ℝ) * |A * u.1| := by rw [abs_mul]; ring
      _ = _ := by rw [abs_of_pos hOrientation']
  have hLow : A * u.2 * w.1 ≤ (A * u.1) * ((L : ℝ) * |w.1|) := by
    calc
      _ ≤ |A * u.2 * w.1| := le_abs_self _
      _ ≤ ((L : ℝ) * (A * u.1)) * |w.1| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right hAbs (abs_nonneg _)
      _ = _ := by ring
  have hHigh := mul_lt_mul_of_pos_left hDirection hOrientation'
  have hDet := im_conj_mul_realLinearEquiv G.linear u w
  rw [show G.linear u = derivWithin γ J₀ x from G.linear.apply_symm_apply _,
    show G.linear w = v from G.linear.apply_symm_apply _] at hDet
  rw [hDet]
  change 0 < A * (u.1*w.2-u.2*w.1)
  linarith only [hLow,hHigh,show A*(u.1*w.2-u.2*w.1) = (A*u.1)*w.2-(A*u.2)*w.1 by ring]

private theorem im_conj_mul_realLinearEquiv_basis_ne_zero (L : (ℝ × ℝ) ≃L[ℝ] ℂ) :
    (conj (L (1,0)) * L (0,1)).im ≠ 0 := by
  let a := L (1,0)
  let b := L (0,1)
  have ha : a ≠ 0 := by
    intro h
    have he : ((1,0) : ℝ × ℝ) = 0 := L.injective (h.trans (map_zero L).symm)
    exact one_ne_zero (congrArg Prod.fst he)
  intro hz
  have hz' : (b/a).im = 0 := by
    rw [Complex.div_im,← sub_div]
    have h : b.im * a.re - b.re * a.im = 0 := by
      change (conj a * b).im = 0 at hz
      rw [Complex.mul_im,Complex.conj_re,Complex.conj_im] at hz
      linarith only [hz, show a.re*b.im+(-a.im)*b.re = b.im*a.re-b.re*a.im by ring]
    rw [h,zero_div]
  have hRe : Complex.ofReal (b/a).re = b/a := by
    apply Complex.ext
    · rfl
    · rw [Complex.ofReal_im,hz']
  have hDep : (b/a).re • a = b := by rw [Complex.real_smul,hRe,div_mul_cancel₀ _ ha]
  have h := L.injective (show L ((b/a).re • ((1,0) : ℝ × ℝ)) = L (0,1) from
    (map_smul L _ _).trans hDep)
  exact (show (0 : ℝ) ≠ 1 from zero_ne_one) (by simpa using congrArg Prod.snd h)

include G in
/-- A strict inward material field is transverse to each regular
one-sided actual boundary tangent. Regraphing uses the given strict
displacement tolerance and aligns the vertical axis with the actual
field, so no slope bound in the initial chart is imposed. -/
public theorem PhysicalBoundaryGraph.closedEdge_inwardDet_ne_zero_of_strictMaterialInward
    (b : I → B) (hb : Continuous b) (hbV : ∀ t, b t ∉ V)
    (γ : ℝ → ℂ) (hRead : ∀ t : I, γ t.val = p (b t))
    {x : ℝ} (hx : x ∈ J₀) (hCenter : b ⟨x,hx⟩ = q)
    (hγ : DifferentiableWithinAt ℝ γ J₀ x)
    (hRegular : derivWithin γ J₀ x ≠ 0)
    {v : ℂ} (hv : IsStrictMaterialInward p V q v) :
    (conj (derivWithin γ J₀ x) * v).im ≠ 0 := by
  obtain ⟨r,η,hr,hrG,hη,hMargin⟩ := G.exists_transverse_secant_of_strictMaterialInward hv
  obtain ⟨H,_,hVert,_⟩ := G.exists_regraph_at_vertical_on hr hrG hη hMargin
  have hV : H.linear (0,1) = v := hVert.trans (G.linear.apply_symm_apply v)
  obtain ⟨L,hLip⟩ := H.height_lipschitz
  let u := H.linear.symm (derivWithin γ J₀ x)
  have hSlope : |u.2| ≤ (L : ℝ) * |u.1| :=
    H.closedEdge_tangent_slope b hb hbV γ hRead hx (hCenter.symm ▸ H.center_mem) hγ hLip
  have hu : u.1 ≠ 0 := by
    intro h
    have h₂ : u.2 = 0 := by
      rw [h,abs_zero,mul_zero] at hSlope
      exact abs_eq_zero.mp (le_antisymm hSlope (abs_nonneg _))
    apply hRegular
    rw [← H.linear.apply_symm_apply (derivWithin γ J₀ x)]
    change H.linear u = 0
    rw [show u = 0 from Prod.ext h h₂,map_zero]
  have hDet := im_conj_mul_realLinearEquiv H.linear u (0,1)
  rw [show H.linear u = derivWithin γ J₀ x from H.linear.apply_symm_apply _,hV] at hDet
  rw [hDet]
  simpa only [hV,mul_one,mul_zero,sub_zero] using
    mul_ne_zero (im_conj_mul_realLinearEquiv_basis_ne_zero H.linear) hu

end ActualBoundary

end LeanGeometry.Ilmanen1995
