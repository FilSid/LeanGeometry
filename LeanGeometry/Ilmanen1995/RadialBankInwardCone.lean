module

public import LeanGeometry.Ilmanen1995.NativeInternalLiftedInwardProduct
import all LeanGeometry.Ilmanen1995.RadialPiecewiseInward
import Mathlib.Analysis.Normed.Operator.Mul

/-! # Common-chart inward cones of actual radial banks -/

namespace LeanGeometry.Ilmanen1995

open Function Metric Set Topology

local notation "π" => Real.pi

/-- Rotate common material coordinates into the bisector coordinates of
the chosen bank. The same real-linear map acts on points and velocities. -/
@[expose] public noncomputable def slitBankNormalCLM (base : Circle) (a b : ℝ) : ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.mul ℝ ℂ (((slitBankBisector base a b)⁻¹ : Circle) : ℂ)

private noncomputable def bankConeSlope (a b : ℝ) : ℝ :=
  Real.cos (π*(b-a)) / Real.sin (π*(b-a))

/-- The fixed inward covector on each smooth branch of the actual slit
graph, expressed in the common material complex coordinates. -/
public noncomputable def slitBankInwardCovector (base : Circle) (a b : ℝ) (s : Bool) :
    ℂ →L[ℝ] ℝ :=
  (Complex.reCLM + (if s then -bankConeSlope a b else bankConeSlope a b) • Complex.imCLM).comp
    (slitBankNormalCLM base a b)

/-- The open cone requires positive inward rate on both branches.
The same condition works for convex and reflex banks. -/
@[expose] public noncomputable def slitBankInwardCone (base : Circle) (a b : ℝ) : Set ℂ :=
  {v | ∀ s : Bool, 0 < slitBankInwardCovector base a b s v}

private theorem slitBankInwardCone_eq_inter (base : Circle) (a b : ℝ) :
    slitBankInwardCone base a b =
      (slitBankInwardCovector base a b false) ⁻¹' Ioi 0 ∩
        (slitBankInwardCovector base a b true) ⁻¹' Ioi 0 := by
  ext v
  constructor
  · intro h
    exact ⟨h false,h true⟩
  · rintro ⟨hFalse,hTrue⟩ s
    cases s
    · exact hFalse
    · exact hTrue

/-- The two linear inequalities describe a nonempty open convex cone
containing the actual material angular bisector. -/
public theorem slitBankInwardCone_geometry (base : Circle) (a b : ℝ) :
    IsOpen (slitBankInwardCone base a b) ∧
      Convex ℝ (slitBankInwardCone base a b) ∧
      (slitBankBisector base a b : ℂ) ∈ slitBankInwardCone base a b := by
  refine ⟨?_,?_,?_⟩
  · rw [slitBankInwardCone_eq_inter]
    exact (isOpen_Ioi.preimage (slitBankInwardCovector base a b false).continuous).inter
      (isOpen_Ioi.preimage (slitBankInwardCovector base a b true).continuous)
  · rw [slitBankInwardCone_eq_inter]
    exact ((convex_Ioi 0).linear_preimage (slitBankInwardCovector base a b false).toLinearMap).inter
      ((convex_Ioi 0).linear_preimage (slitBankInwardCovector base a b true).toLinearMap)
  · intro s
    have hOne : slitBankNormalCLM base a b (slitBankBisector base a b : ℂ) = 1 := by
      change (((slitBankBisector base a b)⁻¹ : Circle) : ℂ) * (slitBankBisector base a b : ℂ) = 1
      rw [← Circle.coe_mul,inv_mul_cancel]
      rfl
    change 0 < (slitBankNormalCLM base a b (slitBankBisector base a b : ℂ)).re +
      (if s then -bankConeSlope a b else bankConeSlope a b) *
        (slitBankNormalCLM base a b (slitBankBisector base a b : ℂ)).im
    rw [hOne]
    simp

private theorem min_slitBankInwardCovector (base : Circle) (a b : ℝ) (v : ℂ) :
    min (slitBankInwardCovector base a b false v) (slitBankInwardCovector base a b true v) =
      (slitBankNormalCLM base a b v).re - |bankConeSlope a b| * |(slitBankNormalCLM base a b v).im| := by
  let z := slitBankNormalCLM base a b v
  let k := bankConeSlope a b
  change min (z.re + k*z.im) (z.re + (-k)*z.im) = z.re - |k| * |z.im|
  rw [← abs_mul]
  rcases le_total 0 (k*z.im) with h | h
  · rw [abs_of_nonneg h,min_eq_right]
    · ring
    · linarith
  · rw [abs_of_nonpos h,min_eq_left]
    · ring
    · linarith

/-- A material direction is allowed exactly when its bisector
component strictly dominates tangential drift at the corner. -/
public theorem mem_slitBankInwardCone_iff (base : Circle) (a b : ℝ) (v : ℂ) :
    v ∈ slitBankInwardCone base a b ↔
      |Real.cos (π*(b-a)) / Real.sin (π*(b-a))| * |(slitBankNormalCLM base a b v).im| <
        (slitBankNormalCLM base a b v).re := by
  rw [slitBankInwardCone_eq_inter]
  change (0 < slitBankInwardCovector base a b false v ∧ 0 < slitBankInwardCovector base a b true v) ↔ _
  rw [← lt_min_iff,min_slitBankInwardCovector]
  exact sub_pos

/-- On either true branch the height is the corresponding linear
covector. The two formulas agree at the tip. -/
public theorem slitBankHeight_eq_inwardCovector (base : Circle) (a b : ℝ) (z : ℂ) (s : Bool)
    (hs : if s then 0 ≤ (slitBankNormalCLM base a b z).im else (slitBankNormalCLM base a b z).im ≤ 0) :
    slitBankHeight (π*(b-a)) (slitBankNormalCLM base a b z) = slitBankInwardCovector base a b s z := by
  let w := slitBankNormalCLM base a b z
  let k := bankConeSlope a b
  change w.re - k * |w.im| = w.re + (if s then -k else k) * w.im
  cases s
  · change w.im ≤ 0 at hs
    simp only [Bool.false_eq_true,ite_false,abs_of_nonpos hs]
    ring
  · change 0 ≤ w.im at hs
    simp only [ite_true,abs_of_nonneg hs]
    ring

private theorem slitBankInwardProduct_symm_height (base : Circle) (a b : ℝ) (z : ℂ) :
    ((slitBankInwardProduct base a b).symm z).2 =
      slitBankHeight (π*(b-a)) (slitBankNormalCLM base a b z) := by
  change slitBankHeight (π*(b-a)) ((slitBankBisector base a b : ℂ)⁻¹ * z) = _
  rw [← Circle.coe_inv]
  rfl

/-- The two covectors give a uniform lower bound on the height increment,
including translations that pass across the switch of graph branches. -/
public theorem slitBankInwardProduct_translate_height (base : Circle) (a b : ℝ)
    (w : ℝ × ℝ) (v : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    let G := slitBankInwardProduct base a b
    w.2 + t * min (slitBankInwardCovector base a b false v) (slitBankInwardCovector base a b true v) ≤
      (G.symm (G w + t • v)).2 := by
  intro G
  have hBase : w.2 = slitBankHeight (π*(b-a)) (slitBankNormalCLM base a b (G w)) := by
    rw [← slitBankInwardProduct_symm_height]
    exact congrArg Prod.snd (G.symm_apply_apply w).symm
  rw [slitBankInwardProduct_symm_height,hBase,map_add,map_smul,min_slitBankInwardCovector]
  have h := slitBankHeight_increase (π*(b-a)) (slitBankNormalCLM base a b (G w))
    (t • slitBankNormalCLM base a b v)
  have hScale : (t • slitBankNormalCLM base a b v).re -
      |bankConeSlope a b| * |(t • slitBankNormalCLM base a b v).im| =
      t * ((slitBankNormalCLM base a b v).re - |bankConeSlope a b| * |(slitBankNormalCLM base a b v).im|) := by
    simp only [Complex.smul_re,Complex.smul_im,smul_eq_mul,abs_mul,abs_of_nonneg ht]
    ring
  change _ + ((t • slitBankNormalCLM base a b v).re - |bankConeSlope a b| *
    |(t • slitBankNormalCLM base a b v).im|) ≤ _ at h
  rw [hScale] at h
  exact h

/-- Translation by a positive time in any allowed common-coordinate
direction takes every nonnegative graph height to strictly positive
height. The assertion is independent of which branch contains the
initial point. -/
public theorem slitBankInwardProduct_translate_pos (base : Circle) (a b : ℝ)
    {w : ℝ × ℝ} (hw : 0 ≤ w.2) {v : ℂ} (hv : v ∈ slitBankInwardCone base a b)
    {t : ℝ} (ht : 0 < t) :
    let G := slitBankInwardProduct base a b
    0 < (G.symm (G w + t • v)).2 := by
  intro G
  have hLower := slitBankInwardProduct_translate_height base a b w v ht.le
  have hc : 0 < min (slitBankInwardCovector base a b false v) (slitBankInwardCovector base a b true v) :=
    lt_min (hv false) (hv true)
  exact (add_pos_of_nonneg_of_pos hw (mul_pos ht hc)).trans_le hLower

section LiftedTranslation

variable {M : Type*} [TopologicalSpace M] {A : Set M} {x : M} {m : ℕ}

/-- The native inward product lifts a straight common-coordinate
translation to the same actual selected bank. The initial visit is
preserved literally, and every translated point in the window has a
unique visit in this selected lift. Both neighboring boundary edge
visits are included, since the start may have either horizontal sign. -/
public theorem MaterialSlitRadialBankBasis.exists_lifted_inwardCone_track
    (B : MaterialSlitRadialBankBasis A x m) (i : Fin m) {r : ℝ} (hrR : r ≤ B.radius) :
    let G := slitBankInwardProduct B.base (B.nodes i.castSucc) (B.nodes i.succ)
    let U := MaterialCutOpen.lift (A := A) (B.window r) (B.bank B.radius i)
    ∀ (H : ↥{w : ℝ × ℝ | ‖G w‖ < r ∧ 0 ≤ w.2} ≃ₜ U)
      (_ : ∀ w, (H w).val.project.val = B.chart (G w.val))
      (_ : ∀ w, (H w).val ∈ MaterialCutOpen.boundary A ↔ w.val.2 = 0)
      (w : ↥{w : ℝ × ℝ | ‖G w‖ < r ∧ 0 ≤ w.2})
      (v : ℂ) (_ : v ∈ slitBankInwardCone B.base (B.nodes i.castSucc) (B.nodes i.succ))
      {T : ℝ} (hT : 0 < T) (_ : ‖G w.val + T • v‖ < r),
      ∃ γ : ↥(Icc (0 : ℝ) T) → U, Continuous γ ∧
        γ ⟨0,le_rfl,hT.le⟩ = H w ∧
        (∀ t, (γ t).val.project.val = B.chart (G w.val + t.val • v)) ∧
        (∀ t, (γ t).val ∈ MaterialCutOpen.boundary A ↔ t.val = 0 ∧ w.val.2 = 0) ∧
        ∀ (t : ↥(Icc (0 : ℝ) T)) (u : U),
          u.val.project.val = B.chart (G w.val + t.val • v) → u = γ t := by
  intro G U H hRead hBoundary w v hv T hT hEnd
  let L (t : ↥(Icc (0 : ℝ) T)) := G w.val + t.val • v
  have hRadius (t : ↥(Icc (0 : ℝ) T)) : ‖L t‖ < r := by
    have hS : G w.val ∈ ball (0 : ℂ) r := by
      rw [mem_ball,dist_zero_right]
      exact w.property.1
    have hE : G w.val + T • v ∈ ball (0 : ℂ) r := by
      rw [mem_ball,dist_zero_right]
      exact hEnd
    have hs : t.val / T ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg t.property.1 hT.le,(div_le_one hT).mpr t.property.2⟩
    have he : AffineMap.lineMap (G w.val) (G w.val + T • v) (t.val / T) = L t := by
      rw [AffineMap.lineMap_apply_module', add_sub_cancel_left,smul_smul,
        div_mul_cancel₀ _ hT.ne']
      exact add_comm _ _
    have hSeg := (convex_ball (0 : ℂ) r).segment_subset hS hE (lineMap_mem_segment ℝ _ _ hs)
    rwa [he,mem_ball,dist_zero_right] at hSeg
  have hZero (t : ↥(Icc (0 : ℝ) T)) (ht : t.val = 0) : G.symm (L t) = w.val := by
    simp only [L,ht,zero_smul,add_zero,G.symm_apply_apply]
  have hPos (t : ↥(Icc (0 : ℝ) T)) (ht : 0 < t.val) : 0 < (G.symm (L t)).2 :=
    slitBankInwardProduct_translate_pos B.base (B.nodes i.castSucc) (B.nodes i.succ) w.property.2 hv ht
  let z (t : ↥(Icc (0 : ℝ) T)) : ↥{w : ℝ × ℝ | ‖G w‖ < r ∧ 0 ≤ w.2} :=
    ⟨G.symm (L t),by
      rw [mem_ofPred_eq,G.apply_symm_apply]
      refine ⟨hRadius t,?_⟩
      rcases t.property.1.eq_or_lt with ht | ht
      · rw [hZero t ht.symm]
        exact w.property.2
      · exact (hPos t ht).le⟩
  let γ (t : ↥(Icc (0 : ℝ) T)) : U := H (z t)
  have hProj (t : ↥(Icc (0 : ℝ) T)) : (γ t).val.project.val = B.chart (L t) := by
    change (H (z t)).val.project.val = _
    rw [hRead]
    change B.chart (G (G.symm (L t))) = _
    rw [G.apply_symm_apply]
  refine ⟨γ,?_,?_,hProj,?_,?_⟩
  · have hL : Continuous L := continuous_const.add (continuous_subtype_val.smul continuous_const)
    exact H.continuous.comp ((G.symm.continuous.comp hL).subtype_mk _)
  · exact congrArg H (Subtype.ext (hZero ⟨0,le_rfl,hT.le⟩ rfl))
  · intro t
    change (H (z t)).val ∈ MaterialCutOpen.boundary A ↔ _
    rw [hBoundary]
    change (G.symm (L t)).2 = 0 ↔ t.val = 0 ∧ w.val.2 = 0
    rcases t.property.1.eq_or_lt with ht | ht
    · rw [hZero t ht.symm]
      exact ⟨fun he ↦ ⟨ht.symm,he⟩,And.right⟩
    · exact ⟨fun he ↦ ((hPos t ht).ne' he).elim,
        fun he ↦ (ht.ne' he.1).elim⟩
  · intro t u hu
    obtain ⟨w',rfl⟩ := H.surjective u
    rw [hRead] at hu
    have hS : ∀ c : ℂ, ‖c‖ < r → c ∈ B.chart.source := by
      intro c hc
      apply B.source
      rw [mem_closedBall,dist_zero_right]
      exact hc.le.trans hrR
    have he := B.chart.injOn (hS _ w'.property.1) (hS _ (hRadius t)) hu
    change H w' = H (z t)
    apply congrArg H
    exact Subtype.ext ((G.symm_apply_apply w'.val).symm.trans (congrArg G.symm he))

end LiftedTranslation

end LeanGeometry.Ilmanen1995
