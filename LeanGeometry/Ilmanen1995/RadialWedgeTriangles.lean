module

public import LeanGeometry.Ilmanen1995.TriangleStokes
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Smooth triangle charts for a radial wedge -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology
open scoped ContDiff Topology

local notation "Plane" => ℝ × ℝ

/-- The normalized slope coordinate in the right-facing wedge.
The lower and upper bounding rays have coordinates zero and one. -/
@[expose] public noncomputable def radialWedgeSlope (z : Plane) : ℝ :=
  (z.2 / z.1 + 1) / 2

/-- The material chart of the outer strip of a radial wedge. The
first coordinate reaches from the inner section `x = a` to the
actual graph `x = R(s)`. -/
@[expose] public def radialWedgeOuter (a : ℝ) (R : ℝ → ℝ) (z : Plane) : Plane :=
  let x := a + z.1 * (R z.2 - a)
  (x,x * (2 * z.2 - 1))

/-- The inverse coordinates, away from (x=0) and (R(s)=a). -/
@[expose] public noncomputable def radialWedgeOuterInverse (a : ℝ) (R : ℝ → ℝ) (z : Plane) : Plane :=
  let s := radialWedgeSlope z
  ((z.1-a)/(R s-a),s)

private theorem radialWedgeOuter_contDiff_aux {n : ℕ∞ω} {R : ℝ → ℝ}
    (hR : ContDiff ℝ n R) (a : ℝ) :
    ContDiff ℝ n (radialWedgeOuter a R) := by
  have hX : ContDiff ℝ n (fun z : Plane ↦ a + z.1 * (R z.2-a)) :=
    contDiff_const.add (contDiff_fst.mul ((hR.comp contDiff_snd).sub contDiff_const))
  exact hX.prodMk (hX.mul ((contDiff_const.mul contDiff_snd).sub contDiff_const))

/-- The outer strip map is smooth even on a neighborhood of its
corners. -/
public theorem radialWedgeOuter_contDiff {n : ℕ∞ω} {R : ℝ → ℝ}
    (hR : ContDiff ℝ n R) (a : ℝ) :
    ContDiff ℝ n (radialWedgeOuter a R) :=
  radialWedgeOuter_contDiff_aux hR a

private theorem radialWedgeSlope_contDiffOn (n : ℕ∞ω) :
    ContDiffOn ℝ n radialWedgeSlope {z : Plane | 0 < z.1} := by
  unfold radialWedgeSlope
  have h₂ : ContDiffOn ℝ n (Prod.snd : Plane → ℝ) {z : Plane | 0 < z.1} :=
    contDiff_snd.contDiffOn
  have h₁ : ContDiffOn ℝ n (Prod.fst : Plane → ℝ) {z : Plane | 0 < z.1} :=
    contDiff_fst.contDiffOn
  exact ((h₂.div h₁ (fun z hz ↦ (show 0 < z.1 from hz).ne')).add contDiffOn_const).div_const 2

private theorem radialWedgeSlope_outer {a : ℝ} {R : ℝ → ℝ} {z : Plane}
    (hz : (radialWedgeOuter a R z).1 ≠ 0) :
    radialWedgeSlope (radialWedgeOuter a R z) = z.2 := by
  change ((radialWedgeOuter a R z).1 * (2 * z.2 - 1) /
    (radialWedgeOuter a R z).1 + 1) / 2 = z.2
  rw [mul_comm,mul_div_cancel_right₀ _ hz]
  ring

private theorem radialWedgeOuterInverse_left {a : ℝ} {R : ℝ → ℝ} {z : Plane}
    (hR : a < R z.2) (hX : 0 < (radialWedgeOuter a R z).1) :
    radialWedgeOuterInverse a R (radialWedgeOuter a R z) = z := by
  have hS := radialWedgeSlope_outer hX.ne'
  apply Prod.ext
  · change ((a+z.1*(R z.2-a)-a) / (R (radialWedgeSlope (radialWedgeOuter a R z))-a)) = z.1
    rw [hS,add_sub_cancel_left,mul_div_cancel_right₀ _ (sub_pos.mpr hR).ne']
  · exact hS

private theorem radialWedgeOuter_right {a : ℝ} {R : ℝ → ℝ} {z : Plane}
    (hx : 0 < z.1) (hR : a < R (radialWedgeSlope z)) :
    radialWedgeOuter a R (radialWedgeOuterInverse a R z) = z := by
  have hX : (radialWedgeOuter a R (radialWedgeOuterInverse a R z)).1 = z.1 := by
    change a + (z.1-a)/(R (radialWedgeSlope z)-a)*(R (radialWedgeSlope z)-a) = z.1
    rw [div_mul_cancel₀ _ (sub_pos.mpr hR).ne',add_sub_cancel]
  apply Prod.ext hX
  change (radialWedgeOuter a R (radialWedgeOuterInverse a R z)).1 *
    (2 * radialWedgeSlope z - 1) = z.2
  rw [hX]
  unfold radialWedgeSlope
  field_simp
  ring

/-- The explicit outer strip map and its rational inverse form a real
open chart. Every point of the outer strip, including all corners,
has smooth coordinates from both sides. -/
public theorem exists_radialWedgeOuter_chart {n : ℕ∞ω}
    {R : ℝ → ℝ} (hR : ContDiff ℝ n R) (a : ℝ) :
    ∃ e : OpenPartialHomeomorph Plane Plane,
      e.source = {z | a < R z.2 ∧ 0 < (radialWedgeOuter a R z).1} ∧
      e.target = {z | 0 < z.1 ∧ a < R (radialWedgeSlope z)} ∧
      (⇑e : Plane → Plane) = radialWedgeOuter a R ∧
      (⇑e.symm : Plane → Plane) = radialWedgeOuterInverse a R ∧
      ContDiffOn ℝ n e e.source ∧ ContDiffOn ℝ n e.symm e.target := by
  let U := {z : Plane | a < R z.2 ∧ 0 < (radialWedgeOuter a R z).1}
  let V := {z : Plane | 0 < z.1 ∧ a < R (radialWedgeSlope z)}
  let V₀ := {z : Plane | 0 < z.1}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const (hR.continuous.comp continuous_snd)).inter
      (isOpen_lt continuous_const (continuous_fst.comp (radialWedgeOuter_contDiff hR a).continuous))
  have hV₀ : IsOpen V₀ := isOpen_lt continuous_const continuous_fst
  have hV₀' : ContinuousOn (fun z : Plane ↦ R (radialWedgeSlope z)) V₀ :=
    hR.continuous.comp_continuousOn (radialWedgeSlope_contDiffOn n).continuousOn
  have hV : IsOpen V := hV₀'.isOpen_inter_preimage hV₀ isOpen_Ioi
  have hInvR : ContDiffOn ℝ n (fun z : Plane ↦ R (radialWedgeSlope z)) V :=
    hR.comp_contDiffOn ((radialWedgeSlope_contDiffOn n).mono (fun z hz ↦ hz.1))
  have hInv : ContDiffOn ℝ n (radialWedgeOuterInverse a R) V := by
    refine ((contDiff_fst.contDiffOn.sub contDiffOn_const).div
      (hInvR.sub contDiffOn_const) ?_).prodMk
      ((radialWedgeSlope_contDiffOn n).mono (fun z hz ↦ hz.1))
    exact fun z hz ↦ (sub_pos.mpr hz.2).ne'
  let e : OpenPartialHomeomorph Plane Plane :=
    { toFun := radialWedgeOuter a R
      invFun := radialWedgeOuterInverse a R
      source := U
      target := V
      map_source' := by
        intro z hz
        exact ⟨hz.2, by rw [radialWedgeSlope_outer hz.2.ne']; exact hz.1⟩
      map_target' := by
        intro z hz
        refine ⟨hz.2,?_⟩
        rw [radialWedgeOuter_right hz.1 hz.2]
        exact hz.1
      left_inv' := fun _ hz ↦ radialWedgeOuterInverse_left hz.1 hz.2
      right_inv' := fun _ hz ↦ radialWedgeOuter_right hz.1 hz.2
      continuousOn_toFun := (radialWedgeOuter_contDiff hR a).continuous.continuousOn
      continuousOn_invFun := hInv.continuousOn
      open_source := hU
      open_target := hV }
  exact ⟨e,rfl,rfl,rfl,rfl,(radialWedgeOuter_contDiff hR a).contDiffOn,hInv⟩


/-- The straight central triangle. Its two rays start at the center
and its outer base is the segment on `x = a`. -/
@[expose] public def radialWedgeCenter (a : ℝ) (z : Plane) : Plane :=
  (a*(z.1+z.2),a*(z.2-z.1))

/-- Rotation by a half turn around the center of the parameter square. -/
@[expose] public def radialWedgeFlip (z : Plane) : Plane :=
  (1-z.1,1-z.2)

/-- The outer triangle containing the outer radial graph. -/
@[expose] public def radialWedgeOuterUpper (a : ℝ) (R : ℝ → ℝ) (z : Plane) : Plane :=
  radialWedgeOuter a R (radialWedgeFlip z)

/-- The actual closed radial wedge of the graph. The center is added
separately because slope coordinates are only used where `x > 0`. -/
@[expose] public def radialWedgeFace (R : ℝ → ℝ) : Set Plane :=
  {(0,0)} ∪ {z | 0 < z.1 ∧ radialWedgeSlope z ∈ Icc 0 1 ∧ z.1 ≤ R (radialWedgeSlope z)}

private theorem mem_triangle_iff {z : Plane} :
    z ∈ standardCoordinateTriangle ↔ 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1+z.2 ≤ 1 := by
  change (0 ≤ z.1 ∧ z.1 ≤ 1) ∧ (0 ≤ z.2 ∧ z.2 ≤ 1-z.1) ↔ _
  constructor
  · rintro ⟨⟨h₁,_⟩,h₂,h₃⟩
    exact ⟨h₁,h₂,by linarith⟩
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨⟨h₁,by linarith⟩,h₂,by linarith⟩

private def radialWedgeSquare : Set Plane := Icc 0 1 ×ˢ Icc 0 1

private theorem triangle_subset_wedgeSquare :
    standardCoordinateTriangle ⊆ radialWedgeSquare := by
  intro z hz
  rcases mem_triangle_iff.mp hz with ⟨h₁,h₂,h₃⟩
  exact ⟨⟨h₁,by linarith⟩,h₂,by linarith⟩

private theorem radialWedgeFlip_flip (z : Plane) : radialWedgeFlip (radialWedgeFlip z) = z := by
  apply Prod.ext <;> simp [radialWedgeFlip]

private theorem radialWedgeFlip_injective : Injective radialWedgeFlip :=
  (show LeftInverse radialWedgeFlip radialWedgeFlip from radialWedgeFlip_flip).injective

private theorem radialWedgeFlip_square {z : Plane} (hz : z ∈ radialWedgeSquare) :
    radialWedgeFlip z ∈ radialWedgeSquare :=
  ⟨⟨sub_nonneg.mpr hz.1.2,sub_le_self _ hz.1.1⟩,
   sub_nonneg.mpr hz.2.2,sub_le_self _ hz.2.1⟩

private theorem radialWedgeSquare_eq_two_triangles :
    radialWedgeSquare = standardCoordinateTriangle ∪ radialWedgeFlip '' standardCoordinateTriangle := by
  apply Subset.antisymm
  · intro z hz
    by_cases h : z.1+z.2 ≤ 1
    · exact Or.inl (mem_triangle_iff.mpr ⟨hz.1.1,hz.2.1,h⟩)
    · apply Or.inr
      refine ⟨radialWedgeFlip z,mem_triangle_iff.mpr ⟨sub_nonneg.mpr hz.1.2,
        sub_nonneg.mpr hz.2.2,?_⟩,radialWedgeFlip_flip z⟩
      change (1-z.1)+(1-z.2) ≤ 1
      linarith
  · rintro z (hz | ⟨w,hw,rfl⟩)
    · exact triangle_subset_wedgeSquare hz
    · exact radialWedgeFlip_square (triangle_subset_wedgeSquare hw)

private theorem radialWedgeCenter_image {a : ℝ} (ha : 0 < a) :
    radialWedgeCenter a '' standardCoordinateTriangle =
      {z | 0 ≤ z.1 ∧ z.1 ≤ a ∧ -z.1 ≤ z.2 ∧ z.2 ≤ z.1} := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    rcases mem_triangle_iff.mp hw with ⟨hu,hv,huv⟩
    change 0 ≤ a*(w.1+w.2) ∧ a*(w.1+w.2) ≤ a ∧
      -(a*(w.1+w.2)) ≤ a*(w.2-w.1) ∧ a*(w.2-w.1) ≤ a*(w.1+w.2)
    refine ⟨mul_nonneg ha.le (add_nonneg hu hv),?_,?_,?_⟩
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left huv ha.le
    · rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (by linarith) ha.le
    · exact mul_le_mul_of_nonneg_left (by linarith) ha.le
  · intro hz
    rcases hz with ⟨hx,hxa,h₁,h₂⟩
    have hden : 0 < 2*a := by positivity
    let w : Plane := ((z.1-z.2)/(2*a),(z.1+z.2)/(2*a))
    refine ⟨w,mem_triangle_iff.mpr ⟨div_nonneg (by linarith) hden.le,
      div_nonneg (by linarith) hden.le,?_⟩,?_⟩
    · change (z.1-z.2)/(2*a)+(z.1+z.2)/(2*a) ≤ 1
      rw [← add_div]
      apply (div_le_iff₀ hden).mpr
      linarith
    · apply Prod.ext
      · change a*((z.1-z.2)/(2*a)+(z.1+z.2)/(2*a)) = z.1
        field_simp
        ring
      · change a*((z.1+z.2)/(2*a)-(z.1-z.2)/(2*a)) = z.2
        field_simp
        ring

private theorem radialWedgeOuter_square_in_source {a : ℝ} {R : ℝ → ℝ} (ha : 0 < a)
    (hR : ∀ t ∈ Icc (0 : ℝ) 1, a < R t) {z : Plane} (hz : z ∈ radialWedgeSquare) :
    a < R z.2 ∧ 0 < (radialWedgeOuter a R z).1 := by
  refine ⟨hR z.2 hz.2,?_⟩
  exact add_pos_of_pos_of_nonneg ha (mul_nonneg hz.1.1 (sub_pos.mpr (hR z.2 hz.2)).le)

private theorem radialWedgeOuter_square_image {a : ℝ} {R : ℝ → ℝ} (ha : 0 < a)
    (hR : ∀ t ∈ Icc (0 : ℝ) 1, a < R t) :
    radialWedgeOuter a R '' radialWedgeSquare =
      {z | a ≤ z.1 ∧ radialWedgeSlope z ∈ Icc 0 1 ∧ z.1 ≤ R (radialWedgeSlope z)} := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    have hreg := radialWedgeOuter_square_in_source ha hR hw
    have hwS := radialWedgeSlope_outer (a := a) (R := R) hreg.2.ne'
    refine ⟨le_add_of_nonneg_right (mul_nonneg hw.1.1 (sub_pos.mpr hreg.1).le),
      hwS.symm ▸ hw.2,?_⟩
    rw [hwS]
    have h := mul_le_mul_of_nonneg_right hw.1.2 (sub_pos.mpr hreg.1).le
    change a + w.1*(R w.2-a) ≤ R w.2
    linarith
  · rintro ⟨hx,hs,hX⟩
    have hreg := sub_pos.mpr (hR _ hs)
    refine ⟨radialWedgeOuterInverse a R z,⟨⟨div_nonneg (sub_nonneg.mpr hx) hreg.le,?_⟩,hs⟩,
      radialWedgeOuter_right (ha.trans_le hx) (hR _ hs)⟩
    exact (div_le_iff₀ hreg).mpr (by linarith)

private theorem radialWedgeSlope_mem_iff {z : Plane} (hz : 0 < z.1) :
    radialWedgeSlope z ∈ Icc 0 1 ↔ -z.1 ≤ z.2 ∧ z.2 ≤ z.1 := by
  change 0 ≤ (z.2/z.1+1)/2 ∧ (z.2/z.1+1)/2 ≤ 1 ↔ _
  constructor
  · rintro ⟨h₁,h₂⟩
    rw [le_div_iff₀ (by norm_num),zero_mul] at h₁
    rw [div_le_iff₀ (by norm_num),one_mul] at h₂
    have hL : (-1 : ℝ) ≤ z.2/z.1 := by linarith
    have hU : z.2/z.1 ≤ (1 : ℝ) := by linarith
    exact ⟨by simpa only [neg_one_mul] using (le_div_iff₀ hz).mp hL,
      by simpa only [one_mul] using (div_le_iff₀ hz).mp hU⟩
  · rintro ⟨h₁,h₂⟩
    have hL := (le_div_iff₀ hz).mpr (by simpa only [neg_one_mul] using h₁ : (-1 : ℝ)*z.1 ≤ z.2)
    have hU := (div_le_iff₀ hz).mpr (by simpa only [one_mul] using h₂ : z.2 ≤ (1 : ℝ)*z.1)
    constructor <;> linarith

/-- The three actual images cover the radial wedge exactly. In
particular, no parameter chart collapses an edge to the center. -/
public theorem radialWedgeFace_eq_three_triangles {a : ℝ} {R : ℝ → ℝ} (ha : 0 < a)
    (hR : ∀ t ∈ Icc (0 : ℝ) 1, a < R t) :
    radialWedgeFace R = (radialWedgeCenter a '' standardCoordinateTriangle) ∪
      (radialWedgeOuter a R '' standardCoordinateTriangle) ∪
      (radialWedgeOuterUpper a R '' standardCoordinateTriangle) := by
  have hOuter : radialWedgeOuter a R '' radialWedgeSquare =
      (radialWedgeOuter a R '' standardCoordinateTriangle) ∪
      (radialWedgeOuterUpper a R '' standardCoordinateTriangle) := by
    rw [radialWedgeSquare_eq_two_triangles,image_union,image_image]
    rfl
  rw [union_assoc,← hOuter,radialWedgeOuter_square_image ha hR,radialWedgeCenter_image ha]
  ext z
  constructor
  · rintro (hz | ⟨hx,hs,hX⟩)
    · obtain rfl := mem_singleton_iff.mp hz
      exact Or.inl ⟨le_rfl,ha.le,by simp,le_rfl⟩
    · by_cases hxa : z.1 ≤ a
      · exact Or.inl ⟨hx.le,hxa,(radialWedgeSlope_mem_iff hx).mp hs⟩
      · exact Or.inr ⟨(lt_of_not_ge hxa).le,hs,hX⟩
  · rintro (⟨hx,hxa,h₁,h₂⟩ | ⟨hx,hs,hX⟩)
    · rcases hx.eq_or_lt with hx | hx
      · apply Or.inl
        apply mem_singleton_iff.mpr
        exact Prod.ext hx.symm (by linarith)
      · have hs := (radialWedgeSlope_mem_iff hx).mpr ⟨h₁,h₂⟩
        exact Or.inr ⟨hx,hs,hxa.trans (hR _ hs).le⟩
    · exact Or.inr ⟨ha.trans_le hx,hs,hX⟩


private theorem radialWedgeCenter_leftInverse {a : ℝ} (ha : 0 < a) :
    LeftInverse (fun z : Plane ↦ ((z.1-z.2)/(2*a),(z.1+z.2)/(2*a))) (radialWedgeCenter a) := by
  intro z
  apply Prod.ext
  · change (a*(z.1+z.2)-a*(z.2-z.1))/(2*a) = z.1
    apply (div_eq_iff (by positivity : 0 < 2*a).ne').mpr
    ring
  · change (a*(z.1+z.2)+a*(z.2-z.1))/(2*a) = z.2
    apply (div_eq_iff (by positivity : 0 < 2*a).ne').mpr
    ring

private theorem injective_fderiv_of_local_left_inverse {f g : Plane → Plane} {z : Plane}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g (f z))
    (hLeft : (g ∘ f) =ᶠ[𝓝 z] id) : Injective (fderiv ℝ f z) := by
  have hD := (hg.hasFDerivAt.comp z hf.hasFDerivAt).congr_of_eventuallyEq hLeft.symm
  have hId := hD.unique (hasFDerivAt_id z)
  intro u v huv
  have hh := congrArg (fun w : Plane →L[ℝ] Plane ↦ w u) hId
  have hh' := congrArg (fun w : Plane →L[ℝ] Plane ↦ w v) hId
  change fderiv ℝ g (f z) (fderiv ℝ f z u) = u at hh
  change fderiv ℝ g (f z) (fderiv ℝ f z v) = v at hh'
  rw [huv,hh'] at hh
  exact hh.symm

private theorem radialWedgeOuter_injOn_square {a : ℝ} {R : ℝ → ℝ}
    (ha : 0 < a) (hR : ∀ t ∈ Icc (0 : ℝ) 1, a < R t) :
    InjOn (radialWedgeOuter a R) radialWedgeSquare := by
  intro z hz w hw he
  have hzr := radialWedgeOuter_square_in_source ha hR hz
  have hwr := radialWedgeOuter_square_in_source ha hR hw
  have hEq := congrArg (radialWedgeOuterInverse a R) he
  rw [radialWedgeOuterInverse_left hzr.1 hzr.2,radialWedgeOuterInverse_left hwr.1 hwr.2] at hEq
  exact hEq

/-- The three explicit parametrizations extend smoothly past all
vertices, are closed embeddings on the standard triangle, and have
injective differentials everywhere on it. -/
public theorem radialWedgeTriangle_charts {n : ℕ∞ω} (hn : 1 ≤ n)
    {a : ℝ} {R : ℝ → ℝ} (ha : 0 < a) (hR : ContDiff ℝ n R)
    (hRad : ∀ t ∈ Icc (0 : ℝ) 1, a < R t) :
    ∀ f ∈ ({radialWedgeCenter a,radialWedgeOuter a R,radialWedgeOuterUpper a R} :
      Set (Plane → Plane)), ContDiff ℝ n f ∧
        IsClosedEmbedding (fun z : standardCoordinateTriangle ↦ f z.val) ∧
        ∀ z ∈ standardCoordinateTriangle, Injective (fderiv ℝ f z) := by
  have hn0 : n ≠ 0 := by
    intro h
    rw [h] at hn
    norm_num at hn
  have hC : ContDiff ℝ n (radialWedgeCenter a) := by unfold radialWedgeCenter; fun_prop
  have hO := radialWedgeOuter_contDiff hR a
  have hFlip : ContDiff ℝ n radialWedgeFlip := by unfold radialWedgeFlip; fun_prop
  have hU : ContDiff ℝ n (radialWedgeOuterUpper a R) := hO.comp hFlip
  have hCi := radialWedgeCenter_leftInverse ha
  have hOi := radialWedgeOuter_injOn_square ha hRad
  obtain ⟨e,hSource,_,hEF,hEG,hES,hET⟩ := exists_radialWedgeOuter_chart hR a
  have hOd (z : Plane) (hz : z ∈ radialWedgeSquare) :
      Injective (fderiv ℝ (radialWedgeOuter a R) z) := by
    have hze : z ∈ e.source := hSource.symm ▸ radialWedgeOuter_square_in_source ha hRad hz
    have hFD := (hES.contDiffAt (e.open_source.mem_nhds hze)).differentiableAt hn0
    have hGD := (hET.contDiffAt (e.open_target.mem_nhds (e.map_source hze))).differentiableAt hn0
    have hNear : ∀ᶠ w in 𝓝 z, w ∈ e.source := e.open_source.mem_nhds hze
    have hInv : (e.symm ∘ e) =ᶠ[𝓝 z] id := hNear.mono (fun _ hx ↦ e.left_inv hx)
    rw [← hEF]
    exact injective_fderiv_of_local_left_inverse hFD hGD hInv
  let : CompactSpace standardCoordinateTriangle :=
    isCompact_iff_compactSpace.mp isCompact_standardCoordinateTriangle
  have hEmbed (f : Plane → Plane) (hf : Continuous f)
      (hi : InjOn f standardCoordinateTriangle) :
      IsClosedEmbedding (fun z : standardCoordinateTriangle ↦ f z.val) :=
    (hf.comp continuous_subtype_val).isClosedEmbedding
      (fun x y h ↦ Subtype.ext (hi x.property y.property h))
  intro f hf
  rcases hf with (rfl | rfl | rfl)
  · refine ⟨hC,hEmbed _ hC.continuous hCi.injective.injOn,?_⟩
    intro z _
    have hG : DifferentiableAt ℝ
        (fun w : Plane ↦ ((w.1-w.2)/(2*a),(w.1+w.2)/(2*a))) (radialWedgeCenter a z) := by
      fun_prop
    exact injective_fderiv_of_local_left_inverse (hC.differentiable hn0 z) hG
      (Filter.Eventually.of_forall hCi)
  · exact ⟨hO,hEmbed _ hO.continuous (hOi.mono triangle_subset_wedgeSquare),
      fun _ hz ↦ hOd _ (triangle_subset_wedgeSquare hz)⟩
  · refine ⟨hU,hEmbed _ hU.continuous ?_,?_⟩
    · intro x hx y hy he
      exact radialWedgeFlip_injective (hOi (radialWedgeFlip_square (triangle_subset_wedgeSquare hx))
        (radialWedgeFlip_square (triangle_subset_wedgeSquare hy)) he)
    · intro z hz
      have hdF : Injective (fderiv ℝ radialWedgeFlip z) :=
        injective_fderiv_of_local_left_inverse (hFlip.differentiable hn0 z)
          (hFlip.differentiable hn0 _) (Filter.Eventually.of_forall radialWedgeFlip_flip)
      change Injective (fderiv ℝ (radialWedgeOuter a R ∘ radialWedgeFlip) z)
      rw [fderiv_comp z (hO.differentiable hn0 _) (hFlip.differentiable hn0 z)]
      exact (hOd _ (radialWedgeFlip_square (triangle_subset_wedgeSquare hz))).comp hdF

/-- The central base and the internal diagonal agree under reversed
boundary traversal. The remaining outer edge is the original
radial graph. These equations are in the same material coordinates. -/
public theorem radialWedgeTriangle_edge_parametrizations (a : ℝ) (R : ℝ → ℝ) (t : ℝ) :
    radialWedgeCenter a (1-t,t) = radialWedgeOuter a R (0,t) ∧
    radialWedgeOuter a R (1-t,t) = radialWedgeOuterUpper a R (t,1-t) ∧
    radialWedgeOuter a R (1,t) = (R t,R t * (2*t-1)) := by
  constructor
  · unfold radialWedgeCenter radialWedgeOuter
    apply Prod.ext <;> dsimp <;> ring
  · constructor
    · have h : radialWedgeFlip (t,1-t) = (1-t,t) := by simp [radialWedgeFlip]
      rw [radialWedgeOuterUpper,h]
    · unfold radialWedgeOuter
      apply Prod.ext <;> dsimp <;> ring


private theorem radialWedgeOuter_first_eq_cutoff {a : ℝ} {R : ℝ → ℝ}
    (hR : ∀ t ∈ Icc (0 : ℝ) 1, a < R t) {w : Plane} (hw : w ∈ radialWedgeSquare)
    (hx : (radialWedgeOuter a R w).1 ≤ a) : w.1 = 0 := by
  apply le_antisymm _ hw.1.1
  by_contra! hp
  have h := mul_pos hp (sub_pos.mpr (hR _ hw.2))
  change a+w.1*(R w.2-a) ≤ a at hx
  linarith

/-- The three closed material images meet exactly along their two
common edges and their one common vertex. In particular, the
decomposition covers the wedge without overlapping face interiors. -/
public theorem radialWedgeTriangle_intersections {a : ℝ} {R : ℝ → ℝ} (ha : 0 < a)
    (hR : ∀ t ∈ Icc (0 : ℝ) 1, a < R t) :
    let D := standardCoordinateTriangle
    let L := radialWedgeCenter a '' D
    let M := radialWedgeOuter a R '' D
    let U := radialWedgeOuterUpper a R '' D
    L ∩ M = (fun s : ℝ ↦ (a,a*(2*s-1))) '' Icc 0 1 ∧
    M ∩ U = (fun s : ℝ ↦ radialWedgeOuter a R (s,1-s)) '' Icc 0 1 ∧
    L ∩ U = {(a,a)} := by
  intro D L M U
  have hL (z : Plane) : z ∈ L ↔ 0 ≤ z.1 ∧ z.1 ≤ a ∧ -z.1 ≤ z.2 ∧ z.2 ≤ z.1 := by
    change z ∈ radialWedgeCenter a '' standardCoordinateTriangle ↔ _
    rw [radialWedgeCenter_image ha]
    rfl
  have hC (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : (a,a*(2*s-1)) ∈ L := by
    apply (hL _).mpr
    refine ⟨ha.le,le_rfl,?_,?_⟩
    · rw [← mul_neg_one]
      exact mul_le_mul_of_nonneg_left (by linarith [hs.1]) ha.le
    · have h : 2*s-1 ≤ 1 := by linarith [hs.2]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h ha.le
  refine ⟨?_,?_,?_⟩
  · ext z
    constructor
    · rintro ⟨hz,⟨w,hw,rfl⟩⟩
      have hwS := triangle_subset_wedgeSquare hw
      have h0 := radialWedgeOuter_first_eq_cutoff hR hwS ((hL _).mp hz).2.1
      refine ⟨w.2,hwS.2,?_⟩
      apply Prod.ext <;> simp [radialWedgeOuter,h0]
    · rintro ⟨s,hs,rfl⟩
      refine ⟨hC s hs,⟨(0,s),mem_triangle_iff.mpr ⟨le_rfl,hs.1,by simpa using hs.2⟩,?_⟩⟩
      simp [radialWedgeOuter]
  · ext z
    constructor
    · rintro ⟨⟨w,hw,rfl⟩,⟨v,hv,he⟩⟩
      have hwS := triangle_subset_wedgeSquare hw
      have hvS := radialWedgeFlip_square (triangle_subset_wedgeSquare hv)
      have hE : radialWedgeFlip v = w := radialWedgeOuter_injOn_square ha hR hvS hwS he
      have hsum : w.1+w.2 = 1 := by
        have hW := (mem_triangle_iff.mp hw).2.2
        have hV := (mem_triangle_iff.mp hv).2.2
        have hW' : (1-v.1)+(1-v.2) ≤ 1 := by
          rw [← hE] at hW
          exact hW
        have hsumV : v.1+v.2 = 1 := by linarith
        rw [← hE]
        change (1-v.1)+(1-v.2) = 1
        linarith
      refine ⟨w.1,hwS.1,congrArg (radialWedgeOuter a R) ?_⟩
      exact Prod.ext rfl (by linarith)
    · rintro ⟨s,hs,rfl⟩
      have hTri : (s,1-s) ∈ D := mem_triangle_iff.mpr ⟨hs.1,sub_nonneg.mpr hs.2,by linarith⟩
      have hTri' : (1-s,s) ∈ D := mem_triangle_iff.mpr ⟨sub_nonneg.mpr hs.2,hs.1,by linarith⟩
      refine ⟨⟨_,hTri,rfl⟩,⟨_,hTri',?_⟩⟩
      simpa only [sub_sub_cancel] using
        (radialWedgeTriangle_edge_parametrizations a R (1-s)).2.1.symm
  · ext z
    constructor
    · rintro ⟨hz,⟨v,hv,rfl⟩⟩
      have h0 := radialWedgeOuter_first_eq_cutoff hR
        (radialWedgeFlip_square (triangle_subset_wedgeSquare hv)) ((hL _).mp hz).2.1
      change 1-v.1 = 0 at h0
      have hv₁ : v.1 = 1 := by linarith
      have hv₂ : v.2 = 0 := by
        have hTri := mem_triangle_iff.mp hv
        linarith [hTri.2.1,hTri.2.2]
      have he : v = (1,0) := Prod.ext hv₁ hv₂
      apply mem_singleton_iff.mpr
      rw [he]
      norm_num [radialWedgeOuterUpper,radialWedgeFlip,radialWedgeOuter]
    · rintro rfl
      have hCenter := hC 1 (by simp)
      have hv : ((1,0) : Plane) ∈ D := mem_triangle_iff.mpr ⟨by norm_num,le_rfl,by norm_num⟩
      refine ⟨by norm_num at hCenter ⊢; exact hCenter,⟨_,hv,?_⟩⟩
      norm_num [radialWedgeOuterUpper,radialWedgeFlip,radialWedgeOuter]

end LeanGeometry.Ilmanen1995
