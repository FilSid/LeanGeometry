module

public import LeanGeometry.Ilmanen1995.GraphInwardTrack
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A varying transverse direction gives a local graph product -/

namespace LeanGeometry.Ilmanen1995

open Set Function Filter Topology Metric
open scoped NNReal

private theorem exists_slope_margin {L x : ℝ} (hx : L*x < 1) :
    ∃ C : ℝ, x < C ∧ L*C < 1 := by
  have hO : IsOpen {c : ℝ | L*c<1} :=
    isOpen_lt (continuous_const.mul continuous_id) continuous_const
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hx)
  let C := x+r/2
  have hC : C ∈ ball x r := by
    change |x+r/2-x| < r
    rw [show x+r/2-x = r/2 by ring, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  exact ⟨C,lt_add_of_pos_right _ (half_pos hr),hB hC⟩

/-- A graph displacement along ( (b(x)c(x), b(x))) is an actual local
product around the zero section if the direction is strictly transverse
to the graph's Lipschitz cone. Here (c) is the horizontal-to-vertical
slope of the displacement, and (b) is its positive vertical component.
The proof uses the actual target height as the second coordinate before
applying a small Lipschitz perturbation. -/
public theorem exists_isOpenEmbedding_graphInwardTrack_of_strict_slope
    {S : Set ℝ} (hS : IsOpen S) {x₀ : ℝ} (hx₀ : x₀ ∈ S)
    {φ b c : ℝ → ℝ} {L K : ℝ≥0} (hφ : LipschitzOnWith L φ S)
    (hb : ContinuousOn b S) (hc : LipschitzOnWith K c S)
    (hb₀ : 0 < b x₀) (hSlope : (L : ℝ)*|c x₀| < 1) :
    ∃ W : Set (ℝ × ℝ), IsOpen W ∧ (x₀,0) ∈ W ∧
      IsOpenEmbedding (fun z : W ↦ graphInwardTrack φ (fun x ↦ b x*c x) b z.val) := by
  obtain ⟨C,hC,hLC⟩ := exists_slope_margin hSlope
  have hC₀ : 0 < C := (abs_nonneg _).trans_lt hC
  have hMarginOpen : IsOpen {e : ℝ | (L : ℝ)*C+e*(C+(K : ℝ))<1} :=
    isOpen_lt (continuous_const.add (continuous_id.mul continuous_const)) continuous_const
  have h0 : (0 : ℝ) ∈ {e : ℝ | (L : ℝ)*C+e*(C+(K : ℝ))<1} := by simpa using hLC
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp (hMarginOpen.mem_nhds h0)
  let ε := r/2
  have hε : 0 < ε := half_pos hr
  have hεB : ε ∈ ball (0 : ℝ) r := by
    rw [mem_ball,Real.dist_0_eq_abs,abs_of_pos hε]
    exact half_lt_self hr
  have hSmall : (L : ℝ)*C+ε*(C+(K : ℝ))<1 := hB hεB
  let κ : ℝ≥0 := ⟨(L : ℝ)*C+ε*(C+(K : ℝ)),
    add_nonneg (mul_nonneg L.coe_nonneg hC₀.le)
      (mul_nonneg hε.le (add_nonneg hC₀.le K.coe_nonneg))⟩
  have hκ : κ < 1 := hSmall
  let S' := S ∩ (fun x ↦ |c x|) ⁻¹' Iio C ∩ b ⁻¹' Ioi 0
  have hS' : IsOpen S' := by
    apply (hb.mono inter_subset_left).isOpen_inter_preimage ?_ isOpen_Ioi
    exact hc.continuousOn.abs.isOpen_inter_preimage hS isOpen_Iio
  have hS'S : S' ⊆ S := fun _ hx ↦ hx.1.1
  have hx₀' : x₀ ∈ S' := ⟨⟨hx₀,hC⟩,hb₀⟩
  let D : Set (ℝ × ℝ) := {z | z.1 ∈ S' ∧ |ε*z.2-φ z.1| < ε}
  have hDOpen : IsOpen D := by
    have hφC : ContinuousOn (fun z : ℝ × ℝ ↦ φ z.1) (Prod.fst ⁻¹' S') :=
      (hφ.continuousOn.mono hS'S).comp continuous_fst.continuousOn (fun _ hx ↦ hx)
    exact (((continuous_const.mul continuous_snd).continuousOn.sub hφC).abs
      ).isOpen_inter_preimage (hS'.preimage continuous_fst) isOpen_Iio
  let Dlt (z : ℝ × ℝ) := ε*z.2-φ z.1
  let δ (z : ℝ × ℝ) : ℝ × ℝ := (Dlt z*c z.1,0)
  have hLip : LipschitzOnWith κ δ D := by
    apply LipschitzOnWith.of_dist_le_mul
    intro z hz w hw
    have hzS : z.1 ∈ S' := hz.1
    have hwS : w.1 ∈ S' := hw.1
    have hx : |z.1-w.1| ≤ dist z w := by
      rw [← Real.dist_eq,Prod.dist_eq]
      exact le_max_left _ _
    have hy : |z.2-w.2| ≤ dist z w := by
      rw [← Real.dist_eq,Prod.dist_eq]
      exact le_max_right _ _
    have hΔ : |Dlt z-Dlt w| ≤ (ε+(L : ℝ))*dist z w := by
      have hφd := hφ.dist_le_mul z.1 (hS'S hzS) w.1 (hS'S hwS)
      rw [Real.dist_eq,Real.dist_eq] at hφd
      have he : Dlt z-Dlt w = ε*(z.2-w.2)-(φ z.1-φ w.1) := by dsimp [Dlt]; ring
      rw [he]
      calc
        |ε*(z.2-w.2)-(φ z.1-φ w.1)| ≤ |ε*(z.2-w.2)|+|φ z.1-φ w.1| := abs_sub _ _
        _ ≤ ε*dist z w + (L : ℝ)*dist z w := by
          rw [abs_mul,abs_of_pos hε]
          exact add_le_add (mul_le_mul_of_nonneg_left hy hε.le)
            (hφd.trans (mul_le_mul_of_nonneg_left hx L.coe_nonneg))
        _ = _ := by ring
    have hcΔ : |c z.1-c w.1| ≤ (K : ℝ)*dist z w := by
      have h := hc.dist_le_mul z.1 (hS'S hzS) w.1 (hS'S hwS)
      rw [Real.dist_eq,Real.dist_eq] at h
      exact h.trans (mul_le_mul_of_nonneg_left hx K.coe_nonneg)
    have he : Dlt z*c z.1-Dlt w*c w.1 =
        Dlt z*(c z.1-c w.1)+(Dlt z-Dlt w)*c w.1 := by ring
    rw [Prod.dist_eq]
    apply max_le
    · change dist (Dlt z*c z.1) (Dlt w*c w.1) ≤ _
      rw [Real.dist_eq,he]
      calc
        _ ≤ |Dlt z*(c z.1-c w.1)|+|(Dlt z-Dlt w)*c w.1| := abs_add_le _ _
        _ ≤ ε*((K : ℝ)*dist z w) + (ε+(L : ℝ))*dist z w*C := by
          rw [abs_mul,abs_mul]
          exact add_le_add (mul_le_mul (le_of_lt hz.2) hcΔ (abs_nonneg _) hε.le)
            (mul_le_mul hΔ (le_of_lt hwS.1.2) (abs_nonneg _)
              (mul_nonneg (add_nonneg hε.le L.coe_nonneg) dist_nonneg))
        _ = _ := by change _ = ((L : ℝ)*C+ε*(C+(K : ℝ)))*dist z w; ring
    · change dist (0 : ℝ) 0 ≤ _
      rw [dist_self]
      exact mul_nonneg κ.coe_nonneg dist_nonneg
  have hOpenMid := isOpenEmbedding_add_of_lipschitzOn_lt_one (E := ℝ × ℝ) hDOpen hκ hLip
  let pre (z : ℝ × ℝ) : ℝ × ℝ := (z.1,(φ z.1+z.2*b z.1)/ε)
  let post (z : ℝ × ℝ) : ℝ × ℝ := (z.1,(ε*z.2-φ z.1)/b z.1)
  let W := Prod.fst ⁻¹' S' ∩ pre ⁻¹' D
  have hPreC : ContinuousOn pre (Prod.fst ⁻¹' S') := by
    apply continuous_fst.continuousOn.prodMk
    have hφ' := (hφ.continuousOn.mono hS'S).comp continuous_fst.continuousOn
      (show MapsTo Prod.fst (Prod.fst ⁻¹' S' : Set (ℝ × ℝ)) S' from fun _ h ↦ h)
    have hb' := (hb.mono hS'S).comp continuous_fst.continuousOn
      (show MapsTo Prod.fst (Prod.fst ⁻¹' S' : Set (ℝ × ℝ)) S' from fun _ h ↦ h)
    exact (hφ'.add (continuous_snd.continuousOn.mul hb')).div_const ε
  have hW : IsOpen W := hPreC.isOpen_inter_preimage (hS'.preimage continuous_fst) hDOpen
  have hPrePost (z : D) : pre (post z.val) = z.val := by
    apply Prod.ext
    · rfl
    have hbn : b z.val.1 ≠ 0 := (show 0 < b z.val.1 from z.property.1.2).ne'
    change (φ z.val.1 + (ε*z.val.2-φ z.val.1)/b z.val.1*b z.val.1)/ε = z.val.2
    field_simp
    ring
  have hPostPre (z : W) : post (pre z.val) = z.val := by
    apply Prod.ext
    · rfl
    have hbn : b z.val.1 ≠ 0 := (show 0 < b z.val.1 from z.property.1.2).ne'
    change (ε*((φ z.val.1+z.val.2*b z.val.1)/ε)-φ z.val.1)/b z.val.1 = z.val.2
    field_simp
    ring
  let F : W ≃ₜ D :=
    { toFun := fun z ↦ ⟨pre z.val,z.property.2⟩
      invFun := fun z ↦ ⟨post z.val, z.property.1, by change pre (post z.val) ∈ D; rw [hPrePost z]; exact z.property⟩
      left_inv := fun z ↦ Subtype.ext (hPostPre z)
      right_inv := fun z ↦ Subtype.ext (hPrePost z)
      continuous_toFun := (hPreC.mono inter_subset_left).domRestrict.subtype_mk _
      continuous_invFun := by
        have hφ' := hφ.continuousOn.comp_continuous
          (continuous_fst.comp (continuous_subtype_val : Continuous (Subtype.val : D → _)))
          (fun z ↦ hS'S z.property.1)
        have hb' := hb.comp_continuous
          (continuous_fst.comp (continuous_subtype_val : Continuous (Subtype.val : D → _)))
          (fun z ↦ hS'S z.property.1)
        exact ((continuous_fst.comp continuous_subtype_val).prodMk
          (((continuous_const.mul (continuous_snd.comp continuous_subtype_val)).sub hφ'
            ).div hb' (fun z ↦ (show 0 < b z.val.1 from z.property.1.2).ne'))).subtype_mk _ }
  let scale : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toFun := fun z ↦ (z.1,ε*z.2)
      invFun := fun z ↦ (z.1,z.2/ε)
      left_inv := by
        intro z
        exact Prod.ext rfl (mul_div_cancel_left₀ _ hε.ne')
      right_inv := by
        intro z
        exact Prod.ext rfl (mul_div_cancel₀ _ hε.ne')
      continuous_toFun := continuous_fst.prodMk (continuous_const.mul continuous_snd)
      continuous_invFun := continuous_fst.prodMk (continuous_snd.div_const ε) }
  refine ⟨W,hW,⟨hx₀',hx₀',?_⟩,?_⟩
  · change |ε*((φ x₀+0*b x₀)/ε)-φ x₀|<ε
    rw [zero_mul,add_zero,mul_div_cancel₀ _ hε.ne',sub_self,abs_zero]
    exact hε
  · have hComp := scale.isOpenEmbedding.comp (hOpenMid.comp F.isOpenEmbedding)
    convert hComp using 1
    funext z
    apply Prod.ext
    · change z.val.1+z.val.2*(b z.val.1*c z.val.1) =
        z.val.1+(ε*((φ z.val.1+z.val.2*b z.val.1)/ε)-φ z.val.1)*c z.val.1
      field_simp
      ring
    · change φ z.val.1 + z.val.2*b z.val.1 = ε*((φ z.val.1+z.val.2*b z.val.1)/ε+0)
      rw [add_zero,mul_div_cancel₀ _ hε.ne']

end LeanGeometry.Ilmanen1995
