module

public import LeanGeometry.GMT.QValued.DLSBlowupGeneral
public import LeanGeometry.GMT.QValued.DLSBarycenter
import LeanGeometry.GMT.QValued.DLSSobolevSplitting
import LeanGeometry.GMT.QValued.DLSJoin
import LeanGeometry.GMT.QValued.MatchingTopology

/-! # Lipschitz selections on a pair of nonnegative configuration rays -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω : Opens (Source m)} {f g : Source m → Sym (Source n) Q}
  {a : Source m → Fin Q → Source n} {L : Source m → Fin Q → Source m →L[ℝ] Source n}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))

variable {x y : Source m} {r R α : ℝ}
local notation "X" => Source m
local notation "S" => sphere (0:X) 1
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "B" => ball x R
local notation "μB" => volume.restrict B

variable {K L : ℕ} {A B' : Sym (Source n) Q}
local notation "Y" => Source n
local notation "Z" => Sym Y Q
local notation "o" => Sym.replicate Q (0:Y)

private abbrev Labels (Q n : ℕ) := PiLp 2 (fun _ : Fin Q => Source n)

private def label (P : Z) : Labels Q n := WithLp.toLp 2 (sheets P)

private theorem label_dilate (P : Z) (t : ℝ) :
    forgetLabels (t • label P) = dilate t P := by
  apply Subtype.ext
  change (List.ofFn (fun i => t • sheets P i) : Multiset Y) = Multiset.map (t • ·) P.val
  rw [← ofFn_sheets P,List.ofFn_comp',Multiset.map_coe]

private theorem label_norm (P : Z) : ‖label P‖ = dist P o := by
  have he : unorderedTuple (sheets P) = P := Subtype.ext (ofFn_sheets _)
  have h := dls_matching_zero_sq (sheets P)
  rw [he] at h
  apply (sq_eq_sq₀ (norm_nonneg _) dist_nonneg).mp
  rw [PiLp.norm_sq_eq_of_L2]
  exact h.symm

theorem dls_dilate_dist_le (P : Z) (s t : ℝ) :
    dist (dilate s P) (dilate t P) ≤ dist s t * dist P o := by
  rw [← label_dilate,← label_dilate]
  refine (forgetLabels_lipschitz.dist_le_mul _ _).trans ?_
  rw [NNReal.coe_one,one_mul,dist_eq_norm,← sub_smul,norm_smul,label_norm,dist_eq_norm]

theorem dls_ray_norm (P : Z) {s : ℝ} (hs : 0 ≤ s) :
    dist (dilate s P) o = s * dist P o := by
  have h := dls_matchingDist_dilate s P o
  rw [dls_dilate_zero,abs_of_nonneg hs] at h
  exact h

/-- A radial projection coefficient. -/
@[expose] def dlsRayScale (A P : Z) : ℝ := dist P o / dist A o

theorem dlsRayScale_self (hA : A ≠ o) {s : ℝ} (hs : 0 ≤ s) :
    dlsRayScale A (dilate s A) = s := by
  rw [dlsRayScale,dls_ray_norm _ hs,mul_div_cancel_right₀ _ (dist_ne_zero.mpr hA)]

private theorem scale_lip (A : Z) : ∃ K : ℝ≥0, LipschitzWith K (dlsRayScale A) := by
  have h : LipschitzWith 1 (fun P : Z => dist P o) := by
    apply LipschitzWith.of_dist_le_mul
    intro P T
    rw [NNReal.coe_one,one_mul]
    exact dist_dist_dist_le_left _ _ _
  simp only [show dlsRayScale A = fun P => (dist P o) * (dist A o)⁻¹ from
    funext fun _ => div_eq_mul_inv _ _]
  exact ⟨_,(ContinuousLinearMap.toSpanSingleton ℝ (dist A o)⁻¹).lipschitzWith.comp h⟩

private def offRay (A P : Z) := dist P (dilate (dlsRayScale A P) A)

private theorem offRay_smul (A P : Z) {s : ℝ} (hs : 0 ≤ s) :
    offRay A (dilate s P) = s * offRay A P := by
  rw [offRay,dlsRayScale,dls_ray_norm _ hs,mul_div_assoc,← dilate_mul]
  have h := dls_matchingDist_dilate s P (dilate (dlsRayScale A P) A)
  rw [abs_of_nonneg hs] at h
  exact h

private theorem offRay_lip (A : Z) : ∃ K : ℝ≥0, LipschitzWith K (offRay A) := by
  obtain ⟨K,hK⟩ := scale_lip A
  have h : LipschitzWith 1 (id : Z → Z) := LipschitzWith.id
  have h' := forgetLabels_lipschitz.comp
    ((ContinuousLinearMap.toSpanSingleton ℝ (label A)).lipschitzWith.comp hK)
  exact ⟨_,by simpa only [Function.comp_def,Function.uncurry_apply_pair,id_eq,
    ContinuousLinearMap.toSpanSingleton_apply,label_dilate,offRay] using!
      LipschitzWith.dist.comp (h.prodMk h')⟩

/-- Arbitrary prescribed selections on the two rays extend to a Lipschitz
map of configuration spaces, provided the rays are distinct. -/
theorem dls_two_ray_extension (hA : A ≠ o) (B' : Z) (C D : Sym Y K) :
    ∃ (G : Z → Sym Y K) (L : ℝ≥0), LipschitzWith L G ∧
      (∀ t : ℝ, 0 ≤ t → G (dilate t A) = dilate t C) ∧
      (B' ≠ dilate (dlsRayScale A B') A →
        ∀ t : ℝ, 0 ≤ t → G (dilate t B') = dilate t D) := by
  let u (P : Z) := offRay A P / offRay A B'
  let v (P : Z) := dlsRayScale A P - u P * dlsRayScale A B'
  obtain ⟨_,hl⟩ := offRay_lip A
  obtain ⟨_,hk⟩ := scale_lip A
  have hu : ∃ L : ℝ≥0, LipschitzWith L u := by
    simp only [u,div_eq_mul_inv]
    exact ⟨_,(ContinuousLinearMap.toSpanSingleton ℝ (offRay A B')⁻¹).lipschitzWith.comp hl⟩
  obtain ⟨_,hu⟩ := hu
  have hv := hk.sub ((ContinuousLinearMap.toSpanSingleton ℝ (dlsRayScale A B')).lipschitzWith.comp hu)
  let G (P : Z) := forgetLabels (v P • label C + u P • label D)
  refine ⟨G,_,forgetLabels_lipschitz.comp
    (((ContinuousLinearMap.toSpanSingleton ℝ (label C)).lipschitzWith.comp hv).add
      ((ContinuousLinearMap.toSpanSingleton ℝ (label D)).lipschitzWith.comp hu)),?_,?_⟩
  · intro t ht
    have h : u (dilate t A) = 0 := by
      unfold u
      rw [offRay,dlsRayScale_self hA ht,dist_self,zero_div]
    simp only [G,v,h,dlsRayScale_self hA ht,zero_mul,sub_zero,zero_smul,add_zero,label_dilate]
  intro hB t ht
  have h : u (dilate t B') = t := by
    unfold u
    rw [offRay_smul _ _ ht,mul_div_cancel_right₀ _ (show offRay A B' ≠ 0 from dist_ne_zero.mpr hB)]
  have h' : v (dilate t B') = 0 := by
    unfold v
    rw [h,dlsRayScale,dlsRayScale,dls_ray_norm _ ht,mul_div_assoc,sub_self]
  simp only [G,h',h,zero_smul,zero_add,label_dilate]

end LeanGeometry.QValued
