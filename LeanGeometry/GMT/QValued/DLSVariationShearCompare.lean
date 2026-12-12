module

public import LeanGeometry.GMT.QValued.DLSVariationPullback
public import LeanGeometry.GMT.QValued.DLSVariationShearInverse

/-! # Inner comparison by a change of variables in an inverse shear -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TauCeti TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω : Opens (Source m)} {f g : Source m → Sym (Source n) Q}
  {a : Source m → Fin Q → Source n} {L : Source m → Fin Q → Source m →L[ℝ] Source n}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))

/-- A rank-one variation deforms only one direction. The pullback by
its inverse makes the transformed integral depend on the labels and their
derivatives at the original points. -/
theorem dls_shear_compare (hb : IsBounded (Ω : Set (Source m)))
    (hmin : IsDirMinimizing Ω f)
    (hd : ∀ᵐ x ∂μΩ, HasApproxQFDerivAt f (a x) (L x) x)
    {ρ : Source m → ℝ} (hρ : ContDiff ℝ 1 ρ)
    {S : Set (Source m)} (hs : IsCompact S) (hsΩ : S ⊆ (Ω : Set (Source m)))
    (hvan : ∀ x ∉ S, ρ x = 0)
    {w : Source m} (hw : ‖w‖ = 1) {K : ℝ≥0} (hK : LipschitzWith K ρ)
    {t : ℝ} (ht : |t| * K < 1/2) :
    let J := fun y => 1 + t * fderiv ℝ ρ y w
    let E := fun y => J y * dlsSheetEnergy (fun i => (L y i).comp
      (dlsShear (-t / J y) (fderiv ℝ ρ y) w))
    Integrable E μΩ ∧ ((∫ y, dlsSheetEnergy (L y) ∂μΩ) ≤ ∫ y, E y ∂μΩ) ∧
      ∀ y, 1/2 ≤ J y := by
  obtain ⟨Φ,hΦ,hc,hc',hdΦ,hJ,hA,hB,hδ⟩ := dls_shear_diffeomorphism hρ hK hw ht
  have he (y : Source m) (hy : y ∉ S) : Φ y = y := by simp [hΦ,hvan y hy]
  have he' (y : Source m) (hy : y ∉ S) : Φ.symm y = y := Φ.symm_apply_eq.mpr (he y hy).symm
  have hm : MapsTo Φ.symm (Ω : Set (Source m)) Ω := by
    intro y hy
    by_contra hh
    have H := he (Φ.symm y) (mt (@hsΩ _) hh)
    rw [Φ.apply_symm_apply] at H
    exact hh (H ▸ hy)
  have him : Φ '' (Ω : Set (Source m)) = (Ω : Set (Source m)) := by
    apply Subset.antisymm
    · rintro _ ⟨y,hy,rfl⟩
      by_contra hh
      have H := he' (Φ y) (mt (@hsΩ _) hh)
      rw [Φ.symm_apply_apply] at H
      exact hh (H ▸ hy)
    exact fun y hy => ⟨Φ.symm y,hm hy,Φ.apply_symm_apply y⟩
  obtain ⟨hg,hq⟩ := hmin.choose_spec.1.1.dls_pullback hb (hc'.differentiable one_ne_zero)
    Φ.symm.injective hm (by norm_num : (0:ℝ) ≤ 2) (fun y _ => hB y)
    (by norm_num : (0:ℝ) < 1/2) (fun y _ => hδ y)
  let M (y : Source m) (i : Fin Q) := (L (Φ.symm y) i).comp (fderiv ℝ Φ.symm y)
  have hd' : ∀ᵐ y ∂μΩ, HasApproxQFDerivAt (f ∘ Φ.symm) (a (Φ.symm y)) (M y) y := by
    filter_upwards [hq.ae hd] with y hy
    exact hy.comp hc'.contDiffAt hc.contDiffAt (Eventually.of_forall fun z => Φ.apply_symm_apply z)
  have hle := hmin.le_of_compact_variation hb hd hg hd' hs hsΩ
    (Eventually.of_forall fun y hy => congrArg f (he' y hy))
  let G (y : Source m) := dlsSheetEnergy (M y)
  let A (y : Source m) := dlsShear t (fderiv ℝ ρ y) w
  have hD (y : Source m) (_ : y ∈ Ω) :
      HasFDerivWithinAt Φ (A y) (Ω : Set (Source m)) y :=
    (hdΦ y).hasFDerivWithinAt
  have hi := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    Ω.isOpen.measurableSet hD Φ.injective.injOn G
  have hE := integral_image_eq_integral_abs_det_fderiv_smul volume
    Ω.isOpen.measurableSet hD Φ.injective.injOn G
  have hpos (y : Source m) : 0 ≤ 1 + t * fderiv ℝ ρ y w := (by norm_num : (0:ℝ) ≤ 1/2).trans (hJ y)
  rw [him] at hi hE
  have hgi : IntegrableOn G (Ω : Set (Source m)) := (dls_dirichlet_of_approx hb hg hd').1
  have H := hi.mp hgi
  simp only [A,dlsShear_det,abs_of_nonneg (hpos _),smul_eq_mul,G,M,
    Φ.symm_apply_apply,hA] at H hE
  exact ⟨H,hle.trans_eq hE,hJ⟩

end LeanGeometry.QValued
