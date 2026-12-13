module

public import LeanGeometry.Ilmanen1995.GlobalCoarea
public import LeanGeometry.Ilmanen1995.MaterialFiberCounting
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Equal-dimensional projection and counting material fibers -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

variable {X D E : Type*}

/-- Each point of a fiber over a union of disjoint injective pieces
contributes once. The extended cardinal includes infinite fibers. -/
public theorem tsum_image_indicator_eq_extended_fiber_card
    (g : X → D) (B : ℕ → Set X) (hDisj : Pairwise (Disjoint on B))
    (hInj : ∀ i, InjOn g (B i)) (y : D) :
    (∑' i, (g '' B i).indicator (1 : D → ℝ≥0∞) y) =
      (ENat.card ↥{x ∈ ⋃ i, B i | g x = y} : ℝ≥0∞) := by
  classical
  let I : Set ℕ := {i | y ∈ g '' B i}
  let A : Set X := {x ∈ ⋃ i, B i | g x = y}
  have hExists (i : I) : ∃ x ∈ B i, g x = y := i.property
  choose x hx hxy using hExists
  let f (i : I) : A := ⟨x i, mem_iUnion.mpr ⟨i,hx i⟩, hxy i⟩
  have hinj : Injective f := by
    intro m n hh
    apply Subtype.ext
    by_contra hne
    have hEq : x m = x n := congrArg Subtype.val hh
    exact (disjoint_left.mp (hDisj hne)) (hx m) (hEq.symm ▸ hx n)
  have hsurj : Surjective f := by
    intro a
    obtain ⟨i, hi⟩ := mem_iUnion.mp a.property.1
    let j : I := ⟨i, a, hi, a.property.2⟩
    exact ⟨j, Subtype.ext (hInj i (hx j) hi ((hxy j).trans a.property.2.symm))⟩
  let e := Equiv.ofBijective f ⟨hinj, hsurj⟩
  calc
    _ = ∑' i, I.indicator (1 : ℕ → ℝ≥0∞) i := by
      apply tsum_congr
      intro i
      simp only [indicator_apply, I, mem_ofPred_eq, Pi.one_apply]
    _ = ∑' _ : I, (1 : ℝ≥0∞) := (tsum_subtype I 1).symm
    _ = _ := by rw [ENNReal.tsum_one, ENat.card_congr e]

variable [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [MeasurableSpace D] [BorelSpace D]

omit [MeasurableSpace D] [BorelSpace D] in
private theorem exists_regular_injective_open (g : D → D) {U : Set D} (hU : IsOpen U)
    (hg : ContDiffOn ℝ 1 g U) {x : D} (hx : x ∈ U) (hd : (fderiv ℝ g x).det ≠ 0) :
    ∃ V : Set D, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ InjOn g V := by
  have ha := hg.contDiffAt (hU.mem_nhds hx)
  let L := (fderiv ℝ g x).toContinuousLinearEquivOfDetNeZero hd
  have hf : HasFDerivAt g (L : D →L[ℝ] D) x :=
    by simpa only [L, ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero] using
      (ha.differentiableAt one_ne_zero).hasFDerivAt
  let e := ha.toOpenPartialHomeomorph g hf one_ne_zero
  have he : (e : D → D) = g := ha.toOpenPartialHomeomorph_coe hf one_ne_zero
  refine ⟨U ∩ e.source, hU.inter e.open_source, ⟨hx, ha.mem_toOpenPartialHomeomorph_source hf one_ne_zero⟩,
    inter_subset_left, ?_⟩
  exact he ▸ e.injOn.mono inter_subset_right

/-- The non-injective area formula in equal dimensions. The actual full
fiber cardinal is almost everywhere measurable. Singular preimages are
discarded on a null set of values, while injective regular pieces each
contribute one sheet. -/
public theorem lintegral_abs_det_eq_lintegral_extended_fiber_card
    (μ : Measure D) [Measure.IsAddHaarMeasure μ] (g : D → D)
    {U S : Set D} (hU : IsOpen U) (hg : ContDiffOn ℝ 1 g U)
    (hS : MeasurableSet S) (hSU : S ⊆ U) :
    AEMeasurable (fun y ↦ (ENat.card ↥{x ∈ S | g x = y} : ℝ≥0∞)) μ ∧
      ∀ w : D → ℝ≥0∞, Measurable w →
        (∫⁻ x in S, ENNReal.ofReal |(fderiv ℝ g x).det| * w (g x) ∂μ) =
          ∫⁻ y, (ENat.card ↥{x ∈ S | g x = y} : ℝ≥0∞) * w y ∂μ := by
  classical
  let R : Set D := {x ∈ U | (fderiv ℝ g x).det ≠ 0}
  have hR : IsOpen R := by
    have hC := ContinuousLinearMap.continuous_det.continuousOn.comp
      (hg.continuousOn_fderiv_of_isOpen hU le_rfl) (fun _ _ ↦ mem_univ _)
    exact hC.isOpen_inter_preimage hU (isClosed_singleton (x := (0 : ℝ))).isOpen_compl
  let Charts := {V : Set D // IsOpen V ∧ V ⊆ R ∧ InjOn g V}
  have : Nonempty Charts := ⟨⟨∅, isOpen_empty, empty_subset _, injOn_empty _⟩⟩
  have hCover : (⋃ V : Charts, (V : Set D)) = R := by
    apply (iUnion_subset fun V : Charts ↦ V.property.2.1).antisymm
    intro x hx
    obtain ⟨V, hV, hxV, _, hVI⟩ := exists_regular_injective_open g hU hg hx.1 hx.2
    exact mem_iUnion.mpr ⟨⟨R ∩ V, hR.inter hV, inter_subset_left, hVI.mono inter_subset_right⟩,
      hx, hxV⟩
  obtain ⟨i, hi, hDisj, hC⟩ := exists_countable_measurable_partition_of_open_cover
    (fun V : Charts ↦ (V : Set D)) (fun V ↦ V.property.1)
  let C := disjointed (fun j ↦ ((i j : Charts) : Set D))
  let B (j : ℕ) := S ∩ C j
  have hB (j : ℕ) : MeasurableSet (B j) := hS.inter (hi j).1
  have hPair : Pairwise (Disjoint on B) :=
    pairwise_disjoint_mono hDisj (fun _ ↦ inter_subset_right)
  have hAll : (⋃ j, B j) = S ∩ R := by
    show (⋃ j, S ∩ C j) = S ∩ R
    rw [← inter_iUnion, show (⋃ j, C j) = R from hC.trans hCover]
  have hInj (j : ℕ) : InjOn g (B j) :=
    (i j).property.2.2.mono (inter_subset_right.trans (hi j).2)
  have hDer (j : ℕ) (x : D) (hx : x ∈ B j) :
      HasFDerivWithinAt g (fderiv ℝ g x) (B j) x :=
    ((hg.contDiffAt (hU.mem_nhds (hSU hx.1))).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt
  have hImage (j : ℕ) : MeasurableSet (g '' B j) :=
    measurable_image_of_fderivWithin (hB j) (hDer j) (hInj j)
  let f (j : ℕ) := (g '' B j).indicator (1 : D → ℝ≥0∞)
  let m (y : D) := ∑' j, f j y
  have hf (j : ℕ) : Measurable (f j) := measurable_const.indicator (hImage j)
  have hm : Measurable m := Measurable.tsum hf
  have hCrit : μ (g '' (S \ R)) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (f' := fderiv ℝ g) μ
    · exact fun x hx ↦
        ((hg.contDiffAt (hU.mem_nhds (hSU hx.1))).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt
    · intro x hx
      by_contra hh
      exact hx.2 ⟨hSU hx.1, hh⟩
  have hCard : m =ᵐ[μ] (fun y ↦ (ENat.card ↥{x ∈ S | g x = y} : ℝ≥0∞)) := by
    have hNoCrit : ∀ᵐ y ∂μ, y ∉ g '' (S \ R) := by
      rw [ae_iff]
      simpa only [not_not, ofPred_mem_eq] using hCrit
    filter_upwards [hNoCrit] with y hy
    have heq : {x ∈ S ∩ R | g x = y} = {x ∈ S | g x = y} := by
      ext x
      constructor
      · exact fun hx ↦ ⟨hx.1.1,hx.2⟩
      · intro hx
        have hreg : x ∈ R := by
          by_contra h
          exact hy ⟨x, ⟨hx.1,h⟩, hx.2⟩
        exact ⟨⟨hx.1,hreg⟩,hx.2⟩
    simpa only [hAll, heq] using tsum_image_indicator_eq_extended_fiber_card g B hPair hInj y
  refine ⟨hm.aemeasurable.congr hCard, ?_⟩
  intro w hw
  let J (x : D) := ENNReal.ofReal |(fderiv ℝ g x).det| * w (g x)
  have hJ : ∫⁻ x in S, J x ∂μ = ∫⁻ x in S ∩ R, J x ∂μ := by
    rw [← lintegral_indicator hS, ← lintegral_indicator (hS.inter hR.measurableSet)]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ S
    · by_cases hr : x ∈ R
      · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ S ∩ R from ⟨hx,hr⟩)]
      · have hz : (fderiv ℝ g x).det = 0 := by
          by_contra hn
          exact hr ⟨hSU hx,hn⟩
        simp [J, hz, hx, hr]
    · simp [hx]
  calc
    _ = ∫⁻ x in S ∩ R, J x ∂μ := hJ
    _ = ∑' j, ∫⁻ x in B j, J x ∂μ := by rw [← hAll, lintegral_iUnion hB hPair]
    _ = ∑' j, ∫⁻ y in g '' B j, w y ∂μ := tsum_congr fun j ↦
      (lintegral_image_eq_lintegral_abs_det_fderiv_mul μ (hB j) (hDer j) (hInj j) w).symm
    _ = ∫⁻ y, m y * w y ∂μ := by
      simp only [← lintegral_indicator (hImage _)]
      have hind (j : ℕ) : (g '' B j).indicator w = fun y ↦ f j y * w y := by
        funext y
        by_cases hy : y ∈ g '' B j <;> simp [f, hy]
      simp_rw [hind]
      have hM (j : ℕ) : AEMeasurable (fun y ↦ f j y * w y) μ := ((hf j).mul hw).aemeasurable
      rw [← lintegral_tsum hM]
      exact lintegral_congr fun y ↦ ENNReal.tsum_mul_right
    _ = _ := lintegral_congr_ae (hCard.mul EventuallyEq.rfl)

section Orthogonal

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The absolute Jacobian of orthogonal projection onto `K`, measured
on the intrinsic volume element of the tangent subspace `T`. -/
@[expose] public noncomputable def tangentProjectionJacobian (K T : Submodule ℝ E) : ℝ :=
  (K.orthogonalProjectionOnto.toLinearMap.domRestrict T).normDet

/-- The derivative of projection onto a two-plane in orthonormal
coordinates has Jacobian equal to the intrinsic tangential projection
Jacobian times the Gram area of the material Jacobian. -/
public theorem abs_det_orthogonalProjection_comp_eq_normDet_mul_gram
    (L : ℂ →L[ℝ] E) (K : Submodule ℝ E) (e : K ≃ₗᵢ[ℝ] ℂ) :
    |(e.toLinearEquiv.toLinearMap ∘ₗ K.orthogonalProjectionOnto.toLinearMap ∘ₗ L.toLinearMap).det| =
      tangentProjectionJacobian K L.toLinearMap.range *
        Real.sqrt (Matrix.gram ℝ (fun i ↦ L (Complex.orthonormalBasisOneI i))).det := by
  have hDim : Module.finrank ℝ ℂ = Module.finrank ℝ K := e.toLinearEquiv.finrank_eq.symm
  have he : e.toLinearEquiv.toLinearMap.normDet = 1 := e.toLinearIsometry.normDet_eq_one
  have hGram : L.toLinearMap.normDet =
      Real.sqrt (Matrix.gram ℝ (fun i ↦ L (Complex.orthonormalBasisOneI i))).det := by
    calc
      _ = Real.sqrt (L.toLinearMap.normDet^2) := (Real.sqrt_sq L.toLinearMap.normDet_nonneg).symm
      _ = _ := congrArg Real.sqrt (L.toLinearMap.normDet_sq_eq_det_gram Complex.orthonormalBasisOneI)
  rw [← LinearMap.normDet_eq_abs_det, LinearMap.normDet_comp_of_finrank_eq _ _ hDim,
    he, one_mul, LinearMap.normDet_comp, hGram]
  rfl

/-- The actual orthogonal projection of a (C^1) surface chart has weighted
projected area given by the full number of material preimages almost
everywhere. Its source density is intrinsic projection Jacobian times the
induced Gram area. -/
public theorem lintegral_orthogonalProjection_gram_eq_extended_fiber_card
    (F : ℂ → E) (K : Submodule ℝ E) (e : K ≃ₗᵢ[ℝ] ℂ)
    {U S : Set ℂ} (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U)
    (hS : MeasurableSet S) (hSU : S ⊆ U) :
    let p (x : ℂ) := e (K.orthogonalProjectionOnto (F x))
    AEMeasurable (fun y ↦ (ENat.card ↥{x ∈ S | p x = y} : ℝ≥0∞)) volume ∧
      ∀ w : ℂ → ℝ≥0∞, Measurable w →
        (∫⁻ x in S, ENNReal.ofReal
          ((tangentProjectionJacobian K (fderiv ℝ F x).toLinearMap.range) *
            Huisken1990.surfaceDensity F Complex.orthonormalBasisOneI x) * w (p x)) =
          ∫⁻ y, (ENat.card ↥{x ∈ S | p x = y} : ℝ≥0∞) * w y := by
  let P : E →L[ℝ] ℂ := e.toContinuousLinearEquiv.toContinuousLinearMap.comp K.orthogonalProjectionOnto
  let p := P ∘ F
  have hp : ContDiffOn ℝ 1 p U := P.contDiff.contDiffOn.comp hF (fun _ _ ↦ mem_univ _)
  obtain ⟨hCount, hEq⟩ := lintegral_abs_det_eq_lintegral_extended_fiber_card volume p hU hp hS hSU
  refine ⟨hCount, ?_⟩
  intro w hw
  refine (setLIntegral_congr_fun hS fun x hx ↦ ?_).trans (hEq w hw)
  have hFx : DifferentiableAt ℝ F x := (hF.contDiffAt (hU.mem_nhds (hSU hx))).differentiableAt one_ne_zero
  have hDx : fderiv ℝ p x = P.comp (fderiv ℝ F x) :=
    (P.hasFDerivAt.comp x hFx.hasFDerivAt).fderiv
  rw [hDx]
  congr 2
  exact (abs_det_orthogonalProjection_comp_eq_normDet_mul_gram (fderiv ℝ F x) K e).symm

/-- Projection counting on the actual Gram measure of a material
product chart. The Euclidean target is expressed in orthonormal complex
coordinates, so its Lebesgue measure has the required normalization. -/
public theorem lintegral_orthogonalProjection_coareaArea_eq_extended_fiber_card
    (F : ℝ × ℝ → E) (K : Submodule ℝ E) (e : K ≃ₗᵢ[ℝ] ℂ)
    {U S : Set (ℝ × ℝ)} (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U)
    (hS : MeasurableSet S) (hSU : S ⊆ U) :
    let p (x : ℝ × ℝ) := e (K.orthogonalProjectionOnto (F x))
    AEMeasurable (fun y ↦ (ENat.card ↥{x ∈ S | p x = y} : ℝ≥0∞)) volume ∧
      ∀ w : ℂ → ℝ≥0∞, Measurable w →
        (∫⁻ x in S, ENNReal.ofReal
          (tangentProjectionJacobian K (fderiv ℝ F x).toLinearMap.range) *
          w (p x) ∂volume.withDensity (coareaAreaDensity F U)) =
          ∫⁻ y, (ENat.card ↥{x ∈ S | p x = y} : ℝ≥0∞) * w y := by
  let c := Complex.equivRealProdCLM
  let U' := c ⁻¹' U
  let S' := c ⁻¹' S
  let F' := F ∘ c
  let p (x : ℝ × ℝ) := e (K.orthogonalProjectionOnto (F x))
  have hU' : IsOpen U' := hU.preimage c.continuous
  have hS' : MeasurableSet S' := hS.preimage c.continuous.measurable
  have hF' : ContDiffOn ℝ 1 F' U' :=
    hF.comp c.toContinuousLinearMap.contDiff.contDiffOn (fun _ h ↦ h)
  obtain ⟨hCount, hEq⟩ :=
    lintegral_orthogonalProjection_gram_eq_extended_fiber_card F' K e hU' hF' hS' (preimage_mono hSU)
  have hCard (y : ℂ) : ENat.card ↥{x ∈ S' | p (c x) = y} =
      ENat.card ↥{x ∈ S | p x = y} := by
    let b : ↥{x ∈ S' | p (c x) = y} ≃ ↥{x ∈ S | p x = y} :=
      { toFun := fun x ↦ ⟨c x, x.property⟩
        invFun := fun x ↦ ⟨c.symm x, by simpa only [S', mem_ofPred_eq, mem_preimage, c.apply_symm_apply] using x.property⟩
        left_inv := fun x ↦ Subtype.ext (c.symm_apply_apply x)
        right_inv := fun x ↦ Subtype.ext (c.apply_symm_apply x) }
    exact ENat.card_congr b
  refine ⟨hCount.congr (.of_forall fun y ↦ congrArg ENat.toENNReal (hCard y)), ?_⟩
  intro w hw
  let d := coareaAreaDensity F U
  let J (z : ℝ × ℝ) := ENNReal.ofReal
    (tangentProjectionJacobian K (fderiv ℝ F z).toLinearMap.range) * w (p z)
  have hd : Measurable d := measurable_coareaAreaDensity hU hF
  have hd' : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)).restrict S, d x < ⊤ := .of_forall fun x ↦ by
    by_cases hx : x ∈ U
    · simp [d, coareaAreaDensity, hx]
    · simp [d, coareaAreaDensity, hx]
  have hTransfer := Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding (d * J) S
  change (∫⁻ x in S', (d * J) (c x)) = _ at hTransfer
  rw [setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable volume hd J hS hd', ← hTransfer]
  refine (setLIntegral_congr_fun hS' fun x hx ↦ ?_).trans ((hEq w hw).trans ?_)
  · have hD : fderiv ℝ F' x = (fderiv ℝ F (c x)).comp c.toContinuousLinearMap :=
      (((hF.contDiffAt (hU.mem_nhds (hSU hx))).differentiableAt one_ne_zero).hasFDerivAt.comp x
        c.toContinuousLinearMap.hasFDerivAt).fderiv
    have hRange : (fderiv ℝ F' x).toLinearMap.range = (fderiv ℝ F (c x)).toLinearMap.range := by
      ext v
      rw [hD, LinearMap.mem_range, LinearMap.mem_range]
      change (∃ z : ℂ, fderiv ℝ F (c x) (c z) = v) ↔
        (∃ z : ℝ × ℝ, fderiv ℝ F (c x) z = v)
      exact ⟨fun ⟨z,hz⟩ ↦ ⟨c z,hz⟩, fun ⟨z,hz⟩ ↦ ⟨c.symm z, by rwa [c.apply_symm_apply]⟩⟩
    have hFrame (j : Fin 2) : c (Complex.orthonormalBasisOneI j) =
        (![ (1,0), (0,1) ] : Fin 2 → ℝ × ℝ) j := by
      rw [Complex.coe_orthonormalBasisOneI]
      fin_cases j <;> simp [c, Complex.equivRealProdCLM_apply]
    have hGram : Huisken1990.surfaceDensity F' Complex.orthonormalBasisOneI x =
        Huisken1990.surfaceDensity F (![ (1,0), (0,1) ] : Fin 2 → ℝ × ℝ) (c x) := by
      simp only [Huisken1990.surfaceDensity, hD, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, hFrame]
    simp only [hGram, d, coareaAreaDensity, indicator_of_mem (hSU hx), Pi.mul_apply, J]
    rw [hRange, ENNReal.ofReal_mul (show 0 ≤ tangentProjectionJacobian _ _ from LinearMap.normDet_nonneg _)]
    change _ = _ * w (p (c x))
    ac_rfl
  · exact lintegral_congr fun y ↦ congrArg (fun n : ℕ∞ ↦ (n : ℝ≥0∞) * w y) (hCard y)

end Orthogonal

end LeanGeometry.Ilmanen1995
