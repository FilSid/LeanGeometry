module

public import LeanGeometry.Huisken1990.MaterialGradient
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Bases
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import LeanGeometry.Ilmanen1995.ScalarSard

/-! # Product coordinates at a regular point of a scalar function -/

namespace LeanGeometry.Ilmanen1995

open Set Filter MeasureTheory
open scoped ENNReal
open scoped Topology ContDiff

local notation "Plane" => ℝ × ℝ

private theorem apply_eq_components (L : Plane →L[ℝ] ℝ) (v : Plane) :
    L v = v.1 * L (1, 0) + v.2 * L (0, 1) := by
  have hexp : v.1 • ((1, 0) : Plane) + v.2 • ((0, 1) : Plane) = v := by
    ext <;> simp
  conv_lhs => rw [← hexp, map_add, map_smul, map_smul]
  rfl

private theorem exists_regular_coordinate (L₀ : Plane →L[ℝ] ℝ) (hL : L₀ ≠ 0) :
    ∃ (v : Plane) (q : Plane →L[ℝ] ℝ), L₀ v ≠ 0 ∧
      ∀ L : Plane →L[ℝ] ℝ, L v ≠ 0 → Function.Injective (L.prod q) := by
  have hinj (L : Plane →L[ℝ] ℝ) (q : Plane →L[ℝ] ℝ)
      (hzero : ∀ w, L w = 0 → q w = 0 → w = 0) :
      Function.Injective (L.prod q) := by
    intro u w h
    have hsub : (L.prod q) (u - w) = 0 := by rw [map_sub, h, sub_self]
    exact sub_eq_zero.mp (hzero (u - w) (congrArg Prod.fst hsub) (congrArg Prod.snd hsub))
  by_cases h₁ : L₀ (1, 0) = 0
  · have h₂ : L₀ (0, 1) ≠ 0 := by
      intro hc
      apply hL
      apply ContinuousLinearMap.ext
      intro w
      simp only [apply_eq_components L₀ w, h₁, hc, mul_zero, add_zero,
        zero_apply]
    refine ⟨(0, 1), ContinuousLinearMap.fst ℝ ℝ ℝ, h₂, fun L h₂' ↦ hinj L _ ?_⟩
    intro w hLw hqw
    change w.1 = 0 at hqw
    have hw₂ : w.2 = 0 := by
      rw [apply_eq_components L w, hqw, zero_mul, zero_add] at hLw
      rcases mul_eq_zero.mp hLw with h | h
      · exact h
      · exact (h₂' h).elim
    exact Prod.ext hqw hw₂
  · refine ⟨(1, 0), ContinuousLinearMap.snd ℝ ℝ ℝ, h₁, fun L h₁' ↦ hinj L _ ?_⟩
    intro w hLw hqw
    change w.2 = 0 at hqw
    have hw₁ : w.1 = 0 := by
      rw [apply_eq_components L w, hqw, zero_mul, add_zero] at hLw
      rcases mul_eq_zero.mp hLw with h | h
      · exact h
      · exact (h₁' h).elim
    exact Prod.ext hw₁ hqw

/-- A scalar submersion on a planar chart admits smooth local product coordinates
with the scalar function as first coordinate. The source lies in the stated domain. -/
public theorem exists_regular_product_chart {n : WithTop ℕ∞} (hn : n ≠ 0)
    {U : Set Plane} (hU : IsOpen U) {f : Plane → ℝ} (hf : ContDiffOn ℝ n f U)
    {x : Plane} (hx : x ∈ U) (hxreg : fderiv ℝ f x ≠ 0) :
    ∃ e : OpenPartialHomeomorph Plane Plane, x ∈ e.source ∧ e.source ⊆ {z ∈ U | fderiv ℝ f z ≠ 0} ∧
      ContDiffOn ℝ n e e.source ∧ ContDiffOn ℝ n e.symm e.target ∧
      ∀ z ∈ e.source, (e z).1 = f z := by
  obtain ⟨v, q, hne, hinj⟩ := exists_regular_coordinate (fderiv ℝ f x) hxreg
  let g (z : Plane) := (f z, q z)
  have hcont (z : Plane) (hz : z ∈ U) : ContDiffAt ℝ n g z :=
    ((hf z hz).contDiffAt (hU.mem_nhds hz)).prodMk q.contDiff.contDiffAt
  have hdx := (hf x hx).contDiffAt (hU.mem_nhds hx)
  have hnear : ∀ᶠ z in 𝓝 x, fderiv ℝ f z v ≠ 0 :=
    ((hdx.continuousAt_fderiv hn).clm_apply continuousAt_const).eventually_ne hne
  have hBoth : U ∩ {z | fderiv ℝ f z v ≠ 0} ∈ 𝓝 x :=
    Filter.inter_mem (hU.mem_nhds hx) hnear
  obtain ⟨W, hW, hWopen, hxW⟩ := mem_nhds_iff.mp hBoth
  have hderiv (z : Plane) (hz : z ∈ W) :
      ∃ d : Plane ≃L[ℝ] Plane, HasFDerivAt g (d : Plane →L[ℝ] Plane) z := by
    have hzU : z ∈ U := (hW hz).1
    have hne' : fderiv ℝ f z v ≠ 0 := (hW hz).2
    let L := (fderiv ℝ f z).prod q
    have hi : Function.Injective L := hinj _ hne'
    have hs : Function.Surjective L := LinearMap.injective_iff_surjective.mp hi
    let d : Plane ≃L[ℝ] Plane :=
      ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hs)
    have hd : (d : Plane →L[ℝ] Plane) = L := ContinuousLinearEquiv.coe_ofBijective _ _ _
    refine ⟨d, ?_⟩
    rw [hd]
    exact (((hf z hzU).contDiffAt (hU.mem_nhds hzU)).differentiableAt hn).hasFDerivAt.prodMk
      q.hasFDerivAt
  obtain ⟨dₓ, hdₓ⟩ := hderiv x hxW
  let h := (hcont x hx).toOpenPartialHomeomorph g hdₓ hn
  let e := h.restrOpen W hWopen
  have hsrc : e.source = h.source ∩ W := OpenPartialHomeomorph.restrOpen_source ..
  have he : (e : Plane → Plane) = g := by
    rw [OpenPartialHomeomorph.coe_restrOpen, ContDiffAt.toOpenPartialHomeomorph_coe]
  have hdomain : e.source ⊆ U := fun z hz ↦ (hW ((hsrc ▸ hz).2)).1
  have hreg (z : Plane) (hz : z ∈ e.source) : fderiv ℝ f z ≠ 0 := by
    intro heq
    have hne' : fderiv ℝ f z v ≠ 0 := (hW (hsrc ▸ hz).2).2
    exact hne' (by rw [heq, zero_apply])
  refine ⟨e, ?_, fun z hz ↦ ⟨hdomain hz, hreg z hz⟩, ?_, ?_, ?_⟩
  · rw [hsrc]
    exact ⟨(hcont x hx).mem_toOpenPartialHomeomorph_source hdₓ hn, hxW⟩
  · rw [he]
    intro z hz
    exact (hcont z (hdomain hz)).contDiffWithinAt
  · intro z hz
    have hpre := e.map_target hz
    obtain ⟨d, hd⟩ := hderiv (e.symm z) (hsrc ▸ hpre).2
    exact (e.contDiffAt_symm hz (he ▸ hd) (he ▸ hcont _ (hdomain hpre))).contDiffWithinAt
  · intro z _
    rw [he]

/-- The entire regular locus has a countable cover by product charts having the
scalar function as their first coordinate. The indexing set can be empty. -/
public theorem exists_countable_regular_product_charts {n : WithTop ℕ∞} (hn : n ≠ 0)
    {U : Set Plane} (hU : IsOpen U) {f : Plane → ℝ} (hf : ContDiffOn ℝ n f U) :
    ∃ A : Set (OpenPartialHomeomorph Plane Plane), A.Countable ∧
      (⋃ e ∈ A, e.source) = {z ∈ U | fderiv ℝ f z ≠ 0} ∧
      ∀ e ∈ A, ContDiffOn ℝ n e e.source ∧ ContDiffOn ℝ n e.symm e.target ∧
        ∀ z ∈ e.source, (e z).1 = f z := by
  let R := {z ∈ U | fderiv ℝ f z ≠ 0}
  let B : Set (OpenPartialHomeomorph Plane Plane) :=
    {e | e.source ⊆ R ∧ ContDiffOn ℝ n e e.source ∧ ContDiffOn ℝ n e.symm e.target ∧
      ∀ z ∈ e.source, (e z).1 = f z}
  obtain ⟨A, hAB, hAcount, hA⟩ :=
    TopologicalSpace.isOpen_biUnion_countable B (fun e : OpenPartialHomeomorph Plane Plane ↦ e.source)
      (fun e _ ↦ e.open_source)
  refine ⟨A, hAcount, hA.trans ?_, fun e he ↦ (hAB he).2⟩
  refine Set.Subset.antisymm (iUnion₂_subset fun e he ↦ he.1) ?_
  intro z hz
  obtain ⟨e, hez, hsubset, hdiff, hdiffInv, hfst⟩ :=
    exists_regular_product_chart hn hU hf hz.1 hz.2
  exact mem_iUnion₂.mpr ⟨e, ⟨hsubset, hdiff, hdiffInv, hfst⟩, hez⟩

/-- A cylinder over a null set of levels has zero two-dimensional Lebesgue
measure, even when the null set itself is not measurable. -/
public theorem volume_preimage_fst_eq_zero_of_null {N : Set ℝ} (hN : volume N = 0) :
    volume (Prod.fst ⁻¹' N : Set Plane) = 0 := by
  have hfst : (Prod.fst ⁻¹' N : Set Plane) = N ×ˢ univ := by
    ext z
    simp
  rw [hfst]
  change (volume.prod volume) (N ×ˢ (univ : Set ℝ)) = 0
  rw [Measure.prod_prod, hN, zero_mul]

/-- In a planar chart, regular points mapping to any Lebesgue-null set of levels
have zero area for every measure absolutely continuous with respect to the
chart volume. This controls the regular points in exceptional levels. -/
public theorem measure_regular_preimage_eq_zero_of_null {n : WithTop ℕ∞} (hn : n ≠ 0)
    {U : Set Plane} (hU : IsOpen U) {f : Plane → ℝ} (hf : ContDiffOn ℝ n f U)
    {N : Set ℝ} (hN : volume N = 0) {μ : Measure Plane} (hμ : μ ≪ volume) :
    μ ({z ∈ U | fderiv ℝ f z ≠ 0} ∩ f ⁻¹' N) = 0 := by
  obtain ⟨A, hAcount, hcover, hcharts⟩ := exists_countable_regular_product_charts hn hU hf
  have := hAcount.to_subtype
  apply hμ
  rw [← hcover, iUnion₂_inter]
  have hUnion : (⋃ e ∈ A, e.source ∩ f ⁻¹' N) = ⋃ e : A, e.1.source ∩ f ⁻¹' N := by
    ext z
    simp only [mem_iUnion, Subtype.exists]
  rw [hUnion]
  apply measure_iUnion_null
  intro e
  let V := e.1.target ∩ Prod.fst ⁻¹' N
  have hV : volume V = 0 :=
    measure_mono_null inter_subset_right (volume_preimage_fst_eq_zero_of_null hN)
  have hdiff : DifferentiableOn ℝ e.1.symm V :=
    ((hcharts e.1 e.2).2.1.differentiableOn hn).mono inter_subset_left
  have : (volume : Measure Plane).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  apply measure_mono_null _ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    hdiff hV)
  intro z hz
  have hz' : z ∈ e.1.source ∧ f z ∈ N := hz
  refine ⟨e.1 z, ⟨e.1.map_source hz'.1, ?_⟩, e.1.left_inv hz'.1⟩
  change (e.1 z).1 ∈ N
  rw [(hcharts e.1 e.2).2.2 z hz'.1]
  exact hz'.2

/-- The whole exceptional slab gives zero in the gradient-weighted chart
integral: its regular locus is area-null and its critical locus has zero
gradient. No measurability hypothesis on the exceptional level set is needed. -/
public theorem lintegral_chartGradient_on_null_levels {n : WithTop ℕ∞} (hn : n ≠ 0)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : Set Plane} (hU : IsOpen U) {f : Plane → ℝ} (hf : ContDiffOn ℝ n f U)
    {N : Set ℝ} (hN : volume N = 0) {μ : Measure Plane} (hμ : μ ≪ volume)
    (F : Plane → E) (frame : Fin 2 → Plane) (w : Plane → ℝ≥0∞) :
    (∫⁻ z in U ∩ f ⁻¹' N, w z *
      ENNReal.ofReal ‖Huisken1990.chartGradient F frame f z‖ ∂μ) = 0 := by
  let R := {z ∈ U | fderiv ℝ f z ≠ 0}
  obtain ⟨A, _, hA, _⟩ := exists_countable_regular_product_charts hn hU hf
  have hR : IsOpen R := by
    rw [show R = ⋃ e ∈ A, e.source from hA.symm]
    exact isOpen_biUnion fun e _ ↦ e.open_source
  let S := U ∩ f ⁻¹' N
  have hm : μ.restrict S R = 0 := by
    rw [Measure.restrict_apply hR.measurableSet]
    apply measure_mono_null _ (measure_regular_preimage_eq_zero_of_null hn hU hf hN hμ)
    exact fun _ hx ↦ ⟨hx.1, hx.2.2⟩
  have hNotR : ∀ᵐ z ∂μ.restrict S, z ∉ R := measure_eq_zero_iff_ae_notMem.mp hm
  have hInU : ∀ᵐ z ∂μ.restrict S, z ∈ U :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_left
      (ae_restrict_mem hU.measurableSet)
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [hNotR, hInU] with z hz hUz
  have hd : fderiv ℝ f z = 0 := by
    by_contra hne
    exact hz ⟨hUz, hne⟩
  simp only [Huisken1990.chartGradient, hd, zero_apply, zero_smul,
    Finset.sum_const_zero, norm_zero, ENNReal.ofReal_zero, mul_zero, Pi.zero_apply]

/-- The positive critical radii of a countable family of immersion charts form
a null set. Critical points are tested on the chart domains, so this union also
accounts for every distinct material point of a self-intersection. -/
public theorem volume_positive_critical_radii_countable_charts_eq_zero
    {ι E : Type*} [Countable ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : ι → Set Plane) (hU : ∀ i, IsOpen (U i)) (F : ι → Plane → E)
    (hF : ∀ i, ContDiffOn ℝ 2 (F i) (U i)) :
    volume {r : ℝ | 0 < r ∧ ∃ i, ∃ z ∈ U i, ‖F i z‖ = r ∧
      fderiv ℝ (fun w ↦ ‖F i w‖) z = 0} = 0 := by
  have heq : {r : ℝ | 0 < r ∧ ∃ i, ∃ z ∈ U i, ‖F i z‖ = r ∧
      fderiv ℝ (fun w ↦ ‖F i w‖) z = 0} =
      ⋃ i, {r : ℝ | 0 < r ∧ ∃ z ∈ U i, ‖F i z‖ = r ∧
        fderiv ℝ (fun w ↦ ‖F i w‖) z = 0} := by
    ext r
    constructor
    · rintro ⟨hr, i, h⟩
      exact mem_iUnion.mpr ⟨i, hr, h⟩
    · intro h
      obtain ⟨i, hr, hi⟩ := mem_iUnion.mp h
      exact ⟨hr, i, hi⟩
  rw [heq]
  exact measure_iUnion_null fun i ↦ volume_positive_critical_radii_eq_zero_of_contDiffOn (hU i) (hF i)

/-- At a point where both maps of an open partial homeomorphism are differentiable,
the derivative of the inverse is bijective. This follows by differentiating
both local inverse identities. -/
public theorem bijective_fderiv_symm_of_differentiableAt
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : OpenPartialHomeomorph X Y) {z : Y} (hz : z ∈ e.target)
    (he : DifferentiableAt ℝ e (e.symm z)) (heInv : DifferentiableAt ℝ e.symm z) :
    Function.Bijective (fderiv ℝ e.symm z) := by
  let D := fderiv ℝ e (e.symm z)
  let D' := fderiv ℝ e.symm z
  have hRight : (e : X → Y) ∘ e.symm =ᶠ[𝓝 z] id := e.eventually_right_inverse hz
  have hLeft : (e.symm : Y → X) ∘ e =ᶠ[𝓝 (e.symm z)] id :=
    e.eventually_left_inverse (e.map_target hz)
  have h1 : D.comp D' = ContinuousLinearMap.id ℝ Y := by
    change (fderiv ℝ e (e.symm z)).comp (fderiv ℝ e.symm z) = _
    rw [← fderiv_comp z he heInv, hRight.fderiv_eq (𝕜 := ℝ), fderiv_id]
  have h2 : D'.comp D = ContinuousLinearMap.id ℝ X := by
    have heInv' : DifferentiableAt ℝ e.symm (e (e.symm z)) := by rwa [e.right_inv hz]
    have hc := fderiv_comp (e.symm z) heInv' he
    rw [hLeft.fderiv_eq (𝕜 := ℝ), fderiv_id, e.right_inv hz] at hc
    exact hc.symm
  exact
    ⟨(show Function.LeftInverse D D' from fun v ↦ DFunLike.congr_fun h1 v).injective,
      (show Function.RightInverse D D' from fun v ↦ DFunLike.congr_fun h2 v).surjective⟩

/-- A regular product chart computes the ambient gradient from its first
coordinate. This is the same gradient as in the original material coordinates. -/
public theorem chartGradient_regular_product_chart
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : OpenPartialHomeomorph Plane Plane) {f : Plane → ℝ} {F : Plane → E}
    (hfst : ∀ x ∈ e.source, (e x).1 = f x) {z : Plane} (hz : z ∈ e.target)
    (he : DifferentiableAt ℝ e (e.symm z)) (heInv : DifferentiableAt ℝ e.symm z)
    (hF : DifferentiableAt ℝ F (e.symm z)) (hf : DifferentiableAt ℝ f (e.symm z))
    (hImm : Function.Injective (fderiv ℝ F (e.symm z))) :
    let b := Module.Basis.finTwoProd ℝ
    Huisken1990.chartGradient (F ∘ e.symm) b Prod.fst z =
      Huisken1990.chartGradient F b f (e.symm z) := by
  have hB := bijective_fderiv_symm_of_differentiableAt e hz he heInv
  have hf' : f ∘ e.symm =ᶠ[𝓝 z] Prod.fst := by
    filter_upwards [e.open_target.eventually_mem hz] with w hw
    simpa only [Function.comp_apply, e.right_inv hw] using (hfst (e.symm w) (e.map_target hw)).symm
  have hDf := hf'.fderiv_eq (𝕜 := ℝ)
  have hgrad := Huisken1990.chartGradient_comp_basis (Module.Basis.finTwoProd ℝ)
    (Module.Basis.finTwoProd ℝ) heInv hF hf hImm hB
  simpa only [Huisken1990.chartGradient, hDf] using hgrad

end LeanGeometry.Ilmanen1995
