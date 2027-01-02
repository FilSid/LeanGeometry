module

public import LeanGeometry.Ilmanen1995.ShiftedDivergence
import all LeanGeometry.Ilmanen1995.ShiftedDivergence
import all LeanGeometry.Ilmanen1995.SignedShellFlux
import all LeanGeometry.Ilmanen1995.RadialVariationTests
import all LeanGeometry.Ilmanen1995.RadialTestDivergence
import all LeanGeometry.Ilmanen1995.ExteriorShellCoarea
import all LeanGeometry.Ilmanen1995.CountableMaterialPatches
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Localized first variation through almost every material cut

The radial test centre can vary independently of the sphere centre.
The countable patches allow arbitrary compact splits at these radii.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set MeasureTheory Topology
open scoped ContDiff InnerProductSpace ENNReal Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

namespace ProperImmersedSurfaceSlice

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {S : ProperImmersedSurfaceSlice M E} {y : E} (K : S.RadialCoareaKernel y 1)
    [BorelSpace M] [T2Space M]

local notation "J" => Ioo (1:ℝ) 2
local notation "rad" => fun x : M ↦ ‖S.position x-y‖
local notation "shell" => (rad) ⁻¹' J
local notation "outer" => S.position ⁻¹' Metric.closedBall y 2

private noncomputable def coneWork (S : ProperImmersedSurfaceSlice M E) (Y : E → E) (x : M) :=
  surfaceVarifoldDivergence Y (S.position x,S.tangentPlane x) +
    ⟪S.meanCurvature x,Y (S.position x)⟫_ℝ

private noncomputable def coneIntegral (S : ProperImmersedSurfaceSlice M E) (y : E)
    (Y : E → E) (μ : Measure M) (r : ℝ) :=
  ∫ x in S.position ⁻¹' Metric.closedBall y r, coneWork S Y x ∂μ

omit [BorelSpace M] [T2Space M] in
private theorem continuous_coneWork {Y : E → E} (hY : ContDiff ℝ 1 Y) :
    Continuous (coneWork S Y) :=
  ((continuous_surfaceVarifoldDivergence hY).comp
    (S.proper.continuous.prodMk S.continuous_tangentPlane)).add
    (S.continuous_meanCurvature.inner (hY.continuous.comp S.proper.continuous))

private theorem cone_layer {Y : E → E} (hY : ContDiff ℝ 1 Y) (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
    {w : ℝ → ℝ} (hw : Continuous w) :
    IntegrableOn (fun r ↦ w r * coneIntegral S y Y μ r) J ∧
    (∫ r in J, w r * coneIntegral S y Y μ r) =
      ∫ x, testTail w ((rad) x) * coneWork S Y x ∂μ := by
  have hρ : Continuous (rad) := (S.proper.continuous.sub continuous_const).norm
  have hc := S.proper.isCompact_preimage (isCompact_closedBall y 2)
  have hsub : (rad) ⁻¹' Iio 2 ⊆ (outer) := fun _ hx ↦
    Metric.mem_closedBall.mpr ((dist_eq_norm _ _).trans_le (le_of_lt hx))
  have hfi : μ ((rad) ⁻¹' Iio 2) ≠ ⊤ :=
    ne_top_of_le_ne_top (hc.measure_lt_top.ne) (measure_mono hsub)
  have hi : IntegrableOn (coneWork S Y) ((rad) ⁻¹' Iio 2) μ :=
    ((continuous_coneWork hY).continuousOn.integrableOn_compact hc).mono_set hsub
  have hb (r : ℝ) : {x | (rad) x ≤ r} = S.position ⁻¹' Metric.closedBall y r := by
    ext x
    simp [Metric.mem_closedBall,dist_eq_norm]
  obtain ⟨hint,he⟩ := integral_test_closed_cuts _ _ hρ.measurable w hw hfi _ hi
  simp_rw [hb] at hint he
  refine ⟨hint,he.symm.trans ?_⟩
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [testTail_zero (not_lt.mp hx),zero_mul]

variable [SecondCountableTopology M] [IsManifold IP ∞ M] [MeasurableSpace E] [BorelSpace E]
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (z : E)
local notation "Y₀" => fun p ↦ φ p • (p-z)

include hφ in
private theorem shifted_test {U : Set M} (hU : IsOpen U)
    {T : ℝ} (hT : T < 2) (hc : IsCompact (U ∩ S.position ⁻¹' Metric.closedBall y T))
    {w : ℝ → ℝ} (hw : Continuous w) (hs : HasCompactSupport w)
    (hT' : tsupport w ⊆ Ioo 1 T) :
    (∫ r in J, w r * coneIntegral S y (Y₀) (S.area.restrict U) r) =
      ∫ r in J, w r * (∫ x in U, exteriorPair K (Y₀) x ∂K.exteriorSlice r) := by
  let := S.area_compact_finite
  have hJ := hT'.trans (Ioo_subset_Ioo_right hT.le)
  have hY₀ : ContDiff ℝ 1 (Y₀) := hφ.smul (contDiff_id.sub contDiff_const)
  let Y (p : E) := testTail w ‖p-y‖ • (Y₀) p
  have hY : ContDiff ℝ 1 Y :=
    (radial_test_contDiff hw hs hJ y).smul hY₀
  have hz {x : E} (hx : x ∉ Metric.closedBall y T) : Y x = 0 := by
    have h : T < ‖x-y‖ := by simpa [Metric.mem_closedBall,dist_eq_norm] using hx
    have he : testTail w ‖x-y‖ = 0 := by
      unfold testTail
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro u hu
      exact notMem_support.mp fun h' ↦ (h.trans_le hu.1).not_ge (hT' (subset_tsupport w h')).2.le
    exact (congrArg (fun t : ℝ ↦ t • (Y₀) x) he).trans (zero_smul ℝ _)
  have hsub : tsupport Y ⊆ Metric.closedBall y T :=
    closure_minimal (fun x hx ↦ by_contra fun hn ↦ hx (hz hn)) Metric.isClosed_closedBall
  have hk : IsCompact (U ∩ S.position ⁻¹' tsupport Y) := by
    rw [show U ∩ S.position ⁻¹' tsupport Y =
        (U ∩ S.position ⁻¹' Metric.closedBall y T) ∩ S.position ⁻¹' tsupport Y by
      rw [inter_assoc,inter_eq_self_of_subset_right (preimage_mono hsub)]]
    exact hc.inter_right ((isClosed_tsupport _).preimage S.proper.continuous)
  have h₀ := firstVariation_on_open hU hY hk
  let f (x : M) := testTail w ((rad) x) * coneWork S (Y₀) x
  let g (x : M) := w ((rad) x) * ⟪K.gradient x,(Y₀) (S.position x)⟫_ℝ
  let D (x : M) := surfaceVarifoldDivergence Y (S.position x,S.tangentPlane x)
  let H (x : M) := ⟪S.meanCurvature x,Y (S.position x)⟫_ℝ
  have hZ := S.proper.isCompact_preimage (isCompact_closedBall y 2)
  have hD : IntegrableOn D U S.area := by
    apply Integrable.integrableOn
    have hd : Continuous D := (continuous_surfaceVarifoldDivergence hY).comp
      (S.proper.continuous.prodMk S.continuous_tangentPlane)
    apply hd.integrable_of_hasCompactSupport
    apply hZ.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hZ.isClosed
    intro x hx
    exact Metric.closedBall_subset_closedBall hT.le (hsub (by_contra fun h ↦
      hx (surfaceVarifoldDivergence_eq_zero_of_notMem_tsupport h)))
  have hH : IntegrableOn H U S.area := by
    apply Integrable.integrableOn
    have hh : Continuous H := S.continuous_meanCurvature.inner (hY.continuous.comp S.proper.continuous)
    apply hh.integrable_of_hasCompactSupport
    apply hZ.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hZ.isClosed
    intro x hx
    exact Metric.closedBall_subset_closedBall hT.le (by_contra fun h ↦
      hx (by unfold H; rw [hz h,inner_zero_right]))
  have he : (∫ x in U, f x - g x ∂S.area) = 0 := by
    have hq : (∫ x in U, D x + H x ∂S.area) = 0 := by
      rw [integral_add hD hH]
      exact add_eq_zero_iff_eq_neg.mpr h₀
    apply Eq.trans _ hq
    exact integral_congr_ae (Eventually.of_forall fun x ↦
      (shifted_divergence K hw hs hJ hφ z x).symm)
  have hρ : Continuous (rad) := (S.proper.continuous.sub continuous_const).norm
  have hgf : Continuous g :=
    (hw.comp hρ).mul (K.continuous_gradient.inner (hY₀.continuous.comp S.proper.continuous))
  have hgz (x) (hx : x ∉ (shell)) : g x = 0 := by
    have hx0 : w ((rad) x) = 0 := notMem_support.mp fun h ↦ hx (hJ (subset_tsupport w h))
    simp only [g,hx0,zero_mul]
  have hg : Integrable g S.area := by
    apply hgf.integrable_of_hasCompactSupport
    have hc := S.proper.isCompact_preimage (isCompact_closedBall y 2)
    refine hc.of_isClosed_subset isClosed_closure (closure_minimal ?_ hc.isClosed)
    exact fun x hx ↦ shell_subset_outer (S := S) (y := y) (by_contra fun hn ↦ hx (hgz x hn))
  have hf : Integrable f S.area := by
    apply (((testTail_contDiff hw hs hJ).continuous.comp hρ).mul
      (continuous_coneWork hY₀)).integrable_of_hasCompactSupport
    have hc := S.proper.isCompact_preimage (isCompact_closedBall y 2)
    refine hc.of_isClosed_subset isClosed_closure (closure_minimal ?_ hc.isClosed)
    intro x hx
    by_contra hn
    rw [mem_preimage,Metric.mem_closedBall,dist_eq_norm] at hn
    exact hx (show testTail w ‖S.position x-y‖ * coneWork S (Y₀) x = 0 by
      rw [testTail_zero (not_le.mp hn).le,zero_mul])
  rw [integral_sub hf.integrableOn hg.integrableOn] at he
  rw [(cone_layer hY₀ _ hw).2,(shell_exterior_flux K hU.measurableSet hY₀.continuous hw).2,
    setIntegral_eq_integral_of_forall_compl_eq_zero hgz]
  exact sub_eq_zero.mp he

include hφ in
private theorem shifted_localized_flux {U : Set M} (hU : IsOpen U)
    {T : ℝ} (hT : T < 2) (hc : IsCompact (U ∩ S.position ⁻¹' Metric.closedBall y T)) :
    ∀ᵐ r : ℝ, r ∈ Ioo 1 T →
      coneIntegral S y (Y₀) (S.area.restrict U) r = (∫ x in U, exteriorPair K (Y₀) x ∂K.exteriorSlice r) := by
  let := S.area_compact_finite
  have hY₀ : ContDiff ℝ 1 (Y₀) := hφ.smul (contDiff_id.sub contDiff_const)
  have hi : IntegrableOn (coneIntegral S y (Y₀) (S.area.restrict U)) J := by
    simpa using (cone_layer hY₀ (S := S) (y := y) (S.area.restrict U)
      (w := fun _ ↦ 1) continuous_const).1
  have hj : IntegrableOn ((fun r ↦ ∫ x in U, exteriorPair K (Y₀) x ∂K.exteriorSlice r)) J := by
    simpa using (shell_exterior_flux K hU.measurableSet hY₀.continuous (w := fun _ ↦ 1) continuous_const).1
  suffices ∀ᵐ r : ℝ, r ∈ Ioo 1 T →
      (coneIntegral S y (Y₀) (S.area.restrict U) - (fun r ↦ ∫ x in U, exteriorPair K (Y₀) x ∂K.exteriorSlice r)) r = 0 by
    exact this.mono fun _ h hr ↦ sub_eq_zero.mp (h hr)
  have hsub : Ioo (1:ℝ) T ⊆ J := Ioo_subset_Ioo_right hT.le
  apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((hi.sub hj).mono_set hsub).locallyIntegrableOn
  intro w hW hC hw
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := J) (by
    intro r hr
    rw [notMem_support.mp (show r ∉ support w from fun h ↦ hr (hsub (hw (subset_tsupport w h)))),
      zero_smul])]
  simp only [smul_eq_mul,Pi.sub_apply,mul_sub]
  rw [integral_sub (cone_layer hY₀ _ hW.continuous).1
    (shell_exterior_flux K hU.measurableSet hY₀.continuous hW.continuous).1,
    shifted_test K hφ z hU hT hc hW.continuous hC hw,sub_self]

open TopologicalSpace

include hφ in
private theorem shifted_simultaneous_flux :
    ∀ᵐ r ∂volume.restrict J, ∀ A Z : Set M, IsCompact A → IsCompact Z → Disjoint A Z →
      S.position ⁻¹' Metric.closedBall y r = A ∪ Z → ∃ U, IsOpen U ∧ A ⊆ U ∧ Disjoint U Z ∧
        (∫ x in A, coneWork S (Y₀) x ∂S.area) = (∫ x in U, exteriorPair K (Y₀) x ∂K.exteriorSlice r) := by
  let := (countable_countableBasis M).to_subtype
  have hf (s : Finset (countableBasis M)) (t : ℚ) :
      ∀ᵐ r : ℝ, (t:ℝ) < 2 →
        IsCompact (basisPatch s ∩ S.position ⁻¹' Metric.closedBall y t) →
        r ∈ Ioo 1 (t:ℝ) → coneIntegral S y (Y₀) (S.area.restrict (basisPatch s)) r =
          (∫ x in basisPatch s, exteriorPair K (Y₀) x ∂K.exteriorSlice r) := by
    by_cases h : (t:ℝ) < 2 ∧ IsCompact (basisPatch s ∩ S.position ⁻¹' Metric.closedBall y t)
    · exact (shifted_localized_flux K hφ z (open_basisPatch s) h.1 h.2).mono fun _ hr _ _ ↦ hr
    exact Eventually.of_forall fun _ ht hc ↦ (h ⟨ht,hc⟩).elim
  have hh := ae_all_iff.mpr (fun s ↦ ae_all_iff.mpr (hf s))
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae hh] with r hr hr'
  intro A Z ha hz hd he
  obtain ⟨s,t,h₁,h₂,hc,hA,hZ⟩ := patch_of_compact_split S.proper hr.2 ha hz hd he
  refine ⟨basisPatch s,open_basisPatch s,hA,hZ,?_⟩
  rw [← hr' s t h₂ hc ⟨hr.1,h₁⟩,coneIntegral,
    Measure.restrict_restrict (Metric.isClosed_closedBall.preimage S.proper.continuous).measurableSet,
    he,union_inter_distrib_right,inter_eq_self_of_subset_left hA,hZ.symm.inter_eq,union_empty]


end ProperImmersedSurfaceSlice
end LeanGeometry.Ilmanen1995
