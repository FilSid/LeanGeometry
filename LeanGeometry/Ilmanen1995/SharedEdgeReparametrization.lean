module

public import LeanGeometry.Ilmanen1995.SliceLength
public import LeanGeometry.Ilmanen1995.TriangulatedBoundary
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.ProjIcc

/-! # Reverse changes of parameter on a shared material edge -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal Topology

private theorem range_interval_curve {M : Type*} (p : ℝ → M) (I : Set ℝ) :
    range (fun t : I ↦ p t.val) = p '' I := by
  ext y
  exact ⟨fun ⟨t,ht⟩ ↦ ⟨t,t.property,ht⟩, fun ⟨t,ht,h⟩ ↦ ⟨⟨t,ht⟩,h⟩⟩

/-- Two embedded parametrizations of the same closed material edge, with
opposite endpoint labels, determine an orientation-reversing change of
parameter. Its extension by endpoint values is continuous on the real line. -/
public theorem exists_reverse_sharedEdge_reparam
    {M : Type*} [TopologicalSpace M] [T2Space M]
    {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {p q : ℝ → M} (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc c d))
    (hpInj : InjOn p (Icc a b)) (hqInj : InjOn q (Icc c d))
    (hSame : p '' Icc a b = q '' Icc c d) (hEnds : p a = q d ∧ p b = q c) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ StrictAntiOn φ (Icc a b) ∧
      φ a = d ∧ φ b = c ∧ φ '' Icc a b = Icc c d ∧ φ '' Ioo a b = Ioo c d ∧
      EqOn p (q ∘ φ) (Icc a b) := by
  let : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let : CompactSpace (Icc c d) := isCompact_iff_compactSpace.mp isCompact_Icc
  let P := hp.domRestrict.isClosedEmbedding hpInj.injective
  let Q := hq.domRestrict.isClosedEmbedding hqInj.injective
  have hRange : range (fun t : Icc a b ↦ p t.val) = range (fun t : Icc c d ↦ q t.val) := by
    rw [range_interval_curve, range_interval_curve, hSame]
  let eP := P.isEmbedding.toHomeomorph
  let eQ := Q.isEmbedding.toHomeomorph
  let e := (eP.trans (Homeomorph.setCongr hRange)).trans eQ.symm
  have hMap (t : Icc a b) : p t.val = q (e t).val := by
    have h := eQ.apply_symm_apply (Homeomorph.setCongr hRange (eP t))
    exact (congrArg Subtype.val h).symm
  let φ (t : ℝ) : ℝ := (e (projIcc a b hab.le t)).val
  have hCont : Continuous φ := continuous_subtype_val.comp (e.continuous.comp continuous_projIcc)
  have hφ (t : ℝ) (ht : t ∈ Icc a b) : φ t = (e ⟨t, ht⟩).val := by
    simp [φ,projIcc_of_mem hab.le ht]
  have hOther (t : ℝ) (ht : t ∈ Icc a b) : φ t ∈ Icc c d :=
    hφ t ht ▸ (e ⟨t,ht⟩).property
  have hComp : EqOn p (q ∘ φ) (Icc a b) := by
    intro t ht
    exact (hMap ⟨t,ht⟩).trans (congrArg q (hφ t ht).symm)
  have hLeft : φ a = d :=
    hqInj (hOther a (left_mem_Icc.mpr hab.le)) (right_mem_Icc.mpr hcd.le)
      ((hComp (left_mem_Icc.mpr hab.le)).symm.trans hEnds.1)
  have hRight : φ b = c :=
    hqInj (hOther b (right_mem_Icc.mpr hab.le)) (left_mem_Icc.mpr hcd.le)
      ((hComp (right_mem_Icc.mpr hab.le)).symm.trans hEnds.2)
  have hInj : InjOn φ (Icc a b) := by
    intro x hx y hy h
    exact hpInj hx hy ((hComp hx).trans ((congrArg q h).trans (hComp hy).symm))
  have hAnti : StrictAntiOn φ (Icc a b) :=
    hCont.continuousOn.strictAntiOn_of_injOn_Icc hab.le (by simpa [hLeft,hRight] using hcd.le) hInj
  have hImage : φ '' Icc a b = Icc c d := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨t,ht,rfl⟩
      exact hOther t ht
    · intro y hy
      let t := e.symm ⟨y,hy⟩
      refine ⟨t.val,t.property,?_⟩
      rw [hφ t.val t.property]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨y,hy⟩)
  have hInterior : φ '' Ioo a b = Ioo c d := by
    refine subset_antisymm ?_ ?_
    · rintro y ⟨t,ht,rfl⟩
      have ht' : t ∈ Icc a b := Ioo_subset_Icc_self ht
      exact ⟨hRight ▸ hAnti ht' (right_mem_Icc.mpr hab.le) ht.2,
        hLeft ▸ hAnti (left_mem_Icc.mpr hab.le) ht' ht.1⟩
    · intro y hy
      obtain ⟨t,ht,rfl⟩ := hImage ▸ (show y ∈ Icc c d from Ioo_subset_Icc_self hy)
      have hta : t ≠ a := by
        rintro rfl
        exact hy.2.ne hLeft
      have htb : t ≠ b := by
        rintro rfl
        exact hy.1.ne' hRight
      exact ⟨t,⟨lt_of_le_of_ne ht.1 hta.symm,lt_of_le_of_ne ht.2 htb⟩,rfl⟩
  exact ⟨φ,hCont,hAnti,hLeft,hRight,hImage,hInterior,hComp⟩

/-- A locally invertible scalar observation of the target edge promotes the
continuous change of parameter to a smooth one near the point. -/
public theorem contDiffAt_sharedEdge_reparam_of_scalar {n : WithTop ℕ∞} (hn : n ≠ 0)
    {u v φ : ℝ → ℝ} {t : ℝ} (hφ : ContinuousAt φ t)
    (hu : ContDiffAt ℝ n u t) (hv : ContDiffAt ℝ n v (φ t))
    (hVel : deriv v (φ t) ≠ 0) (hEq : u =ᶠ[𝓝 t] v ∘ φ) :
    ContDiffAt ℝ n φ t := by
  let L := (LinearEquiv.smulOfNeZero ℝ ℝ (deriv v (φ t)) hVel).toContinuousLinearEquiv
  have hvD : HasFDerivAt v (L : ℝ →L[ℝ] ℝ) (φ t) := by
    have hD := (hv.differentiableAt hn).hasDerivAt.hasFDerivAt
    convert hD using 1
    apply ContinuousLinearMap.ext
    intro s
    simp [L,LinearEquiv.smulOfNeZero_apply,smul_eq_mul,mul_comm]
  let e := hv.toOpenPartialHomeomorph v hvD hn
  have hSrc : φ t ∈ e.source := hv.mem_toOpenPartialHomeomorph_source hvD hn
  have hvu : v (φ t) = u t := hEq.eq_of_nhds.symm
  have hTarg : u t ∈ e.target := hvu ▸ e.map_source hSrc
  have hBack : e.symm (u t) = φ t := hvu ▸ e.left_inv hSrc
  have hCInv : ContDiffAt ℝ n e.symm (u t) :=
    e.contDiffAt_symm hTarg (hBack.symm ▸ hvD) (hBack.symm ▸ hv)
  apply (hCInv.comp t hu).congr_of_eventuallyEq
  filter_upwards [hEq,hφ.preimage_mem_nhds (e.open_source.mem_nhds hSrc)] with s hs hsφ
  change φ s = e.symm (u s)
  rw [hs]
  exact (e.left_inv hsφ).symm

section Regular

variable {M E : Type*} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A shared regular immersed edge admits a smooth reversing
reparametrization on its interior. An ambient linear observation of
the actual edge velocity provides the local inverse. -/
public theorem exists_smooth_reverse_sharedEdge_reparam
    {n : WithTop ℕ∞} (hn : n ≠ 0) {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {p q : ℝ → M} (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc c d))
    (hpInj : InjOn p (Icc a b)) (hqInj : InjOn q (Icc c d))
    (hSame : p '' Icc a b = q '' Icc c d) (hEnds : p a = q d ∧ p b = q c)
    (F : M → E)
    (hpF : ContDiffOn ℝ n (F ∘ p) (Ioo a b)) (hqF : ContDiffOn ℝ n (F ∘ q) (Ioo c d))
    (hpVel : ∀ t ∈ Ioo a b, deriv (F ∘ p) t ≠ 0)
    (hqVel : ∀ t ∈ Ioo c d, deriv (F ∘ q) t ≠ 0) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ StrictAntiOn φ (Icc a b) ∧
      φ a = d ∧ φ b = c ∧ φ '' Icc a b = Icc c d ∧ φ '' Ioo a b = Ioo c d ∧
      EqOn p (q ∘ φ) (Icc a b) ∧ ContDiffOn ℝ n φ (Ioo a b) ∧
      ∀ t ∈ Ioo a b, deriv φ t < 0 := by
  obtain ⟨φ,hCont,hAnti,hLeft,hRight,hClosed,hOpen,hEq⟩ :=
    exists_reverse_sharedEdge_reparam hab hcd hp hq hpInj hqInj hSame hEnds
  have hOpenMap : MapsTo φ (Ioo a b) (Ioo c d) := image_subset_iff.mp hOpen.subset
  have hNear (t : ℝ) (ht : t ∈ Ioo a b) : F ∘ p =ᶠ[𝓝 t] (F ∘ q) ∘ φ := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact congrArg F (hEq (Ioo_subset_Icc_self hs))
  have hSmooth (t : ℝ) (ht : t ∈ Ioo a b) : ContDiffAt ℝ n φ t := by
    have hs := hOpenMap ht
    have hpc := (hpF t ht).contDiffAt (Ioo_mem_nhds ht.1 ht.2)
    have hqc := (hqF (φ t) hs).contDiffAt (Ioo_mem_nhds hs.1 hs.2)
    let v := deriv (F ∘ q) (φ t)
    let L := innerSL ℝ v
    have hDer := L.hasFDerivAt.comp_hasDerivAt (φ t) (hqc.differentiableAt hn).hasDerivAt
    have hObs : deriv (L ∘ (F ∘ q)) (φ t) ≠ 0 := by
      rw [hDer.deriv]
      change innerSL ℝ v v ≠ 0
      rw [innerSL_apply_apply,real_inner_self_eq_norm_sq]
      exact pow_ne_zero _ (norm_ne_zero_iff.mpr (hqVel (φ t) hs))
    exact contDiffAt_sharedEdge_reparam_of_scalar hn hCont.continuousAt
      (L.contDiff.contDiffAt.comp t hpc) (L.contDiff.contDiffAt.comp (φ t) hqc) hObs
      ((hNear t ht).fun_comp L)
  refine ⟨φ,hCont,hAnti,hLeft,hRight,hClosed,hOpen,hEq,
    fun t ht ↦ (hSmooth t ht).contDiffWithinAt,fun t ht ↦ ?_⟩
  have hs := hOpenMap ht
  have hqc := (hqF (φ t) hs).contDiffAt (Ioo_mem_nhds hs.1 hs.2)
  have hComp := (hqc.differentiableAt hn).hasDerivAt.scomp t
    ((hSmooth t ht).differentiableAt hn).hasDerivAt
  have hVel : deriv φ t ≠ 0 := by
    intro h
    exact hpVel t ht (by rw [(hNear t ht).deriv_eq,hComp.deriv,h,zero_smul])
  have hAnti' := hAnti.antitoneOn.derivWithin_nonpos (x := t)
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)] at hAnti'
  exact lt_of_le_of_ne hAnti' hVel

/-- Both regular traversals give the same induced material arclength
measure on the shared edge, including the endpoints. -/
public theorem map_withDensity_arclength_eq_of_reverse_sharedEdge
    [MeasurableSpace M] {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {p q : ℝ → M} (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc c d))
    (hpInj : InjOn p (Icc a b)) (hqInj : InjOn q (Icc c d))
    (hpM : Measurable p) (hqM : Measurable q)
    (hSame : p '' Icc a b = q '' Icc c d) (hEnds : p a = q d ∧ p b = q c)
    (F : M → E)
    (hpF : ContDiffOn ℝ 1 (F ∘ p) (Ioo a b)) (hqF : ContDiffOn ℝ 1 (F ∘ q) (Ioo c d))
    (hpVel : ∀ t ∈ Ioo a b, deriv (F ∘ p) t ≠ 0)
    (hqVel : ∀ t ∈ Ioo c d, deriv (F ∘ q) t ≠ 0) :
    ((volume.restrict (Icc a b)).withDensity (fun t ↦ ENNReal.ofReal ‖deriv (F ∘ p) t‖)).map p =
    ((volume.restrict (Icc c d)).withDensity (fun t ↦ ENNReal.ofReal ‖deriv (F ∘ q) t‖)).map q := by
  obtain ⟨φ,_,hAnti,_,_,_,hImage,hEq,hDiff,_⟩ :=
    exists_smooth_reverse_sharedEdge_reparam one_ne_zero hab hcd hp hq hpInj hqInj
      hSame hEnds F hpF hqF hpVel hqVel
  have hMaps : MapsTo φ (Ioo a b) (Ioo c d) := image_subset_iff.mp hImage.subset
  rw [← restrict_Ioo_eq_restrict_Icc, ← restrict_Ioo_eq_restrict_Icc]
  exact map_withDensity_curve_length_reparam hpM hqM (F ∘ p) (F ∘ q) measurableSet_Ioo
    φ (hAnti.injOn.mono Ioo_subset_Icc_self) hImage
    (fun t ht ↦ ((hDiff t ht).contDiffAt (Ioo_mem_nhds ht.1 ht.2)).differentiableAt_one)
    (fun _ ht ↦ ((hqF _ (hMaps ht)).contDiffAt (isOpen_Ioo.mem_nhds (hMaps ht))).differentiableAt_one)
    (fun _ ht ↦ by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with _ hs
      exact congrArg F (hEq (Ioo_subset_Icc_self hs)))
    (fun _ ht ↦ hEq (Ioo_subset_Icc_self ht))

end Regular

section Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For a decreasing smooth change of parameter the curvature vector
is unchanged. An opposite conormal therefore changes the sign of the
signed geodesic density, which also carries the absolute Jacobian. -/
public theorem signedGeodesicEdgeDensity_reverse_reparam
    {S T : Set ℝ} (hS : IsOpen S) (hT : IsOpen T)
    {γ₁ γ₂ n₁ n₂ : ℝ → E} {φ : ℝ → ℝ}
    (hMap : MapsTo φ S T) (hDiff : DifferentiableOn ℝ φ S)
    (hNeg : ∀ t ∈ S, deriv φ t < 0)
    (hγ₂ : ContDiffOn ℝ 2 γ₂ T) (hVel : ∀ t ∈ T, deriv γ₂ t ≠ 0)
    (hCurve : EqOn γ₁ (γ₂ ∘ φ) S)
    (hNormal : EqOn n₁ (fun t ↦ -n₂ (φ t)) S) {t : ℝ} (ht : t ∈ S) :
    signedGeodesicEdgeDensity γ₁ n₁ t =
      -( |deriv φ t| * signedGeodesicEdgeDensity γ₂ n₂ (φ t)) := by
  have hφ (u : ℝ) (hu : u ∈ S) : DifferentiableAt ℝ φ u :=
    (hDiff u hu).differentiableAt (hS.mem_nhds hu)
  have hγ (u : ℝ) (hu : u ∈ S) : DifferentiableAt ℝ γ₂ (φ u) :=
    ((hγ₂ (φ u) (hMap hu)).contDiffAt (hT.mem_nhds (hMap hu))).differentiableAt (by norm_num)
  have hDer (u : ℝ) (hu : u ∈ S) : deriv γ₁ u = deriv φ u • deriv γ₂ (φ u) := by
    have hEq : γ₁ =ᶠ[𝓝 u] γ₂ ∘ φ := by
      filter_upwards [hS.mem_nhds hu] with s hs
      exact hCurve hs
    exact hEq.deriv_eq.trans (((hγ u hu).hasDerivAt.scomp u (hφ u hu).hasDerivAt).deriv)
  let V (u : ℝ) := NormedSpace.normalize (deriv γ₂ u)
  have hγ' : ContDiffOn ℝ 1 (deriv γ₂) T :=
    ((contDiffOn_succ_iff_deriv_of_isOpen hT).mp hγ₂).2.2
  have hV : ContDiffOn ℝ 1 V T := by
    have hNorm := hγ'.norm ℝ hVel
    exact (hNorm.inv (fun u hu ↦ norm_ne_zero_iff.mpr (hVel u hu))).smul hγ'
  have hV' : DifferentiableAt ℝ V (φ t) :=
    ((hV _ (hMap ht)).contDiffAt (hT.mem_nhds (hMap ht))).differentiableAt_one
  have hTangent : (fun u ↦ NormedSpace.normalize (deriv γ₁ u)) =ᶠ[𝓝 t] -(V ∘ φ) := by
    filter_upwards [hS.mem_nhds ht] with u hu
    rw [hDer u hu, NormedSpace.normalize_smul_of_neg (hNeg u hu)]
    rfl
  have hTD : deriv (fun u ↦ NormedSpace.normalize (deriv γ₁ u)) t =
      (-deriv φ t) • deriv V (φ t) := by
    rw [hTangent.deriv_eq, deriv.neg,
      (hV'.hasDerivAt.scomp t (hφ t ht).hasDerivAt).deriv, neg_smul]
  have hSpeed : ‖deriv γ₁ t‖ = |deriv φ t| * ‖deriv γ₂ (φ t)‖ := by
    rw [hDer t ht,norm_smul,Real.norm_eq_abs]
  have hK : curveCurvatureVector γ₁ t = curveCurvatureVector γ₂ (φ t) := by
    unfold curveCurvatureVector
    rw [hSpeed,hTD,← abs_of_neg (hNeg t ht),mul_inv_rev,smul_smul,mul_assoc,
      inv_mul_cancel₀ (abs_ne_zero.mpr (hNeg t ht).ne),mul_one]
  rw [signedGeodesicEdgeDensity,geodesicCurvature,hK,hNormal ht,inner_neg_right,hSpeed]
  unfold signedGeodesicEdgeDensity geodesicCurvature
  ring

/-- For two genuine regular material traversals of one shared edge, the
opposite inward conormals make their signed geodesic curvature integrals
cancel. The change of parameter is obtained from the edge geometry. -/
public theorem integral_signedGeodesicEdgeDensity_cancel_of_reverse_sharedEdge
    {M : Type*} [TopologicalSpace M] [T2Space M]
    {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {p q : ℝ → M} (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc c d))
    (hpInj : InjOn p (Icc a b)) (hqInj : InjOn q (Icc c d))
    (hSame : p '' Icc a b = q '' Icc c d) (hEnds : p a = q d ∧ p b = q c)
    (F : M → E)
    (hpF : ContDiffOn ℝ 2 (F ∘ p) (Ioo a b)) (hqF : ContDiffOn ℝ 2 (F ∘ q) (Ioo c d))
    (hpVel : ∀ t ∈ Ioo a b, deriv (F ∘ p) t ≠ 0)
    (hqVel : ∀ t ∈ Ioo c d, deriv (F ∘ q) t ≠ 0)
    (n₁ n₂ : ℝ → E)
    (hNormal : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo c d, p s = q t → n₁ s = -n₂ t) :
    (∫ t in a..b, signedGeodesicEdgeDensity (F ∘ p) n₁ t) =
      -(∫ t in c..d, signedGeodesicEdgeDensity (F ∘ q) n₂ t) := by
  obtain ⟨φ,_,hAnti,_,_,_,hImage,hEq,hC,hNeg⟩ :=
    exists_smooth_reverse_sharedEdge_reparam (by norm_num) hab hcd hp hq hpInj hqInj
      hSame hEnds F hpF hqF hpVel hqVel
  have hMaps : MapsTo φ (Ioo a b) (Ioo c d) := image_subset_iff.mp hImage.subset
  have hDiff := hC.differentiableOn (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  let f := signedGeodesicEdgeDensity (F ∘ q) n₂
  have hJac := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure ℝ) measurableSet_Ioo
    (fun t ht ↦ (hDiff t ht).hasFDerivWithinAt) (hAnti.injOn.mono Ioo_subset_Icc_self) f
  rw [hImage] at hJac
  rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hcd.le,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo,show
      (∫ t in Ioo c d, signedGeodesicEdgeDensity (F ∘ q) n₂ t) = ∫ t in Ioo c d, f t from rfl,
    hJac,← integral_neg]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have hComp : EqOn (F ∘ p) ((F ∘ q) ∘ φ) (Ioo a b) :=
    fun u hu ↦ congrArg F (hEq (Ioo_subset_Icc_self hu))
  have hN : EqOn n₁ (fun u ↦ -n₂ (φ u)) (Ioo a b) :=
    fun u hu ↦ hNormal u hu (φ u) (hMaps hu) (hEq (Ioo_subset_Icc_self hu))
  rw [signedGeodesicEdgeDensity_reverse_reparam isOpen_Ioo isOpen_Ioo hMaps hDiff hNeg hqF
    hqVel hComp hN ht]
  have hD := derivWithin_of_isOpen (f := φ) isOpen_Ioo ht
  change _ = -( |(fderivWithin ℝ φ (Ioo a b) t).toLinearMap.det| * f (φ t))
  rw [LinearMap.det_ring]
  exact congrArg (fun r : ℝ ↦ -( |r| * f (φ t))) hD.symm

end Curvature

end LeanGeometry.Ilmanen1995
