module

public import LeanGeometry.Ilmanen1995.BoundaryPeriodEdges
public import LeanGeometry.Ilmanen1995.SharedEdgeConormal
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Module

/-! # Signed geodesic curvature through a nonlinear period subdivision -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped BigOperators ContDiff InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem deriv_eq_smul_of_curve_reparam
    {S T : Set ℝ} (hS : IsOpen S) (hT : IsOpen T)
    {γ₁ γ₂ : ℝ → E} {φ : ℝ → ℝ}
    (hMap : MapsTo φ S T) (hDiff : DifferentiableOn ℝ φ S)
    (hγ₂ : DifferentiableOn ℝ γ₂ T) (hCurve : EqOn γ₁ (γ₂ ∘ φ) S) {t : ℝ} (ht : t ∈ S) :
    deriv γ₁ t = deriv φ t • deriv γ₂ (φ t) := by
  have hEq : γ₁ =ᶠ[𝓝 t] γ₂ ∘ φ := by
    filter_upwards [hS.mem_nhds ht] with s hs
    exact hCurve hs
  exact hEq.deriv_eq.trans ((((hγ₂ _ (hMap ht)).differentiableAt (hT.mem_nhds (hMap ht))).hasDerivAt.scomp t
    ((hDiff t ht).differentiableAt (hS.mem_nhds ht)).hasDerivAt).deriv)

private theorem contDiffOn_normalize_deriv_of_regular
    {U : Set ℝ} (hU : IsOpen U) {γ : ℝ → E} (hγ : ContDiffOn ℝ 2 γ U)
    (hVel : ∀ t ∈ U, deriv γ t ≠ 0) :
    ContDiffOn ℝ 1 (fun t ↦ NormedSpace.normalize (deriv γ t)) U := by
  have hd : ContDiffOn ℝ 1 (deriv γ) U :=
    ((contDiffOn_succ_iff_deriv_of_isOpen hU).mp hγ).2.2
  exact ((hd.norm ℝ hVel).inv (fun t ht ↦ norm_ne_zero_iff.mpr (hVel t ht))).smul hd

/-- An increasing differentiable change of parameter preserves curvature
and multiplies signed geodesic curvature density by its positive derivative. -/
public theorem signedGeodesicEdgeDensity_pos_reparam
    {S T : Set ℝ} (hS : IsOpen S) (hT : IsOpen T)
    {γ₁ γ₂ n₁ n₂ : ℝ → E} {φ : ℝ → ℝ}
    (hMap : MapsTo φ S T) (hDiff : DifferentiableOn ℝ φ S)
    (hPos : ∀ t ∈ S, 0 < deriv φ t)
    (hγ₂ : ContDiffOn ℝ 2 γ₂ T) (hVel : ∀ t ∈ T, deriv γ₂ t ≠ 0)
    (hCurve : EqOn γ₁ (γ₂ ∘ φ) S) (hNormal : EqOn n₁ (n₂ ∘ φ) S)
    {t : ℝ} (ht : t ∈ S) :
    signedGeodesicEdgeDensity γ₁ n₁ t =
      deriv φ t * signedGeodesicEdgeDensity γ₂ n₂ (φ t) := by
  have hDer (u : ℝ) (hu : u ∈ S) : deriv γ₁ u = deriv φ u • deriv γ₂ (φ u) :=
    deriv_eq_smul_of_curve_reparam hS hT hMap hDiff (hγ₂.differentiableOn (by norm_num)) hCurve hu
  let V (u : ℝ) := NormedSpace.normalize (deriv γ₂ u)
  have hV' : DifferentiableAt ℝ V (φ t) :=
    (((contDiffOn_normalize_deriv_of_regular hT hγ₂ hVel) _ (hMap ht)).contDiffAt
      (hT.mem_nhds (hMap ht))).differentiableAt_one
  have hTangent : (fun u ↦ NormedSpace.normalize (deriv γ₁ u)) =ᶠ[𝓝 t] V ∘ φ := by
    filter_upwards [hS.mem_nhds ht] with u hu
    rw [hDer u hu, NormedSpace.normalize_smul_of_pos (hPos u hu)]
    rfl
  have hTD : deriv (fun u ↦ NormedSpace.normalize (deriv γ₁ u)) t = deriv φ t • deriv V (φ t) := by
    rw [hTangent.deriv_eq, (hV'.hasDerivAt.scomp t
      ((hDiff t ht).differentiableAt (hS.mem_nhds ht)).hasDerivAt).deriv]
  have hSpeed : ‖deriv γ₁ t‖ = deriv φ t * ‖deriv γ₂ (φ t)‖ := by
    rw [hDer t ht, norm_smul, Real.norm_eq_abs, abs_of_pos (hPos t ht)]
  have hK : curveCurvatureVector γ₁ t = curveCurvatureVector γ₂ (φ t) := by
    unfold curveCurvatureVector
    rw [hSpeed, hTD, mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ (hPos t ht).ne', mul_one]
  rw [signedGeodesicEdgeDensity, geodesicCurvature, hK, hNormal ht, hSpeed]
  unfold signedGeodesicEdgeDensity geodesicCurvature
  simp only [comp_apply]
  ring

/-- An increasing angular lift between two regular ambient edge paths is
C² on the open edge and has strictly positive derivative. Local scalar
observations with nonzero speed provide the required inverse. -/
public theorem image_Ioo_and_contDiffOn_and_deriv_pos_of_increasing_regular_reparam
    {a b c d : ℝ} (hab : a < b)
    {γ₁ γ₂ : ℝ → E} {φ : ℝ → ℝ}
    (hCont : ContinuousOn φ (Icc a b)) (hMono : StrictMonoOn φ (Icc a b))
    (hLeft : φ a = c) (hRight : φ b = d)
    (hγ₁ : ContDiffOn ℝ 2 γ₁ (Ioo a b)) (hγ₂ : ContDiffOn ℝ 2 γ₂ (Ioo c d))
    (hVel₁ : ∀ t ∈ Ioo a b, deriv γ₁ t ≠ 0) (hVel₂ : ∀ t ∈ Ioo c d, deriv γ₂ t ≠ 0)
    (hCurve : EqOn γ₁ (γ₂ ∘ φ) (Ioo a b)) :
    φ '' Ioo a b = Ioo c d ∧ ContDiffOn ℝ 2 φ (Ioo a b) ∧ ∀ t ∈ Ioo a b, 0 < deriv φ t := by
  have hImage : φ '' Ioo a b = Ioo c d := by
    rw [hCont.image_Ioo_of_strictMonoOn hab.le hMono, hLeft, hRight]
  have hMap : MapsTo φ (Ioo a b) (Ioo c d) := image_subset_iff.mp hImage.subset
  have hSmooth : ContDiffOn ℝ 2 φ (Ioo a b) := by
    intro t ht
    have hs := hMap ht
    have hφ := (hCont t (Ioo_subset_Icc_self ht)).continuousAt (Icc_mem_nhds ht.1 ht.2)
    have h1 := (hγ₁ t ht).contDiffAt (Ioo_mem_nhds ht.1 ht.2)
    have h2 := (hγ₂ (φ t) hs).contDiffAt (Ioo_mem_nhds hs.1 hs.2)
    let v := deriv γ₂ (φ t)
    let L := innerSL ℝ v
    have hDer := L.hasFDerivAt.comp_hasDerivAt (φ t) (h2.differentiableAt (by norm_num)).hasDerivAt
    have hObs : deriv (L ∘ γ₂) (φ t) ≠ 0 := by
      rw [hDer.deriv]
      change innerSL ℝ v v ≠ 0
      rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
      exact pow_ne_zero _ (norm_ne_zero_iff.mpr (hVel₂ (φ t) hs))
    apply (contDiffAt_sharedEdge_reparam_of_scalar (by norm_num) hφ
      (L.contDiff.contDiffAt.comp t h1) (L.contDiff.contDiffAt.comp (φ t) h2) hObs ?_).contDiffWithinAt
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact congrArg L (hCurve hu)
  refine ⟨hImage,hSmooth,fun t ht ↦ ?_⟩
  have hNZ : deriv φ t ≠ 0 := by
    intro hZero
    have hDer := deriv_eq_smul_of_curve_reparam isOpen_Ioo isOpen_Ioo hMap
      (hSmooth.differentiableOn (by norm_num)) (hγ₂.differentiableOn (by norm_num)) hCurve ht
    exact hVel₁ t ht (by rw [hDer,hZero,zero_smul])
  have hNN := hMono.monotoneOn.derivWithin_nonneg (x := t)
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)] at hNN
  exact lt_of_le_of_ne hNN hNZ.symm

/-- The signed geodesic curvature integral is invariant under an increasing
regular angular lift with the correct endpoints and conormal. -/
public theorem integral_signedGeodesicEdgeDensity_increasing_reparam
    {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {γ₁ γ₂ n₁ n₂ : ℝ → E} {φ : ℝ → ℝ}
    (hCont : ContinuousOn φ (Icc a b)) (hMono : StrictMonoOn φ (Icc a b))
    (hLeft : φ a = c) (hRight : φ b = d)
    (hγ₁ : ContDiffOn ℝ 2 γ₁ (Ioo a b)) (hγ₂ : ContDiffOn ℝ 2 γ₂ (Ioo c d))
    (hVel₁ : ∀ t ∈ Ioo a b, deriv γ₁ t ≠ 0) (hVel₂ : ∀ t ∈ Ioo c d, deriv γ₂ t ≠ 0)
    (hCurve : EqOn γ₁ (γ₂ ∘ φ) (Ioo a b)) (hNormal : EqOn n₁ (n₂ ∘ φ) (Ioo a b)) :
    (∫ t in a..b, signedGeodesicEdgeDensity γ₁ n₁ t) =
      ∫ t in c..d, signedGeodesicEdgeDensity γ₂ n₂ t := by
  obtain ⟨hImage,hSmooth,hPos⟩ := image_Ioo_and_contDiffOn_and_deriv_pos_of_increasing_regular_reparam
    hab hCont hMono hLeft hRight hγ₁ hγ₂ hVel₁ hVel₂ hCurve
  have hMaps : MapsTo φ (Ioo a b) (Ioo c d) := image_subset_iff.mp hImage.subset
  have hDiff := hSmooth.differentiableOn (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  let f := signedGeodesicEdgeDensity γ₂ n₂
  have hJac := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure ℝ) measurableSet_Ioo
    (fun t ht ↦ (hDiff t ht).hasFDerivWithinAt) (hMono.injOn.mono Ioo_subset_Icc_self) f
  rw [hImage] at hJac
  rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hcd.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
    show (∫ t in Ioo c d, signedGeodesicEdgeDensity γ₂ n₂ t) = ∫ t in Ioo c d, f t from rfl, hJac]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  rw [signedGeodesicEdgeDensity_pos_reparam isOpen_Ioo isOpen_Ioo hMaps hDiff hPos hγ₂ hVel₂
    hCurve hNormal ht]
  change deriv φ t * f (φ t) = |(fderivWithin ℝ φ (Ioo a b) t).toLinearMap.det| * f (φ t)
  rw [LinearMap.det_ring]
  change deriv φ t * f (φ t) = |derivWithin φ (Ioo a b) t| * f (φ t)
  rw [derivWithin_of_isOpen isOpen_Ioo ht, abs_of_pos (hPos t ht)]

private theorem integral_signedGeodesicEdgeDensity_congr_Ioo
    {a b : ℝ} (hab : a ≤ b) {γ₁ γ₂ n₁ n₂ : ℝ → E}
    (hγ : EqOn γ₁ γ₂ (Ioo a b)) (hn : EqOn n₁ n₂ (Ioo a b)) :
    (∫ t in a..b, signedGeodesicEdgeDensity γ₁ n₁ t) =
      ∫ t in a..b, signedGeodesicEdgeDensity γ₂ n₂ t := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have hNear (s : ℝ) (hs : s ∈ Ioo a b) : γ₁ =ᶠ[𝓝 s] γ₂ :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) (fun _ hu ↦ hγ hu)
  have hT : (fun s ↦ NormedSpace.normalize (deriv γ₁ s)) =ᶠ[𝓝 t]
      fun s ↦ NormedSpace.normalize (deriv γ₂ s) :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht)
      (fun s hs ↦ congrArg NormedSpace.normalize (hNear s hs).deriv_eq)
  simp only [signedGeodesicEdgeDensity, geodesicCurvature, curveCurvatureVector,
    (hNear t ht).deriv_eq, hT.deriv_eq, hn ht]

/-- A regular decreasing angular lift gives the negative of the forward
signed curvature integral when the induced conormal is reversed. -/
public theorem integral_signedGeodesicEdgeDensity_decreasing_reparam
    {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {γ₁ γ₂ n₁ n₂ : ℝ → E} {φ : ℝ → ℝ}
    (hCont : ContinuousOn φ (Icc a b)) (hAnti : StrictAntiOn φ (Icc a b))
    (hLeft : φ a = d) (hRight : φ b = c)
    (hγ₁ : ContDiffOn ℝ 2 γ₁ (Ioo a b)) (hγ₂ : ContDiffOn ℝ 2 γ₂ (Ioo c d))
    (hVel₁ : ∀ t ∈ Ioo a b, deriv γ₁ t ≠ 0) (hVel₂ : ∀ t ∈ Ioo c d, deriv γ₂ t ≠ 0)
    (hCurve : EqOn γ₁ (γ₂ ∘ φ) (Ioo a b)) (hNormal : EqOn n₁ (fun t ↦ -n₂ (φ t)) (Ioo a b)) :
    (∫ t in a..b, signedGeodesicEdgeDensity γ₁ n₁ t) =
      -(∫ t in c..d, signedGeodesicEdgeDensity γ₂ n₂ t) := by
  have hSame : φ '' Icc a b = id '' Icc c d := by
    rw [hCont.image_Icc_of_antitoneOn hab.le hAnti.antitoneOn, hRight, hLeft, image_id]
  have hVelφ (t : ℝ) (ht : t ∈ Ioo a b) : deriv (γ₂ ∘ φ) t ≠ 0 := by
    have hNear : γ₁ =ᶠ[𝓝 t] γ₂ ∘ φ := Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) (fun _ hu ↦ hCurve hu)
    exact hNear.deriv_eq ▸ hVel₁ t ht
  rw [integral_signedGeodesicEdgeDensity_congr_Ioo hab.le hCurve (fun _ _ ↦ rfl)]
  exact integral_signedGeodesicEdgeDensity_cancel_of_reverse_sharedEdge hab hcd
    hCont continuousOn_id hAnti.injOn (injective_id.injOn) hSame ⟨hLeft,hRight⟩ γ₂
    (hγ₁.congr hCurve.symm) hγ₂ hVelφ hVel₂ n₁ n₂
    (fun s hs t _ hst ↦ by simpa only [id_eq, hst] using hNormal hs)

/-- A continuous moving frame on a regular ambient edge has continuous
induced unit conormal, including at the endpoints of a closed subarc. -/
public theorem continuousOn_orientedEdgeConormal_of_regular
    {U : Set ℝ} (hU : IsOpen U) {γ U₁ V₁ : ℝ → E}
    (hγ : ContDiffOn ℝ 2 γ U) (hVel : ∀ t ∈ U, deriv γ t ≠ 0)
    (hU₁ : ContinuousOn U₁ U) (hV₁ : ContinuousOn V₁ U) :
    ContinuousOn (orientedEdgeConormal γ U₁ V₁) U := by
  have hNorm := (contDiffOn_normalize_deriv_of_regular hU hγ hVel).continuousOn
  exact ((hNorm.inner hV₁).neg.smul hU₁).add ((hNorm.inner hU₁).smul hV₁)

/-- A regular C² period with a continuous conormal has integrable signed
geodesic curvature on every closed parameter interval in its domain. -/
public theorem intervalIntegrable_signedGeodesicEdgeDensity_of_regular
    {U : Set ℝ} (hU : IsOpen U) {γ n : ℝ → E} {a b : ℝ} (hAB : (uIcc a b) ⊆ U)
    (hγ : ContDiffOn ℝ 2 γ U) (hVel : ∀ t ∈ U, deriv γ t ≠ 0)
    (hn : ContinuousOn n (uIcc a b)) :
    IntervalIntegrable (signedGeodesicEdgeDensity γ n) volume a b := by
  have hD := (hγ.continuousOn_deriv_of_isOpen hU (by norm_num)).mono hAB
  have hN := ((contDiffOn_normalize_deriv_of_regular hU hγ hVel).continuousOn_deriv_of_isOpen
    hU le_rfl).mono hAB
  have hInv : ContinuousOn (fun t ↦ ‖deriv γ t‖⁻¹) (uIcc a b) :=
    hD.norm.inv₀ (fun t ht ↦ norm_ne_zero_iff.mpr (hVel t (hAB ht)))
  have hDensity : ContinuousOn (signedGeodesicEdgeDensity γ n) (uIcc a b) :=
    ((hInv.smul hN).inner hn).mul hD.norm
  exact hDensity.intervalIntegrable

/-- A positive reparametrization preserves the conormal computed in two
positive frames of the same material differential. The target path may
use its own ambient extension along the seam. -/
public theorem frameLeftTurn_normalize_deriv_eq_of_positive_material_reparam
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {F : Z → E} {q : ℝ → Z} {γ₁ γ₂ : ℝ → E} {φ : ℝ → ℝ}
    {S T : Set ℝ} (hS : IsOpen S) (hT : IsOpen T)
    (hMap : MapsTo φ S T) (hDiff : DifferentiableOn ℝ φ S)
    (hPos : ∀ u ∈ S, 0 < deriv φ u) (hγ₂ : DifferentiableOn ℝ γ₂ T)
    (hCurve : EqOn γ₁ (γ₂ ∘ φ) S) {t : ℝ} (ht : t ∈ S)
    (hγ₂local : γ₂ =ᶠ[𝓝 (φ t)] F ∘ q)
    (hF : DifferentiableAt ℝ F (q (φ t))) (hq : DifferentiableAt ℝ q (φ t))
    (hImm : Injective (fderiv ℝ F (q (φ t)))) (a b c : Module.Basis (Fin 2) ℝ Z)
    (hb : Orthonormal ℝ (fun j ↦ fderiv ℝ F (q (φ t)) (b j)))
    (hc : Orthonormal ℝ (fun j ↦ fderiv ℝ F (q (φ t)) (c j)))
    (hbPos : 0 < b.det a) (hcPos : 0 < c.det a) :
    let L := fderiv ℝ F (q (φ t))
    frameLeftTurn (L (b 0)) (L (b 1)) (NormedSpace.normalize (deriv γ₁ t)) =
      frameLeftTurn (L (c 0)) (L (c 1)) (NormedSpace.normalize (deriv γ₂ (φ t))) := by
  intro L
  let u := ‖deriv γ₂ (φ t)‖⁻¹ • deriv q (φ t)
  have hu : NormedSpace.normalize (deriv γ₂ (φ t)) = L u := by
    rw [NormedSpace.normalize, map_smul, hγ₂local.deriv_eq,
      (hF.hasFDerivAt.comp_hasDerivAt (φ t) hq.hasDerivAt).deriv]
  have hBasis (d : Module.Basis (Fin 2) ℝ Z) (hd : 0 < d.det a) : 0 < a.det d := by
    apply pos_of_mul_pos_right _ hd.le
    rw [d.det_mul_det, d.det_self]
    exact zero_lt_one
  rw [deriv_eq_smul_of_curve_reparam hS hT hMap hDiff hγ₂ hCurve ht,
    NormedSpace.normalize_smul_of_pos (hPos t ht), hu]
  exact frameLeftTurn_eq_of_positive_material_frames L.toLinearMap hImm a b c hb hc
    (hBasis b hbPos) (hBasis c hcPos) u

/-- Actual nonlinearly parametrized boundary sides of an ordered subdivision
sum exactly to the signed geodesic curvature of the whole period. -/
public theorem sum_integral_signedGeodesicEdgeDensity_eq_period_of_monotone_arcs
    (γ n : ℝ → E) {m : ℕ} (nodes : Fin (m + 1) → ℝ) (hNodes : StrictMono nodes)
    (hγ : ContDiffOn ℝ 2 γ (Ioo (nodes 0) (nodes (Fin.last m))))
    (hVel : ∀ t ∈ Ioo (nodes 0) (nodes (Fin.last m)), deriv γ t ≠ 0)
    (hInt : IntervalIntegrable (signedGeodesicEdgeDensity γ n) volume (nodes 0) (nodes (Fin.last m)))
    (edgeΓ edgeN : Fin m → ℝ → E) (φ : Fin m → ℝ → ℝ)
    (hC : ∀ i, ContinuousOn (φ i) (Icc 0 1)) (hM : ∀ i, StrictMonoOn (φ i) (Icc 0 1))
    (hEnds : ∀ i, φ i 0 = nodes i.castSucc ∧ φ i 1 = nodes i.succ)
    (hSmooth : ∀ i, ContDiffOn ℝ 2 (edgeΓ i) (Ioo 0 1))
    (hSpeed : ∀ i, ∀ t ∈ Ioo 0 1, deriv (edgeΓ i) t ≠ 0)
    (hCurve : ∀ i, EqOn (edgeΓ i) (γ ∘ φ i) (Ioo 0 1))
    (hNormal : ∀ i, EqOn (edgeN i) (n ∘ φ i) (Ioo 0 1)) :
    (∑ i : Fin m, ∫ t in (0 : ℝ)..1, signedGeodesicEdgeDensity (edgeΓ i) (edgeN i) t) =
      ∫ t in (nodes 0)..(nodes (Fin.last m)), signedGeodesicEdgeDensity γ n t := by
  rw [← sum_integral_signedGeodesicEdgeDensity_affine_eq_period γ n nodes hNodes hInt]
  apply Finset.sum_congr rfl
  intro i _
  have hi : nodes i.castSucc < nodes i.succ := hNodes Fin.castSucc_lt_succ
  have hSub : Ioo (nodes i.castSucc) (nodes i.succ) ⊆ Ioo (nodes 0) (nodes (Fin.last m)) :=
    Ioo_subset_Ioo (hNodes.monotone (Fin.zero_le _)) (hNodes.monotone (Fin.le_last _))
  rw [integral_signedGeodesicEdgeDensity_affine γ n hi]
  exact integral_signedGeodesicEdgeDensity_increasing_reparam zero_lt_one hi (hC i) (hM i)
    (hEnds i).1 (hEnds i).2 (hSmooth i) (hγ.mono hSub) (hSpeed i) (fun t ht ↦ hVel t (hSub ht))
    (hCurve i) (hNormal i)

/-- The actual induced conormal transforms by the orientation sign of a
monotone angular lift, when the two moving frames agree at matched points. -/
public theorem orientedEdgeConormal_monotone_reparam
    {a b c d : ℝ} (hab : a < b) (hcd : c < d) (reverse : Bool)
    {γ₁ γ₂ U₁ V₁ U₂ V₂ : ℝ → E} {φ : ℝ → ℝ}
    (hCont : ContinuousOn φ (Icc a b))
    (hMono : if reverse then StrictAntiOn φ (Icc a b) else StrictMonoOn φ (Icc a b))
    (hEnds : if reverse then φ a = d ∧ φ b = c else φ a = c ∧ φ b = d)
    (hγ₁ : ContDiffOn ℝ 2 γ₁ (Ioo a b)) (hγ₂ : ContDiffOn ℝ 2 γ₂ (Ioo c d))
    (hVel₁ : ∀ t ∈ Ioo a b, deriv γ₁ t ≠ 0) (hVel₂ : ∀ t ∈ Ioo c d, deriv γ₂ t ≠ 0)
    (hCurve : EqOn γ₁ (γ₂ ∘ φ) (Ioo a b))
    (hU : EqOn U₁ (U₂ ∘ φ) (Ioo a b)) (hV : EqOn V₁ (V₂ ∘ φ) (Ioo a b)) :
    EqOn (orientedEdgeConormal γ₁ U₁ V₁)
      (fun t ↦ (if reverse then (-1 : ℝ) else 1) • orientedEdgeConormal γ₂ U₂ V₂ (φ t))
      (Ioo a b) := by
  intro t ht
  unfold orientedEdgeConormal
  rw [hU ht, hV ht]
  simp only [comp_apply]
  cases reverse with
  | false =>
    obtain ⟨hImage,hSmooth,hPos⟩ := image_Ioo_and_contDiffOn_and_deriv_pos_of_increasing_regular_reparam
      hab hCont hMono hEnds.1 hEnds.2 hγ₁ hγ₂ hVel₁ hVel₂ hCurve
    have hMap : MapsTo φ (Ioo a b) (Ioo c d) := image_subset_iff.mp hImage.subset
    have hDer := deriv_eq_smul_of_curve_reparam isOpen_Ioo isOpen_Ioo hMap
      (hSmooth.differentiableOn (by norm_num)) (hγ₂.differentiableOn (by norm_num)) hCurve ht
    rw [hDer, NormedSpace.normalize_smul_of_pos (hPos t ht)]
    simp only [Bool.false_eq_true, ite_false, one_smul]
  | true =>
    have hImage : φ '' Ioo a b = Ioo c d := by
      rw [hCont.image_Ioo_of_strictAntiOn hab.le hMono,hEnds.2,hEnds.1]
    have hSame : φ '' Icc a b = id '' Icc c d := by
      rw [hCont.image_Icc_of_antitoneOn hab.le hMono.antitoneOn,hEnds.2,hEnds.1,image_id]
    have hNear (s : ℝ) (hs : s ∈ Ioo a b) : γ₁ =ᶠ[𝓝 s] γ₂ ∘ φ :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) (fun _ hu ↦ hCurve hu)
    have hOther : φ t ∈ Ioo c d := hImage ▸ mem_image_of_mem φ ht
    have hVelφ (s : ℝ) (hs : s ∈ Ioo a b) : deriv (γ₂ ∘ φ) s ≠ 0 :=
      (hNear s hs).deriv_eq ▸ hVel₁ s hs
    have hNeg := normalize_deriv_eq_neg_of_reverse_sharedEdge hab hcd hCont continuousOn_id
      hMono.injOn injective_id.injOn hSame hEnds γ₂
      ((hγ₁.of_le (by norm_num)).congr hCurve.symm) (hγ₂.of_le (by norm_num))
      hVelφ hVel₂ ht hOther (show φ t = id (φ t) from rfl)
    have hNeg' : NormedSpace.normalize (deriv γ₁ t) = -NormedSpace.normalize (deriv γ₂ (φ t)) :=
      (congrArg NormedSpace.normalize (hNear t ht).deriv_eq).trans hNeg
    rw [hNeg']
    simp only [ite_true, neg_one_smul]
    simp only [frameLeftTurn, inner_neg_left]
    module

/-- A finite refinement of each coarse boundary arc still yields exactly the
actual whole-period integral, with a uniform sign for the chosen direction. -/
public theorem sum_integral_signedGeodesicEdgeDensity_eq_period_of_monotone_refinement
    (γ n : ℝ → E) {m : ℕ} (nodes : Fin (m + 1) → ℝ) (hNodes : StrictMono nodes)
    (hγ : ContDiffOn ℝ 2 γ (Ioo (nodes 0) (nodes (Fin.last m))))
    (hVel : ∀ t ∈ Ioo (nodes 0) (nodes (Fin.last m)), deriv γ t ≠ 0)
    (hInt : IntervalIntegrable (signedGeodesicEdgeDensity γ n) volume (nodes 0) (nodes (Fin.last m)))
    (r : Fin m → ℕ) (sub : ∀ i, Fin (r i + 1) → ℝ) (hSub : ∀ i, StrictMono (sub i))
    (hSubEnds : ∀ i, sub i 0 = nodes i.castSucc ∧ sub i (Fin.last (r i)) = nodes i.succ)
    (reverse : Bool) (edgeΓ edgeN : ∀ i, Fin (r i) → ℝ → E) (φ : ∀ i, Fin (r i) → ℝ → ℝ)
    (hC : ∀ i j, ContinuousOn (φ i j) (Icc 0 1))
    (hM : ∀ i j, if reverse then StrictAntiOn (φ i j) (Icc 0 1) else StrictMonoOn (φ i j) (Icc 0 1))
    (hEnds : ∀ i j, if reverse then φ i j 0 = sub i j.succ ∧ φ i j 1 = sub i j.castSucc
      else φ i j 0 = sub i j.castSucc ∧ φ i j 1 = sub i j.succ)
    (hSmooth : ∀ i j, ContDiffOn ℝ 2 (edgeΓ i j) (Ioo 0 1))
    (hSpeed : ∀ i j, ∀ t ∈ Ioo 0 1, deriv (edgeΓ i j) t ≠ 0)
    (hCurve : ∀ i j, EqOn (edgeΓ i j) (γ ∘ φ i j) (Ioo 0 1))
    (hNormal : ∀ i j, EqOn (edgeN i j) (fun t ↦ (if reverse then (-1 : ℝ) else 1) • n (φ i j t))
      (Ioo 0 1)) :
    (∑ i : Fin m, ∑ j : Fin (r i), ∫ t in (0 : ℝ)..1,
      signedGeodesicEdgeDensity (edgeΓ i j) (edgeN i j) t) =
      (if reverse then (-1 : ℝ) else 1) *
        ∫ t in (nodes 0)..(nodes (Fin.last m)), signedGeodesicEdgeDensity γ n t := by
  let f := signedGeodesicEdgeDensity γ n
  have hNode (i : Fin m) : nodes i.castSucc < nodes i.succ := hNodes Fin.castSucc_lt_succ
  have hShort (i : Fin m) (j : Fin (r i)) : sub i j.castSucc < sub i j.succ := hSub i Fin.castSucc_lt_succ
  have hBaseIn (i : Fin m) : Ioo (nodes i.castSucc) (nodes i.succ) ⊆
      Ioo (nodes 0) (nodes (Fin.last m)) :=
    Ioo_subset_Ioo (hNodes.monotone (Fin.zero_le _)) (hNodes.monotone (Fin.le_last _))
  have hShortIn (i : Fin m) (j : Fin (r i)) : Ioo (sub i j.castSucc) (sub i j.succ) ⊆
      Ioo (nodes 0) (nodes (Fin.last m)) := by
    apply Subset.trans _ (hBaseIn i)
    rw [← (hSubEnds i).1, ← (hSubEnds i).2]
    exact Ioo_subset_Ioo ((hSub i).monotone (Fin.zero_le _)) ((hSub i).monotone (Fin.le_last _))
  have hArc (i : Fin m) (j : Fin (r i)) : (∫ t in (0 : ℝ)..1,
      signedGeodesicEdgeDensity (edgeΓ i j) (edgeN i j) t) =
      (if reverse then (-1 : ℝ) else 1) * ∫ t in (sub i j.castSucc)..(sub i j.succ), f t := by
    cases reverse with
    | false =>
      simpa only [Bool.false_eq_true, ite_false, one_mul] using
        integral_signedGeodesicEdgeDensity_increasing_reparam zero_lt_one (hShort i j) (hC i j)
          (hM i j) (hEnds i j).1 (hEnds i j).2 (hSmooth i j) (hγ.mono (hShortIn i j))
          (hSpeed i j) (fun t ht ↦ hVel t (hShortIn i j ht)) (hCurve i j)
          (fun t ht ↦ by simpa only [Bool.false_eq_true, ite_false, one_smul, comp_apply] using hNormal i j ht)
    | true =>
      simpa only [ite_true, neg_one_mul] using
        integral_signedGeodesicEdgeDensity_decreasing_reparam zero_lt_one (hShort i j) (hC i j)
          (hM i j) (hEnds i j).1 (hEnds i j).2 (hSmooth i j) (hγ.mono (hShortIn i j))
          (hSpeed i j) (fun t ht ↦ hVel t (hShortIn i j ht)) (hCurve i j)
          (fun t ht ↦ by simpa only [ite_true, neg_one_smul] using hNormal i j ht)
  have hLocal (i : Fin m) : (∑ j : Fin (r i), ∫ t in (sub i j.castSucc)..(sub i j.succ), f t) =
      ∫ t in (nodes i.castSucc)..(nodes i.succ), f t := by
    have hIntSub : IntervalIntegrable f volume (sub i 0) (sub i (Fin.last (r i))) := by
      rw [(hSubEnds i).1, (hSubEnds i).2]
      apply hInt.mono_set
      rw [uIcc_of_le (hNode i).le, uIcc_of_le (hNodes.monotone (Fin.zero_le _))]
      exact Icc_subset_Icc (hNodes.monotone (Fin.zero_le _)) (hNodes.monotone (Fin.le_last _))
    have h := sum_integral_signedGeodesicEdgeDensity_affine_eq_period γ n (sub i) (hSub i) hIntSub
    simp_rw [integral_signedGeodesicEdgeDensity_affine γ n (hShort i _),
      (hSubEnds i).1, (hSubEnds i).2] at h
    exact h
  have hWhole : (∑ i : Fin m, ∫ t in (nodes i.castSucc)..(nodes i.succ), f t) =
      ∫ t in (nodes 0)..(nodes (Fin.last m)), f t := by
    have h := sum_integral_signedGeodesicEdgeDensity_affine_eq_period γ n nodes hNodes hInt
    simp_rw [integral_signedGeodesicEdgeDensity_affine γ n (hNode _)] at h
    exact h
  simp_rw [hArc, ← Finset.mul_sum, hLocal, hWhole]
  rfl

end LeanGeometry.Ilmanen1995
