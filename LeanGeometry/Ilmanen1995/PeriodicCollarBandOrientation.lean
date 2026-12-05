module

public import LeanGeometry.Ilmanen1995.PeriodicChordBandBranches
public import LeanGeometry.Ilmanen1995.RadialWedgeOrientation
public import LeanGeometry.Ilmanen1995.FaceGeodesicCurvature
import all LeanGeometry.Ilmanen1995.SmoothChordBands
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! # Common ambient orientation of the actual periodic collar bands -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Filter Function Set Topology
open scoped ContDiff Topology

local notation "Plane" => ℝ × ℝ
local notation "Circle₁" => AddCircle (1 : ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "Square" => I ×ˢ I

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The determinant of a planar parametrization in a fixed set of
ordered ambient Cartesian coordinates. -/
@[expose] public noncomputable def orientedPlaneJacobian (o : E ≃L[ℝ] Plane) (F : Plane → E)
    (z : Plane) : ℝ :=
  (fderiv ℝ (o ∘ F) z).toLinearMap.det

private theorem det_eq_planarEdgeCross (L : Plane →L[ℝ] Plane) :
    L.toLinearMap.det = planarEdgeCross (L (1,0)) (L (0,1)) := by
  rw [← basis_det_finTwoProd_eq_planarEdgeCross]
  have h : (![L (1,0),L (0,1)] : Fin 2 → Plane) =
      L.toLinearMap ∘ (Module.Basis.finTwoProd ℝ) := by
    funext i
    fin_cases i <;> simp
  rw [h, Module.Basis.det_comp, Module.Basis.det_self, mul_one]

/-- The interpolation coordinates have exact triangular Jacobian.
The angular derivative and the negative chord height determine its sign. -/
public theorem chordBandCoordinate_jacobian {h k : ℝ → ℝ} {z : Plane}
    (hh : DifferentiableAt ℝ h z.1) (hk : DifferentiableAt ℝ k z.1) :
    (fderiv ℝ (chordBandCoordinate h k) z).toLinearMap.det =
      -(deriv h z.1) * k z.1 := by
  have hhF := hh.hasFDerivAt.comp z (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
  have hkF := hk.hasFDerivAt.comp z (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
  have hsF := (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).const_sub 1
  have hFD : fderiv ℝ (chordBandCoordinate h k) z = _ := (hhF.prodMk (hsF.mul hkF)).fderiv
  rw [hFD,det_eq_planarEdgeCross]
  change planarEdgeCross (fderiv ℝ h z.1 1, (1-z.2)*fderiv ℝ k z.1 1 + k z.1*(-0))
    (fderiv ℝ h z.1 0, (1-z.2)*fderiv ℝ k z.1 0 + k z.1*(-1)) = _
  simp [planarEdgeCross, mul_comm, mul_neg]

/-- Exact chain rule for the ambient orientation of the material band,
using the actual inverse collar on the whole admitted fiber. -/
public theorem materialChordBand_orientedPlaneJacobian
    (o : E ≃L[ℝ] Plane) (d : OpenPartialHomeomorph E Plane) (p q : E) {z : Plane}
    (hD : DifferentiableAt ℝ d (lineMap p q z.1))
    (hI : DifferentiableAt ℝ d.symm
      (chordBandCoordinate (Prod.fst ∘ d ∘ lineMap p q) (Prod.snd ∘ d ∘ lineMap p q) z)) :
    let C := chordBandCoordinate (Prod.fst ∘ d ∘ lineMap p q) (Prod.snd ∘ d ∘ lineMap p q)
    orientedPlaneJacobian o (materialChordBand d p q) z =
      orientedPlaneJacobian o d.symm (C z) *
        (-(deriv (Prod.fst ∘ d ∘ lineMap p q) z.1) * (d (lineMap p q z.1)).2) := by
  intro C
  have hC := hD.comp z.1 (AffineMap.contDiff_lineMap p q).differentiable_one.differentiableAt
  have hF : DifferentiableAt ℝ (Prod.fst ∘ d ∘ lineMap p q) z.1 := hC.fst
  have hG : DifferentiableAt ℝ (Prod.snd ∘ d ∘ lineMap p q) z.1 := hC.snd
  have hCD : DifferentiableAt ℝ C z := by
    change DifferentiableAt ℝ (fun v : Plane ↦
      ((Prod.fst ∘ d ∘ lineMap p q) v.1,
        (1-v.2)*(Prod.snd ∘ d ∘ lineMap p q) v.1)) z
    exact (hF.comp z differentiableAt_fst).prodMk
      (((differentiableAt_const (c := (1 : ℝ))).sub differentiableAt_snd).mul
        (hG.comp z differentiableAt_fst))
  have hO : DifferentiableAt ℝ (o ∘ d.symm) (C z) := o.differentiableAt.comp _ hI
  change orientedPlaneJacobian o (d.symm ∘ C) z = _
  change (fderiv ℝ ((o ∘ d.symm) ∘ C) z).toLinearMap.det = _
  rw [fderiv_comp z hO hCD,ContinuousLinearMap.toLinearMap_comp,LinearMap.det_comp,
    show _ = (fderiv ℝ (chordBandCoordinate (Prod.fst ∘ d ∘ lineMap p q)
      (Prod.snd ∘ d ∘ lineMap p q)) z).toLinearMap.det from rfl, chordBandCoordinate_jacobian hF hG]
  rfl

private theorem pos_iff_pos_of_preconnected_of_ne_zero {X : Type*} [TopologicalSpace X]
    {U : Set X} (hU : IsPreconnected U) {f : X → ℝ} (hf : ContinuousOn f U)
    (hNZ : ∀ z ∈ U, f z ≠ 0) {x y : X} (hx : x ∈ U) (hy : y ∈ U) :
    0 < f x ↔ 0 < f y := by
  have aux (a b : X) (ha : a ∈ U) (hb : b ∈ U) (hA : 0 < f a) : 0 < f b := by
    by_contra! hB
    have hOrd := (hU.image f hf).ordConnected
    have h0 := hOrd.out (mem_image_of_mem f hb) (mem_image_of_mem f ha) ⟨hB,hA.le⟩
    obtain ⟨u,hu,huz⟩ := h0
    exact hNZ u hu huz
  exact ⟨aux x y hx hy,aux y x hy hx⟩

/-- The actual periodic inverse collar, expressed on its real lift, has
nonzero determinant at every admissible lifted coordinate. -/
public theorem realLift_periodicCollar_inverse_jacobian_ne_zero
    (o : E ≃L[ℝ] Plane) (e : OpenPartialHomeomorph E (Circle₁ × ℝ))
    (hAngle : ContDiffOn ℝ 1
      (fun x ↦ (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero) (e x).1 : ℂ)) e.source)
    (hHeight : ContDiffOn ℝ 1 (fun x ↦ (e x).2) e.source)
    (hInverse : ContDiffOn ℝ 1 (fun z : Plane ↦ e.symm ((z.1 : Circle₁),z.2))
      {z : Plane | ((z.1 : Circle₁),z.2) ∈ e.target})
    {z : Plane} (hz : ((z.1 : Circle₁),z.2) ∈ e.target) :
    orientedPlaneJacobian o (fun v : Plane ↦ e.symm ((v.1 : Circle₁),v.2)) z ≠ 0 := by
  let a := z.1 - 1/2
  let d := realPeriodicCollar e a
  have hzD : z ∈ d.target := (realPeriodicCollar_mem_target_iff e a z).2
    ⟨⟨by dsimp [a]; linarith,by dsimp [a]; linarith⟩,hz⟩
  obtain ⟨hD,hI⟩ := realPeriodicCollar_contDiff e a hAngle hHeight hInverse
  have hIz : DifferentiableAt ℝ d.symm z :=
    (hI.contDiffAt (d.open_target.mem_nhds hzD)).differentiableAt one_ne_zero
  have hDz := (hD.contDiffAt (d.open_source.mem_nhds (d.map_target hzD))).differentiableAt one_ne_zero
  have hinj := openPartialHomeomorph_fderiv_symm_injective d hzD hIz hDz
  rw [← funext (realPeriodicCollar_symm_apply e a)]
  change orientedPlaneJacobian o d.symm z ≠ 0
  unfold orientedPlaneJacobian
  have hComp : fderiv ℝ (o ∘ (d.symm : Plane → E)) z =
      o.toContinuousLinearMap.comp (fderiv ℝ d.symm z) :=
    (o.toContinuousLinearMap.hasFDerivAt.comp z hIz.hasFDerivAt).fderiv
  rw [hComp]
  intro h0
  exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h0)
    (LinearMap.ker_eq_bot.mpr (o.injective.comp hinj))

set_option maxHeartbeats 1400000 in
/-- All admissible bands of one periodic collar have the sign of the
same reference inverse Jacobian at real angle and height zero. The whole
marked vertical segment of a chord is connected to the common zero
section. No particular lift or depth of the chord fixes the sign. -/
public theorem periodicCollarChordBand_jacobian_pos_iff_inverse_zero
    (o : E ≃L[ℝ] Plane) (e : OpenPartialHomeomorph E (Circle₁ × ℝ))
    (hZero : ∀ θ : Circle₁, (θ,0) ∈ e.target)
    (hAngle : ContDiffOn ℝ 1
      (fun x ↦ (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero) (e x).1 : ℂ)) e.source)
    (hHeight : ContDiffOn ℝ 1 (fun x ↦ (e x).2) e.source)
    (hInverse : ContDiffOn ℝ 1 (fun z : Plane ↦ e.symm ((z.1 : Circle₁),z.2))
      {z : Plane | ((z.1 : Circle₁),z.2) ∈ e.target})
    (a : ℝ) (p q : E)
    (hChord : MapsTo (lineMap p q) I (realPeriodicCollar e a).source)
    (hLong : ∀ t ∈ I, 0 < deriv (fun u ↦ (realPeriodicCollar e a (lineMap p q u)).1) t)
    (hChordHeight : ∀ t ∈ I, (realPeriodicCollar e a (lineMap p q t)).2 < 0)
    (hFiber : ∀ t ∈ I, {(realPeriodicCollar e a (lineMap p q t)).1} ×ˢ
      Icc (realPeriodicCollar e a (lineMap p q t)).2 0 ⊆ (realPeriodicCollar e a).target)
    {z : Plane} (hz : z ∈ Square) :
    let J₀ := orientedPlaneJacobian o (fun v : Plane ↦ e.symm ((v.1 : Circle₁),v.2)) 0
    let J := orientedPlaneJacobian o (periodicCollarChordBand e p q) z
    J ≠ 0 ∧ (0 < J ↔ 0 < J₀) := by
  intro J₀ J
  let d := realPeriodicCollar e a
  let u := (d (lineMap p q z.1)).1
  let k := (d (lineMap p q z.1)).2
  let C := chordBandCoordinate (Prod.fst ∘ d ∘ lineMap p q) (Prod.snd ∘ d ∘ lineMap p q)
  let D := {v : Plane | ((v.1 : Circle₁),v.2) ∈ e.target}
  let W := (univ : Set ℝ) ×ˢ ({0} : Set ℝ)
  let V := ({u} : Set ℝ) ×ˢ Icc k 0
  let Jinv := orientedPlaneJacobian o (fun v : Plane ↦ e.symm ((v.1 : Circle₁),v.2))
  have hDopen : IsOpen D := e.open_target.preimage
    (((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_fst).prodMk continuous_snd)
  have hJ : ContinuousOn Jinv D := ContinuousLinearMap.continuous_det.continuousOn.comp
    ((o.contDiff.comp_contDiffOn hInverse).continuousOn_fderiv_of_isOpen hDopen le_rfl)
    (fun _ _ ↦ mem_univ _)
  have hJNZ (v : Plane) (hv : v ∈ D) : Jinv v ≠ 0 :=
    realLift_periodicCollar_inverse_jacobian_ne_zero o e hAngle hHeight hInverse hv
  have hWD : W ⊆ D := fun v hv ↦ by
    change ((v.1 : Circle₁),v.2) ∈ e.target
    rw [show v.2 = 0 from hv.2]
    exact hZero _
  have hVD : V ⊆ D := fun v hv ↦
    ((realPeriodicCollar_mem_target_iff e a v).mp (hFiber z.1 hz.1 hv)).2
  have hk : k < 0 := hChordHeight z.1 hz.1
  have hCV : C z ∈ V := ⟨rfl,chordBand_height_mem hk.le hz.2⟩
  have hZeroV : (u,0) ∈ V := ⟨rfl,hk.le,le_rfl⟩
  have hSign : 0 < Jinv (C z) ↔ 0 < Jinv 0 := by
    have hV : IsPreconnected V := isPreconnected_singleton.prod (convex_Icc k 0).isPreconnected
    have hW : IsPreconnected W := isPreconnected_univ.prod isPreconnected_singleton
    exact (pos_iff_pos_of_preconnected_of_ne_zero hV (hJ.mono hVD)
      (fun v hv ↦ hJNZ v (hVD hv)) hCV hZeroV).trans
      (pos_iff_pos_of_preconnected_of_ne_zero hW (hJ.mono hWD)
        (fun v hv ↦ hJNZ v (hWD hv)) ⟨mem_univ _,rfl⟩ ⟨mem_univ _,rfl⟩)
  obtain ⟨hForw,hBack⟩ := realPeriodicCollar_contDiff e a hAngle hHeight hInverse
  have hDiff : DifferentiableAt ℝ d (lineMap p q z.1) :=
    (hForw.contDiffAt (d.open_source.mem_nhds (hChord hz.1))).differentiableAt one_ne_zero
  have hIDiff : DifferentiableAt ℝ d.symm (C z) :=
    (hBack.contDiffAt (d.open_target.mem_nhds (hFiber z.1 hz.1 hCV))).differentiableAt one_ne_zero
  have hGerm : (o ∘ periodicCollarChordBand e p q) =ᶠ[𝓝 z]
      (o ∘ materialChordBand d p q) := by
    have hOpen : IsOpen ((fun v : Plane ↦ lineMap p q v.1) ⁻¹' d.source) :=
      d.open_source.preimage (lineMap_continuous.comp continuous_fst)
    filter_upwards [hOpen.mem_nhds (hChord hz.1)] with v hv
    exact congrArg o (materialChordBand_eq_periodicCollarChordBand e a p q v hv).symm
  let c : ℝ := -(deriv (Prod.fst ∘ d ∘ lineMap p q) z.1) * k
  have hc : 0 < c := mul_pos_of_neg_of_neg (neg_lt_zero.mpr (hLong z.1 hz.1)) hk
  have hEq : J = Jinv (C z) * c := by
    have hJ₁ : J = orientedPlaneJacobian o (materialChordBand d p q) z :=
      congrArg (fun v : Plane →L[ℝ] Plane ↦ v.toLinearMap.det) (hGerm.fderiv_eq (𝕜 := ℝ))
    rw [hJ₁, materialChordBand_orientedPlaneJacobian o d p q hDiff hIDiff]
    rw [show (d.symm : Plane → E) = _ from funext (realPeriodicCollar_symm_apply e a)]
  rw [hEq]
  exact ⟨mul_ne_zero (hJNZ (C z) (hVD hCV)) hc.ne',
    (mul_pos_iff_of_pos_right hc).trans hSign⟩

/-- Exchanging the two standard triangle parameters reverses ambient
orientation. The same transposition can be used on every face. -/
public theorem orientedPlaneJacobian_comp_swap (o : E ≃L[ℝ] Plane) {F : Plane → E} {z : Plane}
    (hF : DifferentiableAt ℝ F (Prod.swap z)) :
    orientedPlaneJacobian o (F ∘ Prod.swap) z = -orientedPlaneJacobian o F (Prod.swap z) := by
  let L : Plane →L[ℝ] Plane :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hSwap : HasFDerivAt (Prod.swap : Plane → Plane) L z :=
    hasFDerivAt_snd.prodMk hasFDerivAt_fst
  have hDet : L.toLinearMap.det = -1 := by
    rw [det_eq_planarEdgeCross]
    norm_num [L,planarEdgeCross]
  have hO : DifferentiableAt ℝ (o ∘ F) (Prod.swap z) := o.differentiableAt.comp _ hF
  change (fderiv ℝ ((o ∘ F) ∘ Prod.swap) z).toLinearMap.det =
    -(fderiv ℝ (o ∘ F) (Prod.swap z)).toLinearMap.det
  rw [(hO.hasFDerivAt.comp z hSwap).fderiv, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp,hDet,mul_neg_one]

/-- The half-turn used to obtain the second triangle preserves the
ambient Jacobian of a parametrization. -/
public theorem orientedPlaneJacobian_comp_radialWedgeFlip (o : E ≃L[ℝ] Plane)
    {F : Plane → E} {z : Plane} (hF : DifferentiableAt ℝ F (radialWedgeFlip z)) :
    orientedPlaneJacobian o (F ∘ radialWedgeFlip) z =
      orientedPlaneJacobian o F (radialWedgeFlip z) := by
  have hFlip : HasFDerivAt radialWedgeFlip (-ContinuousLinearMap.id ℝ Plane) z := by
    have h := (hasFDerivAt_const (𝕜 := ℝ) ((1,1) : Plane) z).sub (hasFDerivAt_id z)
    have he : ((fun _ : Plane ↦ ((1,1) : Plane)) - _root_.id) = radialWedgeFlip := rfl
    rwa [he,zero_sub] at h
  have hDet : (-ContinuousLinearMap.id ℝ Plane).toLinearMap.det = 1 := by
    rw [det_eq_planarEdgeCross]
    norm_num [planarEdgeCross]
  have hO : DifferentiableAt ℝ (o ∘ F) (radialWedgeFlip z) := o.differentiableAt.comp _ hF
  change (fderiv ℝ ((o ∘ F) ∘ radialWedgeFlip) z).toLinearMap.det =
    (fderiv ℝ (o ∘ F) (radialWedgeFlip z)).toLinearMap.det
  rw [(hO.hasFDerivAt.comp z hFlip).fderiv, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp,hDet,mul_one]

private theorem differentiableAt_of_orientedPlaneJacobian_ne_zero
    (o : E ≃L[ℝ] Plane) {F : Plane → E} {z : Plane} (h : orientedPlaneJacobian o F z ≠ 0) :
    DifferentiableAt ℝ F z := by
  have hD : DifferentiableAt ℝ (o ∘ F) z := by
    by_contra hc
    apply h
    unfold orientedPlaneJacobian
    rw [fderiv_zero_of_not_differentiableAt hc]
    simp
  have hF : o.symm ∘ (o ∘ F) = F := funext fun x ↦ o.symm_apply_apply (F x)
  rw [← hF]
  exact o.symm.differentiableAt.comp z hD

/-- The orientation correction is fixed by one ambient reference
Jacobian of the original inverse collar. If it is negative, every face
uses the same exchange of its two reference parameters. -/
@[expose] public noncomputable def orientPeriodicCollarChart
    (o : E ≃L[ℝ] Plane) (e : OpenPartialHomeomorph E (Circle₁ × ℝ)) (F : Plane → E) :
    Plane → E :=
  if 0 < orientedPlaneJacobian o (fun v : Plane ↦ e.symm ((v.1 : Circle₁),v.2)) 0
  then F else F ∘ Prod.swap

private theorem triangle_subset_square' : standardCoordinateTriangle ⊆ Square := by
  intro z hz
  exact ⟨hz.1, hz.2.1, hz.2.2.trans (sub_le_self _ hz.1.1)⟩

private theorem swap_mem_triangle {z : Plane} (hz : z ∈ standardCoordinateTriangle) :
    Prod.swap z ∈ standardCoordinateTriangle := by
  have hzI := triangle_subset_square' hz
  exact ⟨hzI.2,hz.1.1,by dsimp; linarith [hz.2.2]⟩

/-- The uniform correction preserves the physical carrier of each
triangular face. -/
public theorem orientPeriodicCollarChart_image_triangle (o : E ≃L[ℝ] Plane)
    (e : OpenPartialHomeomorph E (Circle₁ × ℝ)) (F : Plane → E) :
    orientPeriodicCollarChart o e F '' standardCoordinateTriangle = F '' standardCoordinateTriangle := by
  unfold orientPeriodicCollarChart
  split
  · rfl
  · have hImage : Prod.swap '' standardCoordinateTriangle = standardCoordinateTriangle := by
      apply subset_antisymm
      · rintro _ ⟨z,hz,rfl⟩
        exact swap_mem_triangle hz
      · intro z hz
        exact ⟨Prod.swap z,swap_mem_triangle hz,Prod.swap_swap z⟩
    exact (image_image F Prod.swap standardCoordinateTriangle).symm.trans (congrArg (image F) hImage)

/-- The common orientation correction retains the smooth extension,
closed embedding, and full rank of a physical triangle chart. -/
public theorem orientPeriodicCollarChart_preserves_triangle_chart
    (o : E ≃L[ℝ] Plane) (e : OpenPartialHomeomorph E (Circle₁ × ℝ))
    {n : ℕ∞ω} (hn : n ≠ 0) {F : Plane → E}
    (hF : ∃ U : Set Plane, IsOpen U ∧ standardCoordinateTriangle ⊆ U ∧ ContDiffOn ℝ n F U ∧
      IsClosedEmbedding (fun z : standardCoordinateTriangle ↦ F z.val) ∧
      ∀ z ∈ standardCoordinateTriangle, Injective (fderiv ℝ F z)) :
    let G := orientPeriodicCollarChart o e F
    ∃ U : Set Plane, IsOpen U ∧ standardCoordinateTriangle ⊆ U ∧ ContDiffOn ℝ n G U ∧
      IsClosedEmbedding (fun z : standardCoordinateTriangle ↦ G z.val) ∧
      ∀ z ∈ standardCoordinateTriangle, Injective (fderiv ℝ G z) := by
  intro G
  dsimp only [G,orientPeriodicCollarChart]
  split
  · exact hF
  · obtain ⟨U,hU,hSub,hC,hEmb,hRank⟩ := hF
    have hSwapC : ContDiff ℝ n (Prod.swap : Plane → Plane) := contDiff_snd.prodMk contDiff_fst
    let V := Prod.swap ⁻¹' U
    let s : standardCoordinateTriangle ≃ₜ standardCoordinateTriangle :=
      { toFun := fun z ↦ ⟨Prod.swap z.val,swap_mem_triangle z.property⟩
        invFun := fun z ↦ ⟨Prod.swap z.val,swap_mem_triangle z.property⟩
        left_inv := fun z ↦ Subtype.ext (Prod.swap_swap z.val)
        right_inv := fun z ↦ Subtype.ext (Prod.swap_swap z.val)
        continuous_toFun := (hSwapC.continuous.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (hSwapC.continuous.comp continuous_subtype_val).subtype_mk _ }
    refine ⟨V,hU.preimage hSwapC.continuous,
      fun z hz ↦ hSub (swap_mem_triangle hz),
      hC.comp hSwapC.contDiffOn (fun _ hz ↦ hz),
      hEmb.comp s.isClosedEmbedding,?_⟩
    intro z hz
    have hZ := hSub (swap_mem_triangle hz)
    have hAt : DifferentiableAt ℝ F (Prod.swap z) :=
      (hC.contDiffAt (hU.mem_nhds hZ)).differentiableAt hn
    have hSwap : HasFDerivAt (Prod.swap : Plane → Plane)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)) z :=
      hasFDerivAt_snd.prodMk hasFDerivAt_fst
    change Injective (fderiv ℝ (F ∘ Prod.swap) z)
    rw [(hAt.hasFDerivAt.comp z hSwap).fderiv]
    exact (hRank _ (swap_mem_triangle hz)).comp Prod.swap_injective

/-- Correcting both triangle orientations preserves agreement of their
oppositely traversed common diagonal. -/
public theorem orientPeriodicCollarChart_preserves_reverse_shared_diagonal
    (o : E ≃L[ℝ] Plane) (e : OpenPartialHomeomorph E (Circle₁ × ℝ)) {F G : Plane → E}
    (hSeam : ∀ t ∈ I, F (1-t,t) = G (t,1-t)) :
    ∀ t ∈ I, orientPeriodicCollarChart o e F (1-t,t) =
      orientPeriodicCollarChart o e G (t,1-t) := by
  intro t ht
  unfold orientPeriodicCollarChart
  split
  · exact hSeam t ht
  · have hRev : 1-t ∈ I := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
    change F (t,1-t) = G (1-t,t)
    simpa only [sub_sub_cancel] using hSeam (1-t) hRev

/-- The oriented standard triangle sides transform by (0↔2), with
side (1) fixed and its parameter reversed as well. -/
public theorem coordinateTriangleEdge_swap (i : Fin 3) (t : ℝ) :
    Prod.swap (coordinateTriangleEdge i t) =
      coordinateTriangleEdge (Equiv.swap (0 : Fin 3) 2 i) (1-t) := by
  fin_cases i <;> simp [coordinateTriangleEdge,Equiv.swap_apply_def]

/-- The common relabeling of reference triangle sides after correcting
the orientation of the periodic collar triangles. -/
@[expose] public noncomputable def periodicCollarOrientationSidePerm
    (o : E ≃L[ℝ] Plane) (e : OpenPartialHomeomorph E (Circle₁ × ℝ)) : Equiv.Perm (Fin 3) :=
  if 0 < orientedPlaneJacobian o (fun v : Plane ↦ e.symm ((v.1 : Circle₁),v.2)) 0
    then Equiv.refl _ else Equiv.swap 0 2

/-- The common change of edge parameter after correcting the orientation
of the periodic collar triangles. -/
@[expose] public noncomputable def periodicCollarOrientationSideParameter
    (o : E ≃L[ℝ] Plane) (e : OpenPartialHomeomorph E (Circle₁ × ℝ)) (t : ℝ) : ℝ :=
  if 0 < orientedPlaneJacobian o (fun v : Plane ↦ e.symm ((v.1 : Circle₁),v.2)) 0 then t else 1-t

/-- Read any corrected side in the original face with the common
relabeling and, exactly when required, reversed traversal. -/
public theorem orientPeriodicCollarChart_side_readout
    (o : E ≃L[ℝ] Plane) (e : OpenPartialHomeomorph E (Circle₁ × ℝ)) (F : Plane → E)
    (i : Fin 3) (t : ℝ) :
    orientPeriodicCollarChart o e F (coordinateTriangleEdge i t) =
      F (coordinateTriangleEdge (periodicCollarOrientationSidePerm o e i)
        (periodicCollarOrientationSideParameter o e t)) := by
  unfold orientPeriodicCollarChart periodicCollarOrientationSidePerm periodicCollarOrientationSideParameter
  split
  · simp [*]
  · simpa [*] using congrArg F (coordinateTriangleEdge_swap i t)

/-- Two originally paired sides remain paired with opposite traversals
after the same correction is applied to both physical faces. -/
public theorem orientPeriodicCollarChart_preserves_reverse_paired_side
    (o : E ≃L[ℝ] Plane) (e : OpenPartialHomeomorph E (Circle₁ × ℝ)) {F G : Plane → E}
    {i j : Fin 3}
    (hPair : ∀ t ∈ I, F (coordinateTriangleEdge i t) = G (coordinateTriangleEdge j (1-t))) :
    ∀ t ∈ I,
      orientPeriodicCollarChart o e F
        (coordinateTriangleEdge ((periodicCollarOrientationSidePerm o e).symm i) t) =
      orientPeriodicCollarChart o e G
        (coordinateTriangleEdge ((periodicCollarOrientationSidePerm o e).symm j) (1-t)) := by
  intro t ht
  rw [orientPeriodicCollarChart_side_readout,orientPeriodicCollarChart_side_readout,
    Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  unfold periodicCollarOrientationSideParameter
  split
  · simp [*]
  · have hRev : 1-t ∈ I := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
    simp [*]

set_option maxHeartbeats 1400000 in
/-- The two actual periodic chord-band triangles acquire positive
ambient orientation under the common correction, for every admissible
lift and every chord. Their physical carriers are unchanged by this
orientation choice. -/
public theorem oriented_periodicCollarChordBand_two_triangles_positive
    (o : E ≃L[ℝ] Plane) (e : OpenPartialHomeomorph E (Circle₁ × ℝ))
    (hZero : ∀ θ : Circle₁, (θ,0) ∈ e.target)
    (hAngle : ContDiffOn ℝ 1
      (fun x ↦ (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero) (e x).1 : ℂ)) e.source)
    (hHeight : ContDiffOn ℝ 1 (fun x ↦ (e x).2) e.source)
    (hInverse : ContDiffOn ℝ 1 (fun z : Plane ↦ e.symm ((z.1 : Circle₁),z.2))
      {z : Plane | ((z.1 : Circle₁),z.2) ∈ e.target})
    (a : ℝ) (p q : E)
    (hChord : MapsTo (lineMap p q) I (realPeriodicCollar e a).source)
    (hLong : ∀ t ∈ I, 0 < deriv (fun u ↦ (realPeriodicCollar e a (lineMap p q u)).1) t)
    (hChordHeight : ∀ t ∈ I, (realPeriodicCollar e a (lineMap p q t)).2 < 0)
    (hFiber : ∀ t ∈ I, {(realPeriodicCollar e a (lineMap p q t)).1} ×ˢ
      Icc (realPeriodicCollar e a (lineMap p q t)).2 0 ⊆ (realPeriodicCollar e a).target) :
    let F := periodicCollarChordBand e p q
    ∀ G ∈ ({F,F ∘ radialWedgeFlip} : Set (Plane → E)), ∀ z ∈ standardCoordinateTriangle,
      0 < orientedPlaneJacobian o (orientPeriodicCollarChart o e G) z := by
  intro F
  let J₀ := orientedPlaneJacobian o (fun v : Plane ↦ e.symm ((v.1 : Circle₁),v.2)) 0
  have hS (z : Plane) (hz : z ∈ Square) :
      orientedPlaneJacobian o F z ≠ 0 ∧ (0 < orientedPlaneJacobian o F z ↔ 0 < J₀) :=
    periodicCollarChordBand_jacobian_pos_iff_inverse_zero o e hZero hAngle hHeight hInverse
      a p q hChord hLong hChordHeight hFiber hz
  have hFaces (G : Plane → E) (hG : G ∈ ({F,F ∘ radialWedgeFlip} : Set (Plane → E)))
      (z : Plane) (hz : z ∈ standardCoordinateTriangle) :
      orientedPlaneJacobian o G z ≠ 0 ∧ (0 < orientedPlaneJacobian o G z ↔ 0 < J₀) := by
    have hzI := triangle_subset_square' hz
    rcases hG with rfl | rfl
    · exact hS z hzI
    · have hzFlip : radialWedgeFlip z ∈ Square :=
        ⟨⟨sub_nonneg.mpr hzI.1.2,sub_le_self _ hzI.1.1⟩,
          sub_nonneg.mpr hzI.2.2,sub_le_self _ hzI.2.1⟩
      have hFlip := hS _ hzFlip
      rw [orientedPlaneJacobian_comp_radialWedgeFlip o
        (differentiableAt_of_orientedPlaneJacobian_ne_zero o hFlip.1)]
      exact hFlip
  intro G hG z hz
  by_cases hPos : 0 < J₀
  · have h := (hFaces G hG z hz).2.mpr hPos
    unfold orientPeriodicCollarChart
    rw [ite_eq_left hPos]
    exact h
  · have hSwap := hFaces G hG (Prod.swap z) (swap_mem_triangle hz)
    unfold orientPeriodicCollarChart
    rw [ite_eq_right hPos, orientedPlaneJacobian_comp_swap o
      (differentiableAt_of_orientedPlaneJacobian_ne_zero o hSwap.1)]
    exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt (fun h ↦ hPos (hSwap.2.mp h))) hSwap.1)

end LeanGeometry.Ilmanen1995
