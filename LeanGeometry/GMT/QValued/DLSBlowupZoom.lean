module

public import LeanGeometry.GMT.QValued.DLSComplexScaling
public import LeanGeometry.GMT.QValued.DLSVariationLocal
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.W1p.CompactSupport

/-! # Zero-trace pullback by similarities and preservation of minimality -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TauCeti TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω : Opens (Source m)} {f g : Source m → Sym (Source n) Q}
  {a : Source m → Fin Q → Source n} {L : Source m → Fin Q → Source m →L[ℝ] Source n}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))

variable {U : Opens (Source m)} {x c y : Source m} {r k s R : ℝ}
local notation "X" => Source m
local notation "μU" => volume.restrict (U : Set (Source m))

/-- An inverse zoom is itself a zoom. -/
theorem dlsZoom_reverse (c : X) (hr : 0 < r) :
    dlsZoom (-(r⁻¹ • c)) (inv_pos.mpr hr) = (dlsZoom c hr).symm := by
  ext z
  rw [dlsZoom_apply,dlsZoom_symm,inv_inv,sub_neg_eq_add,smul_add,
    smul_inv_smul₀ hr.ne',add_comm]

/-- The zero-trace condition is stable under a change of center and
positive scale. Test functions have compactly supported pullbacks, and
the pullback is continuous on the full Sobolev space. -/
theorem SameSobolevTrace.zoom (h : SameSobolevTrace Ω f g) (c : X) (hr : 0 < r)
    (hU : dlsZoom c hr ⁻¹' (Ω : Set X) = (U : Set X)) :
    SameSobolevTrace U (f ∘ dlsZoom c hr) (g ∘ dlsZoom c hr) := by
  let Φ := dlsZoom c hr
  let A := r⁻¹ • ContinuousLinearMap.id ℝ X
  have hd (z : X) : HasFDerivAt Φ A z :=
    ((hasFDerivAt_id z).sub_const c).const_smul r⁻¹
  have hD : DifferentiableOn ℝ Φ U := fun z _ => (hd z).differentiableAt.differentiableWithinAt
  have hm : MapsTo Φ (U : Set X) Ω := fun z hz => (show z ∈ dlsZoom c hr ⁻¹' (Ω : Set X)
    from hU.symm ▸ hz)
  have hL : ∀ z ∈ (U : Set X), ‖fderiv ℝ Φ z‖ ≤ ‖A‖ := fun z _ =>
    (congrArg norm (hd z).fderiv).le
  have hc : 0 < r⁻¹ ^ m := by positivity
  have hdet : ∀ z ∈ (U : Set X), r⁻¹ ^ m ≤ |(fderiv ℝ Φ z).det| := by
    intro z _
    rw [(hd z).fderiv]
    change r⁻¹ ^ m ≤ |LinearMap.det (r⁻¹ • (LinearMap.id : X →ₗ[ℝ] X))|
    rw [LinearMap.det_smul,LinearMap.det_id,mul_one,
      show Module.finrank ℝ X = m by simp [Source],abs_of_pos hc]
  have hq : QuasiMeasurePreserving Φ μU μΩ := by
    rw [← hU]
    exact dlsZoom_quasiMeasurePreserving c hr _
  let T := W1p.compL (mu := volume) (p := 2) Φ ENNReal.ofNat_ne_top hD
    Φ.injective.injOn hm hL hc hdet
  have he (u : W1p volume Ω 2) : (W1p.value (T u) : X → ℝ) =ᵐ[μU]
      fun y => W1p.value u (Φ y) :=
    W1p.value_compL_ae Φ ENNReal.ofNat_ne_top hD Φ.injective.injOn hm hL hc hdet u
  intro P
  obtain ⟨w,hw⟩ := h P
  have hw' : T w.val ∈ w1p0Submodule volume U 2 := by
    refine w1p0Submodule_subset_of_isClosed
      ((w1p0Submodule volume U 2).isClosed.preimage T.continuous) (fun φ => ?_) w.property
    have hK := Φ.isProperMap.isCompact_preimage φ.hasCompactSupport.isCompact
    have hs : Φ ⁻¹' tsupport φ ⊆ (U : Set X) := hU ▸ preimage_mono φ.tsupport_subset
    refine W1p.mem_w1p0Submodule_of_isCompact (p := 2) ENNReal.ofNat_ne_top hK hs ?_
    filter_upwards [he (W1p.ofTestFunctionₗ volume Ω 2 φ),hq.ae
      (testFunctionLp_apply_ae (mu := volume) 2 φ)] with y hy hy' hnot
    rw [hy,W1p.value_ofTestFunctionₗ,hy']
    exact image_eq_zero_of_notMem_tsupport hnot
  refine ⟨⟨T w.val,hw'⟩,?_⟩
  rw [W1p0.valueL_apply] at hw ⊢
  exact (he w.val).trans (hq.ae hw)

/-- Minimality is preserved under recentering and rescaling of the domain. -/
theorem IsDirMinimizing.zoom (h : IsDirMinimizing Ω f) (c : X) (hr : 0 < r)
    (hU : dlsZoom c hr ⁻¹' (Ω : Set X) = (U : Set X)) :
    IsDirMinimizing U (f ∘ dlsZoom c hr) := by
  obtain ⟨D,hD,hbest⟩ := h
  have hd := hD.zoom c hr
  rw [hU] at hd
  refine ⟨_,hd,?_⟩
  intro g d hg ht
  have hΩ : dlsZoom (-(r⁻¹ • c)) (inv_pos.mpr hr) ⁻¹' (U : Set X) = (Ω : Set X) := by
    rw [dlsZoom_reverse c hr,← hU,← preimage_comp]
    simp
  have ht' := ht.zoom _ _ hΩ
  have hg' := hg.zoom (-(r⁻¹ • c)) (inv_pos.mpr hr)
  rw [hΩ,inv_inv] at hg'
  rw [dlsZoom_reverse c hr,Function.comp_assoc] at ht'
  simp only [Function.comp_def,Homeomorph.apply_symm_apply] at ht'
  rw [dlsZoom_reverse c hr] at hg'
  have hle := hbest _ _ hg' ht'
  rw [inv_pow] at hle
  field_simp at hle ⊢
  linarith


/-- The inverse of zoom sends a ball centered at the origin onto the
corresponding ball centered at x. -/
theorem dlsZoom_symm_preimage_ball (x : X) (hr : 0 < r) (s : ℝ) :
    (dlsZoom x hr).symm ⁻¹' ball x (r*s) = ball (0:X) s := by
  ext y
  rw [mem_preimage,dlsZoom_symm,mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,
    Real.norm_of_nonneg hr.le,mem_ball,dist_zero_right,mul_lt_mul_iff_right₀ hr]

theorem HasDirichletEnergy.rescale {D : ℝ} (hr : 0 < r)
    (h : HasDirichletEnergy (ball x (r*s)) f D) :
    HasDirichletEnergy (ball (0:X) s) (fun y => f (x + r • y)) ((r^m)⁻¹ * (r^2 * D)) := by
  have h' := h.zoom (-(r⁻¹ • x)) (inv_pos.mpr hr)
  rw [dlsZoom_reverse x hr,dlsZoom_symm_preimage_ball,inv_inv,inv_pow] at h'
  simpa only [Function.comp_def,dlsZoom_symm] using h'

theorem IsDirMinimizing.rescale (hr : 0 < r)
    (h : IsDirMinimizing ⟨ball x (r*s),isOpen_ball⟩ f) :
    IsDirMinimizing ⟨ball (0:X) s,isOpen_ball⟩ (fun y => f (x + r • y)) := by
  have h' := h.zoom (U := ⟨ball (0:X) s,isOpen_ball⟩) (-(r⁻¹ • x)) (inv_pos.mpr hr)
    (by rw [dlsZoom_reverse x hr]; exact dlsZoom_symm_preimage_ball _ _ _)
  rw [dlsZoom_reverse x hr] at h'
  simpa only [Function.comp_def,dlsZoom_symm] using h'

end LeanGeometry.QValued
