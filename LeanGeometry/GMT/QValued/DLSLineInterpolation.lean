module

public import LeanGeometry.GMT.QValued.DLSLineSphere
public import LeanGeometry.GMT.QValued.DLSIntrinsicTrace
import LeanGeometry.GMT.QValued.DLSComplexFilling

/-! # Interpolation on the two components of a one-dimensional annulus

This is the endpoint dimension of DLS Lemmas 2.15 and 4.12. No angular
regularity assumption is needed in dimension one.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric TopologicalSpace Bornology Topology
open scoped ENNReal NNReal
attribute [local instance] matchingMetric

variable {n Q : ℕ} {a R ε F G : ℝ}
local notation "X" => Source 1
local notation "S" => (sphere (0:X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "Z" => Sym (Source n) Q
local notation "o" => Sym.replicate Q (0 : Source n)
variable {x y : X} {f g : S → Z} {Ω : Opens X}
local notation "𝒜" => dlsAnnulus x a R
local notation "𝔹" => ball (0:X) 1

/-- The one-dimensional interpolation estimate. The endpoints need not
be prepackaged with a Sobolev or energy witness. -/
theorem dls_line_annulus [NeZero Q] (ha : 0 < a) (hR : a < R) (f g : S → Z) :
    ∃ (h : X → Z) (D : ℝ),
      HasDirichletEnergy (𝒜 : Set X) h D ∧
      HasSobolevTrace 𝒜 h (dlsAnnulusData x a f g) ∧
      D ≤ dlsIntrinsicEnergyCost Q / (R-a) * ∫ θ : S, matchingDist (f θ) (g θ)^2 ∂σ := by
  have hb : IsBounded (𝒜 : Set X) := isBounded_ball.subset sdiff_subset
  have hs : IsDLSShell x a R 𝒜 := IsDLSShell.annulus x ha.le hR
  have hf := dls_line_lift_energy (x:=x) ha hR f
  have hg := dls_line_lift_energy (x:=x) ha hR g
  let τ := fun y => (dist y x - a)/(R-a)
  have hl : LipschitzWith ⟨(R-a)⁻¹,inv_nonneg.mpr (sub_nonneg.mpr hR.le)⟩ τ := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    unfold τ
    rw [Real.dist_eq,← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos (sub_pos.mpr hR),
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (abs_dist_sub_le _ _ _) (inv_nonneg.mpr (sub_nonneg.mpr hR.le))
  obtain ⟨D,hD,he⟩ := dls_intrinsic_energy (Ω:=𝒜) hb hf hg hl
  refine ⟨_,D,hD,?_,he.trans_eq ?_⟩
  · apply dls_annulus_trace_of_density ha hR hD.1
    intro r hr h'
    filter_upwards [hs.radial_density hr h' (dls_line_sphere_energy 1 f).1,
      hs.radial_density hr h' (dls_line_sphere_energy 1 g).1] with θ h₁ h₂
    have hd : Tendsto (fun y => dist y x) (dlsInteriorDensity 𝒜 (x + r • θ.val)) (𝓝 r) := by
      have h := (continuous_id.dist (continuous_const (y:=x))).continuousAt.tendsto.mono_left
        (dlsInteriorDensity_le_nhds 𝒜 (x + r • θ.val))
      simpa only [id_eq,dls_dist_polar _ hr.le θ] using h
    have ht := dlsIntrinsicPath_tendsto ((hd.sub_const a).div_const (R-a)) h₁ h₂
    have hh : dlsIntrinsicPath ((r-a)/(R-a)) (f θ) (g θ) =
        dlsAnnulusData x a f g (x + r • θ.val) := by
      simp only [dlsAnnulusData,dls_dist_polar _ hr.le θ,dls_direction_polar _ hr θ]
      rcases h' with rfl|rfl
      · rw [sub_self,zero_div,dlsIntrinsicPath_start le_rfl,ite_eq_left rfl]
      rw [div_self (sub_pos.mpr hR).ne',dlsIntrinsicPath_end le_rfl,ite_eq_right hR.ne']
    rw [← hh]
    exact ht
  obtain ⟨b,hb'⟩ := hf.1.2.2
  obtain ⟨c,hc'⟩ := hg.1.2.2
  let w (θ : S) := matchingDist (f θ) (g θ)^2
  have hi : IntegrableOn (w ∘ dlsDirection x) (𝒜 : Set X) :=
    (hb'.dist_scalar hb one_le_two hc').1.integrable_sq
  change dlsIntrinsicEnergyCost Q * (0+0+((1:ℕ):ℝ)*(R-a)⁻¹^2 *
    (∫ y in (𝒜 : Set X), w (dlsDirection x y))) = dlsIntrinsicEnergyCost Q/(R-a) * ∫ θ, w θ ∂σ
  rw [dls_line_integral hs hi,Nat.cast_one,one_mul,zero_add,zero_add]
  have h := sub_pos.mpr hR
  field_simp

end LeanGeometry.QValued
