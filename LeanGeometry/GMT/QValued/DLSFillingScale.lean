module

public import LeanGeometry.GMT.QValued.DLSAngularSplit
public import LeanGeometry.GMT.QValued.DLSRadialComparison
public import LeanGeometry.GMT.QValued.DLSComplexPlanarBall
import LeanGeometry.GMT.QValued.DLSJoinTrace

/-! # Spherical fillings under scaling and addition of multiplicities -/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric TopologicalSpace Bornology
open scoped ENNReal NNReal Topology
attribute [local instance] matchingMetric

variable {d n Q : ℕ}
local notation "X" => Source (d+1)
local notation "S" => (sphere (0:X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "Z" => Sym (Source n) Q
local notation "B" => (Opens.mk (ball (0:X) 1) isOpen_ball)

variable {r R C F G : ℝ} {x : Source (d+1)}
  {u : (sphere (0:Source (d+1)) 1 : Type) → Sym (Source n) Q}

/-- Unit-sphere filling with coefficient C for ambient dimension d+1. -/
@[expose] def DLSFillingBound (d n Q : ℕ) (C : ℝ) : Prop :=
  ∀ (u : (sphere (0:Source (d+1)) 1 : Type) → Sym (Source n) Q) (G : ℝ),
    HasSphereDirichletEnergy 1 u G →
    ∃ (h : Source (d+1) → Sym (Source n) Q) (D : ℝ),
      HasDirichletEnergy (ball 0 1) h D ∧ HasSobolevTrace ⟨ball 0 1,isOpen_ball⟩ h
        (u ∘ dlsDirection 0) ∧ D ≤ C * G

theorem DLSFillingBound.mono {C' : ℝ} (h : DLSFillingBound d n Q C) (hle : C ≤ C') :
    DLSFillingBound d n Q C' := by
  intro f D hf
  obtain ⟨v,E,hv,ht,hE⟩ := h f D hf
  exact ⟨v,E,hv,ht,hE.trans (mul_le_mul_of_nonneg_right hle (hf.nonneg zero_le_one))⟩

theorem dls_direction_slice (x : X) (hr : 0 < r) (u : S → Z) :
    dlsSphereSlice x r (u ∘ dlsDirection x) = u := by
  funext θ
  rw [dlsSphereSlice,Function.comp_apply,dls_direction_polar _ hr]

theorem MemSphereSobolev.trace_unit_radial (hd : 3 ≤ d+1) (hu : MemSphereSobolev 2 u) :
    HasSobolevTrace B (u ∘ dlsDirection 0) (u ∘ dlsDirection 0) := by
  have h : MemSphereSobolev 2 (dlsSphereSlice (0:X) 1 (u ∘ dlsDirection 0)) := by
    rwa [dls_direction_slice _ one_pos]
  have ht := h.radial_trace hd one_pos
  rw [dls_direction_slice _ one_pos] at ht
  exact ht

theorem HasSobolevTrace.zoom_angular {h : X → Z}
    (hh : HasDirichletEnergy (ball 0 1) h F)
    (ht : HasSobolevTrace B h (u ∘ dlsDirection 0)) (x : X) (hr : 0 < r) :
    HasSobolevTrace ⟨ball x r,isOpen_ball⟩ (h ∘ dlsZoom x hr) (u ∘ dlsDirection x) := by
  apply (ht.zoom_disk hh x hr).congr_boundary
  apply dls_ae_boundary_of_spheres x hr
  filter_upwards with θ
  have he : dlsZoom x hr (x + r • θ.val) = (0:X) + (1:ℝ) • θ.val := by
    rw [dlsZoom_apply,add_sub_cancel_left,inv_smul_smul₀ hr.ne',zero_add,one_smul]
  simp only [Function.comp_apply,he,dls_direction_polar _ one_pos,dls_direction_polar _ hr]

theorem DLSFillingBound.scale (h : DLSFillingBound d n Q C)
    (hu : HasSphereDirichletEnergy 1 u G) (x : X) (hr : 0 < r) :
    ∃ (f : X → Z) (D : ℝ), HasDirichletEnergy (ball x r) f D ∧
      HasSobolevTrace ⟨ball x r,isOpen_ball⟩ f (u ∘ dlsDirection x) ∧
      D ≤ (r^(d+1) * (r⁻¹)^2) * (C * G) := by
  obtain ⟨v,E,hv,ht,hE⟩ := h u G hu
  have h' := hv.zoom x hr
  rw [dlsZoom_preimage_unit,← mul_assoc] at h'
  exact ⟨_,_,h',ht.zoom_angular hv x hr,mul_le_mul_of_nonneg_left hE (by positivity)⟩

theorem dls_lower_pair_filling {K J : ℕ} {v : S → Sym (Source n) K} {w : S → Sym (Source n) J}
    {H : ℝ} (hK : DLSFillingBound d n K C) (hJ : DLSFillingBound d n J C)
    (hv : HasSphereDirichletEnergy 1 v F) (hw : HasSphereDirichletEnergy 1 w H)
    (hc : K+J=Q) (hC : 0 ≤ C) (h : F+H ≤ G)
    (hd : 3 ≤ d+1) (hr : 0 < r) (hr' : r ≤ 1) :
    ∃ (f : X → Z) (D : ℝ), HasDirichletEnergy (ball (0:X) r) f D ∧
      HasSobolevTrace ⟨ball 0 r,isOpen_ball⟩ f
        ((fun θ => dlsJoin hc (v θ) (w θ)) ∘ dlsDirection 0) ∧ D ≤ C*G := by
  obtain ⟨v',E,hv',ht,hE⟩ := hK.scale hv 0 hr
  obtain ⟨w',L,hw',ht',hL⟩ := hJ.scale hw 0 hr
  obtain ⟨D,hD,hD'⟩ := hv'.join_le (Ω := ⟨ball 0 r,isOpen_ball⟩) hw' isBounded_ball hc
  refine ⟨_,D,hD,ht.join ht' (IsDLSLipschitzDomain.ball (n:=d) _ _)
    isBounded_ball hv'.1 hw'.1 hc,hD'.trans ((add_le_add hE hL).trans ?_)⟩
  rw [← mul_add,← mul_add]
  have hle : r^(d+1) * (r⁻¹)^2 ≤ 1 := by
    rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
    exact pow_le_pow_of_le_one hr.le hr' (by omega)
  exact (mul_le_of_le_one_left (mul_nonneg hC (add_nonneg (hv.nonneg zero_le_one)
    (hw.nonneg zero_le_one))) hle).trans (mul_le_mul_of_nonneg_left h hC)

end LeanGeometry.QValued
