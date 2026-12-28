module

public import LeanGeometry.Geometry.Kahler.VolumeRicci
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import LeanGeometry.Geometry.Kahler.PrimitiveMaximum
import LeanGeometry.Bridges.Kahler.PrimitiveSlice
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic.Linarith

/-! # Constancy of the limiting potential on compact holomorphic images

Restrict the evolving smooth primitives to a complex line in a source
chart and use the maximum principle there. Neither immersivity nor
constant rank of the holomorphic map is needed.
-/

public section
namespace LeanGeometry.Kahler

open Filter Set KAWA Real Matrix Metric
open scoped Topology ContDiff Manifold

variable {m n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X] [ChartedSpace (Fin m → ℂ) Y]
local notation "L" => (Fin 1 → ℂ)
local notation "D" => closedBall (0 : L) 2
local notation "W" => (Fin m → ℂ)
local notation "V" => (Fin n → ℂ)

private theorem eq_center (w : ↥(closedForms n X)) {U : ℝ → X → ℝ} {g : X → ℝ}
    {δ : ℝ → ℝ} (hU : TendstoLocallyUniformly U g atTop)
    (hδ : Tendsto δ atTop (𝓝 0)) (hn : ∀ s, 0 ≤ δ s)
    (e : Chart n X)
    (hd : ∀ (s : ℝ) z, z ∈ e.val.target →
      ContDiffAt ℝ 2 (U s ∘ e.val.symm) z ∧ ∀ v : V,
        -(δ s * w.val e z ![v, Complex.I • v]) ≤
          localDDC (U s ∘ e.val.symm) z ![v, Complex.I • v])
    (P : L → V) (hP : ∀ z ∈ D, P z ∈ e.val.target ∧ ContDiffAt ℂ 2 P z)
    (hm : IsMaxOn (g ∘ e.val.symm ∘ P) D 1) :
    g (e.val.symm (P 0)) = g (e.val.symm (P 1)) := by
  let R := e.val.symm ∘ P
  let F := fun s ↦ U s ∘ R
  let M := fun z ↦ let v := fderiv ℂ P z 1
    w.val e (P z) ![v, Complex.I • v]
  have hR : ContinuousOn R D :=
    e.val.continuousOn_symm.comp (show ContinuousOn P D from
      fun z hz ↦ (hP z hz).2.continuousAt.continuousWithinAt) (fun z hz ↦ (hP z hz).1)
  have hlim : TendstoLocallyUniformlyOn F (g ∘ R) atTop D :=
    (hU.tendstoLocallyUniformlyOn (s := univ)).comp R (mapsTo_univ _ _) hR
  have hM : ContinuousOn M D := fun z hz ↦
    (continuousAt_slice_pairing w e (hP z hz).1 (hP z hz).2 1).continuousWithinAt
  refine eq_center_of_levi_limit
    ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_closedBall _ _)).mp hlim) ?_ hM hδ hn ?_ hm
  · intro s z hz
    exact (hd s _ (hP z hz).1).1.comp z ((hP z hz).2.restrict_scalars ℝ)
  intro s z hz
  have h := hd s _ (hP z hz).1
  have he := extDeriv_dC_comp_complex h.1 (hP z hz).2 1 (Complex.I • 1)
  rw [map_smul] at he
  exact (h.2 _).trans_eq he.symm

private theorem line_mem {x z : W} {R : ℝ} (hR : 0 < R) (hz : z ∈ ball x (R / 4))
    {u : L} (hu : u ∈ D) :
    x + (1 - u 0) • (z - x) ∈ ball x R := by
  have hu' : ‖u 0‖ ≤ 2 := (norm_le_pi_norm u 0).trans (by
    simpa only [mem_closedBall, dist_zero_right] using hu)
  have hc : ‖1 - u 0‖ ≤ 3 := by
    have h := norm_sub_le (1 : ℂ) (u 0)
    rw [norm_one] at h
    linarith
  rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul]
  rw [mem_ball,dist_eq_norm] at hz
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hc (norm_nonneg _)) (by linarith)

/-- A locally uniform limit with a vanishing lower error in the complex
Hessian is constant on every compact connected holomorphic image. -/
theorem eq_of_compact_holomorphic_image [CompactSpace Y] [PreconnectedSpace Y]
    (w : ↥(closedForms n X)) {U : ℝ → X → ℝ} {g : X → ℝ} {δ : ℝ → ℝ}
    (hU : TendstoLocallyUniformly U g atTop) (hg : Continuous g)
    (hδ : Tendsto δ atTop (𝓝 0)) (hn : ∀ s, 0 ≤ δ s)
    (hd : ∀ (s : ℝ) (e : Chart n X) z, z ∈ e.val.target →
      ContDiffAt ℝ 2 (U s ∘ e.val.symm) z ∧ ∀ v : V,
        -(δ s * w.val e z ![v, Complex.I • v]) ≤
          localDDC (U s ∘ e.val.symm) z ![v, Complex.I • v])
    (i : Y → X) (hi : Continuous i)
    (hh : ∀ (d : Chart m Y) (e : Chart n X) z, z ∈ d.val.target →
      i (d.val.symm z) ∈ e.val.source → ContDiffAt ℂ 2 (e.val ∘ i ∘ d.val.symm) z)
    (y₁ y₂ : Y) :
    g (i y₁) = g (i y₂) := by
  obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMaxOn ⟨y₁,mem_univ _⟩ (hg.comp hi).continuousOn
  let S := {y | g (i y) = g (i p)}
  have hclosed : IsClosed S := isClosed_eq (hg.comp hi) continuous_const
  have hopen : IsOpen S := by
    refine isOpen_iff_mem_nhds.mpr fun y hy ↦ ?_
    let d := achart W y
    let e := achart V (i y)
    let x := d.val y
    have hyd : y ∈ d.val.source := mem_chart_source _ _
    have hyx : d.val.symm x = y := d.val.left_inv hyd
    have hxd : x ∈ d.val.target := d.val.map_source hyd
    have hxe : i (d.val.symm x) ∈ e.val.source := by rw [hyx]; exact mem_chart_source _ _
    let O := d.val.target ∩ (i ∘ d.val.symm) ⁻¹' e.val.source
    have hO : O ∈ 𝓝 x := inter_mem (d.val.open_target.mem_nhds hxd)
      ((hi.continuousAt.comp (d.val.continuousAt_symm hxd)).preimage_mem_nhds
        (e.val.open_source.mem_nhds hxe))
    obtain ⟨R,hR,hRO⟩ := Metric.mem_nhds_iff.mp hO
    filter_upwards [d.val.open_source.mem_nhds hyd, (d.val.continuousAt hyd).preimage_mem_nhds
      (ball_mem_nhds x (show 0 < R / 4 by positivity))] with b hbd hb
    let z := d.val b
    let J := fun u : L ↦ x + (1 - u 0) • (z - x)
    let P := e.val ∘ i ∘ d.val.symm ∘ J
    have hj (u : L) (hu : u ∈ D) : J u ∈ O := hRO (line_mem hR hb hu)
    have he (u : L) (hu : u ∈ D) : e.val.symm (P u) = i (d.val.symm (J u)) :=
      e.val.left_inv (hj u hu).2
    have he0 : e.val.symm (P 0) = i b := by
      rw [he 0 (by simp)]
      simp [J,z,d.val.left_inv hbd]
    have he1 : e.val.symm (P 1) = i y := by
      rw [he 1 (by simp [mem_closedBall])]
      simp [J,hyx]
    have hP (u : L) (hu : u ∈ D) : P u ∈ e.val.target ∧ ContDiffAt ℂ 2 P u := by
      have hl : ContDiffAt ℂ 2 (fun r : L ↦ r 0) u := contDiffAt_pi.mp contDiffAt_id 0
      have hJ : ContDiffAt ℂ 2 J u :=
        contDiffAt_const.add ((contDiffAt_const.sub hl).smul contDiffAt_const)
      exact ⟨e.val.map_source (hj u hu).2,(hh d e _ (hj u hu).1 (hj u hu).2).comp u hJ⟩
    have hm : IsMaxOn (g ∘ e.val.symm ∘ P) D 1 := by
      intro u hu
      change g (e.val.symm (P u)) ≤ g (e.val.symm (P 1))
      rw [he u hu,he1,show g (i y) = g (i p) from hy]
      exact hp (mem_univ _)
    have h := eq_center w hU hδ hn e (fun s ↦ hd s e) P hP hm
    rw [he0,he1] at h
    exact h.trans hy
  have hS : S = univ := IsClopen.eq_univ ⟨hclosed,hopen⟩ ⟨p,rfl⟩
  have he (y : Y) : g (i y) = g (i p) := (show y ∈ S from hS.symm ▸ mem_univ _)
  exact (he y₁).trans (he y₂).symm

end LeanGeometry.Kahler
