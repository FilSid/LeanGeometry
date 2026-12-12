module

public import LeanGeometry.GMT.QValued.DLSHeight
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Local absolute continuity in DLS Theorem 3.15 -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Set Metric Bornology
open scoped Topology ContDiff RealInnerProductSpace
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω : Opens (Source m)} {f : Source m → Sym (Source n) Q}
  {a : Source m → Fin Q → Source n} {L : Source m → Fin Q → Source m →L[ℝ] Source n}
  {x : Source m} {r R : ℝ}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))
local notation "X" => Source m
local notation "S" => sphere (0:X) 1
local notation "σ" => Measure.toSphere (volume : Measure X)

/-- A one-sided limit at the origin for nonnegative monotone functions. -/
theorem dls_limit_at_zero {F : ℝ → ℝ} (hR : 0 < R)
    (hm : MonotoneOn F (Ioo 0 R)) (hn : ∀ s ∈ Ioo 0 R, 0 ≤ F s) :
    ∃ α : ℝ, 0 ≤ α ∧ (∀ s ∈ Ioo 0 R, α ≤ F s) ∧ Tendsto F (𝓝[>] 0) (𝓝 α) := by
  let U := F '' Ioo 0 R
  have hu : U.Nonempty := (nonempty_Ioo.mpr hR).image F
  have hb : BddBelow U := ⟨0,by rintro _ ⟨s,hs,rfl⟩; exact hn s hs⟩
  have h (s : ℝ) (hs : s ∈ Ioo 0 R) := csInf_le hb (mem_image_of_mem F hs)
  refine ⟨sInf U,le_csInf hu ?_,h,tendsto_order.mpr ⟨?_,?_⟩⟩
  · rintro _ ⟨s,hs,rfl⟩
    exact hn s hs
  · intro a ha
    filter_upwards [Ioo_mem_nhdsGT hR] with s hs
    exact ha.trans_le (h s hs)
  · intro b hb'
    obtain ⟨_,⟨t,ht,rfl⟩,he⟩ := exists_lt_of_csInf_lt hu hb'
    filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
    exact (hm ⟨hs.1,hs.2.trans ht.2⟩ ht hs.2.le).trans_lt he

/-- Integration across exceptional radii. -/
theorem dls_ac_le {F : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hac : AbsolutelyContinuousOnInterval F s t)
    (hd : ∀ᵐ u ∂volume.restrict (Ioo s t), 0 ≤ deriv F u) : F s ≤ F t := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hd
  rw [← sub_nonneg,← hac.integral_deriv_eq_sub]
  exact intervalIntegral.integral_nonneg_of_ae_restrict hst hd

theorem dls_ac_monotone {F : ℝ → ℝ}
    (hac : ∀ s ∈ Ioo 0 R, ∀ t ∈ Ioo 0 R, AbsolutelyContinuousOnInterval F s t)
    (hd : ∀ᵐ u ∂volume.restrict (Ioo 0 R), 0 ≤ deriv F u) : MonotoneOn F (Ioo 0 R) :=
  fun _ hs _ ht hst => dls_ac_le hst (hac _ hs _ ht)
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hs.1.le ht.2.le) hd)

variable [NeZero m]

/-- The pointwise identity upgrades the height to C¹. -/
theorem dls_height_contDiff (hb : IsBounded (Ω : Set X))
    (hmin : IsDirMinimizing Ω f) (hcont : ContinuousOn f Ω)
    (hR : 0 < R) (hx : ball x R ⊆ (Ω : Set X)) :
    ContDiffOn ℝ 1 (dlsHeight f x) (Ioo 0 R) := by
  obtain ⟨_,_,_,_,hd⟩ := dls_memLp_derivative_labels hb hmin.sobolev
  have hc := (dls_ball_energy_ac hmin.sobolev hd hR.le hx).1.continuousOn
  rw [uIcc_of_le hR.le] at hc
  have hh := dls_height_continuous (hcont.mono hx)
  have h (s : ℝ) (hs : s ∈ Ioo 0 R) := dls_hasDerivAt_height hb hmin hcont hx hs
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from (zero_add _).symm,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo,contDiffOn_zero]
  refine ⟨fun s hs => (h s hs).differentiableAt.differentiableWithinAt,by simp,?_⟩
  have hquot : ContinuousOn (fun s => ((m:ℝ) - 1) / s) (Ioo 0 R) :=
    continuousOn_const.div continuousOn_id (fun _ hs => hs.1.ne')
  exact ((hquot.mul hh).add ((continuousOn_const (c := (2:ℝ))).mul
    (hc.mono Ioo_subset_Icc_self))).congr (fun s hs => (h s hs).deriv)

/-- Local absolute continuity requires no lower bound on H uniform
in all radii. Positivity on the open interval suffices. -/
theorem dls_frequency_ac (hb : IsBounded (Ω : Set X))
    (hmin : IsDirMinimizing Ω f) (hcont : ContinuousOn f Ω)
    (hx : ball x R ⊆ (Ω : Set X)) (hp : ∀ s ∈ Ioo 0 R, 0 < dlsHeight f x s)
    (s : ℝ) (hs : s ∈ Ioo 0 R) (t : ℝ) (ht : t ∈ Ioo 0 R) :
    AbsolutelyContinuousOnInterval (dlsFrequency f x) s t := by
  have hR := hs.1.trans hs.2
  obtain ⟨_,_,_,_,hd⟩ := dls_memLp_derivative_labels hb hmin.sobolev
  have hsub : uIcc s t ⊆ Ioo 0 R := (ordConnected_Ioo).uIcc_subset hs ht
  have hD := (dls_ball_energy_ac hmin.sobolev hd hR.le hx).1.mono
    (hsub.trans (Ioo_subset_Icc_self.trans Icc_subset_uIcc))
  have hH := dls_height_contDiff hb hmin hcont hR hx
  have h := (contDiffOn_id.div hH (fun u hu => (hp u hu).ne')).mono hsub
  apply (h.absolutelyContinuousOnInterval.mul hD).congr
  intro u _
  simp only [Pi.div_apply,Pi.mul_apply,id_eq,dlsFrequency]
  ring

end LeanGeometry.QValued
