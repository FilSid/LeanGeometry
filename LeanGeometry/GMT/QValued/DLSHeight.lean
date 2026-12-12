module

public import LeanGeometry.GMT.QValued.DLSHeightTest
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Pointwise height formula, DLS Remark 3.14 and (3.46)

For a continuous minimizing representative, the weak identity for rH
becomes pointwise. The two ball integrals have continuous radial
densities H and rD, respectively, so H is continuously differentiable
on the open interval. Positivity is read off before differentiation.
-/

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
variable [NeZero m]

omit [NeZero m] in
theorem dls_height_continuous (hf : ContinuousOn f (ball x R)) :
    ContinuousOn (dlsHeight f x) (Ioo 0 R) := by
  let u (y : X) := matchingDist (f y) (Sym.replicate Q 0) ^ 2
  have hu : ContinuousOn u (ball x R) :=
    (continuous_dist.comp_continuousOn (hf.prodMk (continuousOn_const
      (c := Sym.replicate Q (0 : Source n))))).pow 2
  suffices h : ∀ r ∈ Ioo 0 R, ContinuousAt (dlsHeight f x) r from
    fun r hr => (h r hr).continuousWithinAt
  intro r hr
  obtain ⟨t,ht,ht'⟩ := exists_between hr.2
  have hsub := closedBall_subset_ball (x := x) ht'
  obtain ⟨C,hC⟩ := (isCompact_closedBall x t).exists_bound_of_continuousOn (hu.mono hsub)
  have hmem (s : ℝ) (hs : s ∈ Ioo 0 t) (θ : S) :
      x + s • (θ : X) ∈ closedBall x t :=
    mem_closedBall.mpr ((dls_dist_polar x hs.1.le θ).trans_le hs.2.le)
  have h : ContinuousOn (fun s => ∫ θ : S, u (x + s • (θ : X)) ∂σ) (Ioo 0 t) := by
    apply continuousOn_of_dominated (bound := fun _ => C)
    · intro s hs
      have hmap : Continuous (fun θ : S => x + s • (θ : X)) := by fun_prop
      exact (hu.comp_continuous hmap (fun θ => hsub (hmem s hs θ))).aestronglyMeasurable
    · exact fun s hs => Eventually.of_forall fun θ => hC _ (hmem s hs θ)
    · exact integrable_const _
    · exact Eventually.of_forall fun θ => hu.comp (by fun_prop)
        (fun s hs => hsub (hmem s hs θ))
  exact (continuousAt_id.pow _).mul (h.continuousAt (Ioo_mem_nhds hr.1 ht))

private theorem integral_primitive_deriv {g : ℝ → ℝ} (hi : IntegrableOn g (Ioo 0 R))
    (hc : ContinuousOn g (Ioo 0 R)) (hr : r ∈ Ioo 0 R) :
    HasDerivAt (fun t => ∫ s in Ioo 0 t, g s) (g r) r := by
  have hcont (s : ℝ) (hs : s ∈ Ioo 0 R) := hc.continuousAt (isOpen_Ioo.mem_nhds hs)
  have h := intervalIntegral.integral_hasDerivAt_right
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hr.1.le).mpr
      (hi.mono_set (Ioo_subset_Ioo_right hr.2.le)))
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo hcont r hr) (hcont r hr)
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hr.1] with t ht
  rw [intervalIntegral.integral_of_le (le_of_lt ht),setIntegral_congr_set Ioo_ae_eq_Ioc]

private theorem energy_primitive (hf : MemMetricSobolev Ω 2 f)
    (hd : ∀ᵐ y ∂μΩ, HasApproxQFDerivAt f (a y) (L y) y)
    (hx : ball x R ⊆ (Ω : Set X)) (hR : 0 ≤ R) :
    IntegrableOn (fun s => s * dlsBallEnergy f x s) (Ioo 0 R) ∧
    ContinuousOn (fun s => s * dlsBallEnergy f x s) (Ioo 0 R) := by
  have h := (dls_ball_energy_ac hf hd hR hx).1.continuousOn
  rw [uIcc_of_le hR] at h
  have hc := continuousOn_id.mul h
  exact ⟨hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self,hc.mono Ioo_subset_Icc_self⟩

private theorem height_primitive (hf : MemMetricSobolev Ω 2 f)
    (hcont : ContinuousOn f Ω) (hx : ball x R ⊆ (Ω : Set X))
    (hr : r ∈ Ioo 0 R) :
    HasDerivAt (fun t => ∫ y in ball x t, matchingDist (f y) (Sym.replicate Q 0) ^ 2)
      (dlsHeight f x r) r := by
  have hi := ((hf.mono hx).probe_memLp (Sym.replicate Q 0)).integrable_sq
  have h := integral_primitive_deriv (dls_integrable_spheres hi).2
    (dls_height_continuous (hcont.mono hx)) hr
  apply h.congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds hr.2] with t ht
  exact dls_integral_ball_spheres (hi.mono_measure
    (Measure.restrict_mono (ball_subset_ball (le_of_lt ht)) le_rfl))


/-- Integrated identity for rH. The energy term is already averaged
over radii, so the formula holds at every interior radius. -/
theorem dls_height_identity (hb : IsBounded (Ω : Set X))
    (hmin : IsDirMinimizing Ω f) (hcont : ContinuousOn f Ω)
    (hx : ball x R ⊆ (Ω : Set X)) (hr : r ∈ Ioo 0 R) :
    r * dlsHeight f x r = m * (∫ y in ball x r, matchingDist (f y) (Sym.replicate Q 0) ^ 2) +
      2 * ∫ s in Ioo 0 r, s * dlsBallEnergy f x s := by
  have hf := hmin.sobolev
  obtain ⟨a,L,_,_,hd⟩ := dls_memLp_derivative_labels hb hf
  have hc := dls_height_continuous (hcont.mono hx)
  obtain ⟨hi,hc'⟩ := energy_primitive hf hd hx (hr.1.trans hr.2).le
  have h1 : ContinuousOn (fun t => ∫ y in ball x t,
      matchingDist (f y) (Sym.replicate Q 0) ^ 2) (Ioo 0 R) :=
    fun _ ht => (height_primitive hf hcont hx ht).continuousAt.continuousWithinAt
  have h2 : ContinuousOn (fun t => ∫ s in Ioo 0 t, s * dlsBallEnergy f x s) (Ioo 0 R) :=
    fun _ ht => (integral_primitive_deriv hi hc' ht).continuousAt.continuousWithinAt
  refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_Ioo
    (continuousOn_id.mul hc) ((continuousOn_const.mul h1).add (continuousOn_const.mul h2)) hr
  filter_upwards [ae_restrict_mem measurableSet_Ioo,dls_ae_height_identity hb hf hd hx]
    with t ht he
  have hsub := (ball_subset_ball ht.2.le).trans hx
  have hk := dls_integrable_dist_mul
    ((integrableOn_dlsNormalPairing hb hf hd x).mono_set hsub)
  simp only [Pi.mul_apply,Pi.add_apply,id_eq]
  rw [he,dls_integral_ball_spheres hk]
  congr 2
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo,dls_ball_flux hb hmin hd hsub]
    with s hs hp
  rw [dls_surface_dist_mul x hs.1.le,hp]

/-- DLS (3.46), pointwise in the radius. -/
theorem dls_hasDerivAt_height (hb : IsBounded (Ω : Set X))
    (hmin : IsDirMinimizing Ω f) (hcont : ContinuousOn f Ω)
    (hx : ball x R ⊆ (Ω : Set X)) (hr : r ∈ Ioo 0 R) :
    HasDerivAt (dlsHeight f x)
      (((m:ℝ) - 1) / r * dlsHeight f x r + 2 * dlsBallEnergy f x r) r := by
  obtain ⟨_,_,_,_,hd⟩ := dls_memLp_derivative_labels hb hmin.sobolev
  obtain ⟨hi,hc⟩ := energy_primitive hmin.sobolev hd hx (hr.1.trans hr.2).le
  have h := ((height_primitive hmin.sobolev hcont hx hr).const_mul (m:ℝ)).add
    ((integral_primitive_deriv hi hc hr).const_mul 2)
  have hd' : HasDerivAt (fun t => t * dlsHeight f x t)
      (m * dlsHeight f x r + 2 * (r * dlsBallEnergy f x r)) r := by
    apply h.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
    exact dls_height_identity hb hmin hcont hx ht
  have h0 := hr.1.ne'
  have he := hd'.div (hasDerivAt_id' r) h0
  have he' : HasDerivAt (dlsHeight f x)
      (((m * dlsHeight f x r + 2 * (r * dlsBallEnergy f x r)) * r -
        (r * dlsHeight f x r) * 1) / r ^ 2) r := by
    apply he.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hr.1] with t ht
    exact (mul_div_cancel_left₀ _ (ne_of_gt ht)).symm
  convert he' using 1
  field_simp
  ring

/-- DLS Remark 3.14. A zero of the height forces the whole inner
ball to be the zero configuration. -/
theorem dls_zero_of_height_eq_zero (hb : IsBounded (Ω : Set X))
    (hmin : IsDirMinimizing Ω f) (hcont : ContinuousOn f Ω)
    (hx : ball x R ⊆ (Ω : Set X)) (hr : r ∈ Ioo 0 R) (hz : dlsHeight f x r = 0) :
    ∀ y ∈ ball x r, f y = Sym.replicate Q 0 := by
  have h := dls_height_identity hb hmin hcont hx hr
  have hsub := (ball_subset_ball hr.2.le).trans hx
  have hp : 0 ≤ ∫ s in Ioo 0 r, s * dlsBallEnergy f x s := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact mul_nonneg hs.1.le
      (hmin.sobolev.mono ((ball_subset_ball hs.2.le).trans hsub)).hasBallEnergy.nonneg
  let u (y : X) := matchingDist (f y) (Sym.replicate Q 0) ^ 2
  have hi : IntegrableOn u (ball x r) := ((hmin.sobolev.mono hsub).probe_memLp _).integrable_sq
  have he : (∫ y in ball x r, u y) = 0 := by
    rw [hz,mul_zero] at h
    have hm : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
    apply le_antisymm _ (integral_nonneg fun y => sq_nonneg _)
    exact nonpos_of_mul_nonpos_right (show (m:ℝ) * (∫ y in ball x r, u y) ≤ 0 by
      unfold u
      linarith) hm
  have heq := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).mp he
  apply Measure.eqOn_open_of_ae_eq (μ := volume) _ isOpen_ball (hcont.mono hsub)
    (continuousOn_const (c := Sym.replicate Q (0 : Source n)))
  filter_upwards [heq] with y hy
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp hy)

end LeanGeometry.QValued
