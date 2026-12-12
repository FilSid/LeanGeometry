module

public import LeanGeometry.GMT.QValued.DLSBlowupLower

/-!
# Nonvanishing on inner balls

Use frequency monotonicity on a compact interval of positive height.
Logarithmic growth then precludes an interior endpoint at positive radius.
For a minimizer vanishing at the center this gives strictly positive energy
at all radii unless the map is identically zero.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {m n Q : ℕ} [NeZero m] {f : Source m → Sym (Source n) Q}
  {x : Source m} {Ω : Opens (Source m)} {R s t r : ℝ}
local notation "X" => Source m
local notation "H" => dlsHeight f x
local notation "N" => dlsNormalizedHeight f x
local notation "D" => dlsBallEnergy f x
local notation "I" => dlsFrequency f x
variable (hb : IsBounded (Ω : Set (Source m)))
  (hmin : IsDirMinimizing Ω f) (hc : ContinuousOn f Ω) (hx : ball x R ⊆ (Ω : Set (Source m)))

include hb hmin hc hx

private theorem frequency_le_on (hs : 0 < s) (ht : t < R) (hst : s ≤ t)
    (hp : ∀ u ∈ Icc s t, 0 < H u) : I s ≤ I t := by
  have hR := (hs.trans_le hst).trans ht
  have hsub : Icc s t ⊆ Ioo 0 R := Icc_subset_Ioo hs ht
  obtain ⟨_,L,_,_,hd⟩ := dls_memLp_derivative_labels hb hmin.sobolev
  obtain ⟨hac,hder⟩ := dls_ball_energy_ac hmin.sobolev hd hR.le hx
  apply dls_ac_le hst
  · have hs' : uIcc s t ⊆ Ioo 0 R := by rwa [uIcc_of_le hst]
    have hD := hac.mono (hs'.trans (Ioo_subset_Icc_self.trans Icc_subset_uIcc))
    have hH := dls_height_contDiff hb hmin hc hR hx
    have h := (contDiffOn_id.div (hH.mono hsub) (fun u hu => (hp u hu).ne')).mono
      (show uIcc s t ⊆ Icc s t by rw [uIcc_of_le hst])
    apply (h.absolutelyContinuousOnInterval.mul hD).congr
    intro u _
    simp only [Pi.div_apply,Pi.mul_apply,id_eq,dlsFrequency]
    ring
  · have hsub' : Ioo s t ⊆ Ioo 0 R := Ioo_subset_Icc_self.trans hsub
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset hsub' hder,
      ae_restrict_of_ae_restrict_of_subset hsub' (dls_proposition_3_2 hb hmin hd hx),
      ae_restrict_of_ae_restrict_of_subset hsub' (dls_ae_radial_defect hb hmin hd hx)]
      with u hu hD he hdef
    have hu' := hsub' hu
    have hp' := hp _ (Ioo_subset_Icc_self hu)
    have h := ((hasDerivAt_id' u).fun_mul hD).div
      (dls_hasDerivAt_height hb hmin hc hx hu') hp'.ne'
    rw [show (fun i => i * D i) / H = I from rfl] at h
    rw [h.deriv]
    have hn := (hdef (D u / H u)).1
    have hh := div_pos (mul_pos (by norm_num : (0:ℝ) < 2) hu'.1) hp'
    refine le_trans (mul_nonneg hh.le hn) (le_of_eq ?_)
    have hu₀ := hu'.1
    have he' := he.1
    rw [show u * dlsSurfaceIntegral x u (fun y => dlsSheetEnergy (L y)) = ((m:ℝ)-2)*D u +
      2*u*dlsSurfaceIntegral x u (fun y => dlsNormalEnergy x y (L y)) from by linarith only [he']]
    field_simp
    ring


omit hb hmin hc hx [NeZero m] in
private theorem normalized_mean (hr : 0 < r) : N r = dlsSphereMeanSq f x r := by
  change (r^(m-1) * dlsSphereMeanSq f x r) / r^(m-1) = _
  exact mul_div_cancel_left₀ _ (pow_pos hr _).ne'

private theorem mean_mono (ht : t < R) : MonotoneOn (dlsSphereMeanSq f x) (Icc 0 t) := by
  have h := dlsSphereMeanSq_continuous (hc.mono ((closedBall_subset_ball ht).trans hx))
  have hd (s : ℝ) (hs : s ∈ interior (Icc 0 t)) := by
    rw [interior_Icc] at hs
    exact dlsSphereMeanSq_deriv hb hmin hc hx (r:=s) ⟨hs.1,hs.2.trans ht⟩
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t) h
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
  intro s hs
  rw [(hd s hs).deriv]
  rw [interior_Icc] at hs
  have hh := (hmin.sobolev.mono ((ball_subset_ball (hs.2.trans ht).le).trans hx)).hasBallEnergy.nonneg
  exact div_nonneg (mul_nonneg (by norm_num) hh) (Real.rpow_pos_of_pos hs.1 _).le

private theorem nonvanishing (hr : 0 < r) (ht : t < R) (hrt : r ≤ t)
    (hp : 0 < N t) : 0 < N r := by
  have ht₀ := hr.trans_le hrt
  have hsub : Icc r t ⊆ Ioo 0 R := Icc_subset_Ioo hr ht
  have hC : ContinuousOn N (Icc r t) :=
    ((dls_height_continuous (hc.mono hx)).mono hsub).div
      (continuousOn_id.pow _) (fun _ h => (pow_pos (hsub h).1 _).ne')
  have hmo : MonotoneOn N (Icc r t) := by
    intro a ha b hb' hab
    rw [normalized_mean (hsub ha).1,normalized_mean (hsub hb').1]
    exact mean_mono hb hmin hc hx ht ⟨(hsub ha).1.le,ha.2⟩ ⟨(hsub hb').1.le,hb'.2⟩ hab
  have hbound := mul_pos (Real.rpow_pos_of_pos (div_pos hr ht₀) (2*I t)) hp
  by_contra! hn
  obtain ⟨c,hc₀,hc'⟩ := exists_between (lt_min hp hbound)
  obtain ⟨hct,hcl⟩ := lt_min_iff.mp hc'
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc hrt hC (show c ∈ Icc (N r) (N t) from
    ⟨hn.trans hc₀.le,hct.le⟩)
  have hs₀ := (hsub hs).1
  have hs' : Icc s t ⊆ Icc r t := Icc_subset_Icc hs.1 le_rfl
  have hN (u : ℝ) (hu : u ∈ Icc s t) : 0 < N u := hc₀.trans_le (he ▸ hmo hs (hs' hu) hu.1)
  have hH (u : ℝ) (hu : u ∈ Icc s t) : 0 < H u := by
    have h := hN u hu
    rw [dlsNormalizedHeight,lt_div_iff₀ (pow_pos (hsub (hs' hu)).1 _),zero_mul] at h
    exact h
  have hI : MonotoneOn I (Icc s t) := fun _ ha _ hb' hab =>
    frequency_le_on hb hmin hc hx (hsub (hs' ha)).1 (hsub (hs' hb')).2 hab
      (fun _ hu => hH _ (Icc_subset_Icc ha.1 hb'.2 hu))
  have hg := (dls_log_growth hs₀ hs.2 hN (hC.mono hs') hI
    (fun u hu => dls_log_height_derivative hb hmin hc hx (hsub (hs' (Ioo_subset_Icc_self hu)))
      (hH u (Ioo_subset_Icc_self hu)))).1
  have hi : 0 ≤ 2 * I t := mul_nonneg (by norm_num) (dls_frequency_nonneg
    (hmin.sobolev.mono ((ball_subset_ball ht.le).trans hx)) ht₀.le)
  exact hcl.not_ge ((mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (div_pos hr ht₀).le
    (div_le_div_of_nonneg_right hs.1 ht₀.le) hi) hp.le).trans (hg.trans_eq he))

/-- If a continuous minimizer is nonzero somewhere on a ball, its height
is positive on each concentric interior sphere. -/
theorem dls_ball_height_pos (hy : ∃ y ∈ ball x R, f y ≠ Sym.replicate Q 0)
    (hr : r ∈ Ioo 0 R) : 0 < H r := by
  obtain ⟨y,hy,hy'⟩ := hy
  obtain ⟨t,ht,ht'⟩ := exists_between (max_lt hr.2 (mem_ball.mp hy))
  obtain ⟨hrt,hyt⟩ := max_lt_iff.mp ht
  have ht₀ := hr.1.trans hrt
  have hp : 0 < H t := lt_of_le_of_ne (dls_height_nonneg f x ht₀.le)
    (fun he => hy' (dls_zero_of_height_eq_zero hb hmin hc hx ⟨ht₀,ht'⟩ he.symm y
      (mem_ball.mpr hyt)))
  have h := nonvanishing hb hmin hc hx hr.1 ht' hrt.le (div_pos hp (pow_pos ht₀ _))
  rwa [dlsNormalizedHeight,lt_div_iff₀ (pow_pos hr.1 _),zero_mul] at h


/-- At a zero of a continuous minimizer, nontriviality on the outer ball
implies positive energy at every strictly smaller radius. -/
theorem dls_ball_energy_pos (hz : f x = Sym.replicate Q 0)
    (hy : ∃ y ∈ ball x R, f y ≠ Sym.replicate Q 0) (hr : r ∈ Ioo 0 R) :
    0 < D r := by
  have hp := dls_ball_height_pos hb hmin hc hx hy hr
  by_contra! hd
  obtain ⟨a,L,_,_,ha⟩ := dls_memLp_derivative_labels hb hmin.sobolev
  have hs := (ball_subset_ball hr.2.le).trans hx
  have hI : IntegrableOn (fun y => dlsSheetEnergy (L y)) (ball x r) :=
    (dls_dirichlet_of_approx (Ω:=⟨ball x r,isOpen_ball⟩) isBounded_ball
      (hmin.sobolev.mono hs) (ae_restrict_of_ae_restrict_of_subset hs ha)).1
  have hle (s : ℝ) (hs' : s ∈ Ioo 0 r) : D s ≤ 0 := by
    refine le_trans ?_ hd
    rw [dls_ball_energy_eq hmin.sobolev ha ((ball_subset_ball hs'.2.le).trans hs),
      dls_ball_energy_eq hmin.sobolev ha hs]
    exact setIntegral_mono_set hI (.of_forall fun _ => dlsSheetEnergy_nonneg _)
      (Eventually.of_forall fun _ h => ball_subset_ball hs'.2.le h)
  have hder (s : ℝ) (hs' : s ∈ interior (Icc 0 r)) := by
    rw [interior_Icc] at hs'
    exact dlsSphereMeanSq_deriv hb hmin hc hx (r:=s) ⟨hs'.1,hs'.2.trans hr.2⟩
  have hC := dlsSphereMeanSq_continuous (hc.mono ((closedBall_subset_ball hr.2).trans hx))
  have hmono : AntitoneOn (dlsSphereMeanSq f x) (Icc 0 r) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 r) hC
      (fun s hs' => (hder s hs').differentiableAt.differentiableWithinAt)
    intro s hs'
    rw [(hder s hs').deriv]
    rw [interior_Icc] at hs'
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (hle s hs')) (Real.rpow_pos_of_pos hs'.1 _).le
  have h := hmono (left_mem_Icc.mpr hr.1.le) (right_mem_Icc.mpr hr.1.le) hr.1.le
  have hzero : dlsSphereMeanSq f x 0 = 0 := by simp [dlsSphereMeanSq,hz,matchingDist_self]
  rw [hzero,← normalized_mean hr.1] at h
  exact h.not_gt (div_pos hp (pow_pos hr.1 _))


omit hx in
private theorem zero_on_ball (hz : x ∈ interior {y | f y = Sym.replicate Q 0})
    (hs : ball x R ⊆ (Ω : Set X)) : ball x R ⊆ {y | f y = Sym.replicate Q 0} := by
  intro y hy
  by_contra hn
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  have hR := dist_nonneg.trans_lt (mem_ball.mp hy)
  obtain ⟨s,hs₀,hst⟩ := exists_between (lt_min hR hε)
  obtain ⟨hsR,hse⟩ := lt_min_iff.mp hst
  have hp := dls_ball_height_pos hb hmin hc hs ⟨y,hy,hn⟩ ⟨hs₀,hsR⟩
  have he (θ : sphere (0:X) 1) : f (x + s • θ.val) = Sym.replicate Q 0 :=
    hsub (mem_ball.mpr ((dls_dist_polar x hs₀.le θ).trans_lt hse))
  simp [dlsHeight,dlsSurfaceIntegral,he,matchingDist_self] at hp

omit hx in
/-- The interior of the zero set is empty for a nontrivial continuous
minimizer on a connected open domain. -/
theorem dls_no_open_zero (hΩ : IsPreconnected (Ω : Set X))
    (hy : ∃ y ∈ (Ω : Set X), f y ≠ Sym.replicate Q 0) {z : X} (hz : z ∈ (Ω : Set X)) :
    z ∉ interior {y | f y = Sym.replicate Q 0} := by
  let U := interior {y | f y = Sym.replicate Q 0}
  intro h
  obtain ⟨y,hy,hy'⟩ := hy
  apply hy'
  change y ∈ {w | f w = Sym.replicate Q 0}
  apply interior_subset
  apply hΩ.subset_of_closure_inter_subset (u:=U) isOpen_interior ⟨z,hz,h⟩ _ hy
  rintro v ⟨hv,hv'⟩
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp Ω.isOpen v hv'
  obtain ⟨w,hw,hw'⟩ := Metric.mem_closure_iff.mp hv (ε/2) (by positivity)
  have hsub' : ball w (ε/2) ⊆ (Ω : Set X) := by
    intro u hu
    apply hsub
    apply mem_ball.mpr
    exact (dist_triangle_right u v w).trans_lt (by linarith [mem_ball.mp hu])
  exact mem_interior_iff_mem_nhds.mpr (mem_of_superset
    (isOpen_ball.mem_nhds (mem_ball.mpr hw')) (zero_on_ball hb hmin hc hw hsub'))

/-- Positive energy at every zero of a nontrivial minimizer on a connected
bounded open set, with no geometric regularity required of the boundary. -/
theorem dls_ball_energy_pos_connected (hΩ : IsPreconnected (Ω : Set X))
    (hz : f x = Sym.replicate Q 0) (hy : ∃ y ∈ (Ω : Set X), f y ≠ Sym.replicate Q 0)
    (hr : r ∈ Ioo 0 R) : 0 < D r := by
  apply dls_ball_energy_pos hb hmin hc hx hz _ hr
  by_contra! hn
  have hR := hr.1.trans hr.2
  exact dls_no_open_zero hb hmin hc hΩ hy (hx (mem_ball_self hR))
    (mem_interior_iff_mem_nhds.mpr (mem_of_superset (ball_mem_nhds x hR)
      (fun y h => hn y h)))

end LeanGeometry.QValued
