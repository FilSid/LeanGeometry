module

public import LeanGeometry.GMT.QValued.DLSComplexPolar

/-! # Radial extension of a loop and its formal polar gradient

The two columns are given in a rotating orthonormal frame. Hence the disk
energy is exactly half the sum of the two squared angular norms. The weak
gradient identity is proved separately by integration by parts.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff RealInnerProductSpace ComplexConjugate

local notation "𝓛" => (2 * Real.pi)
local notation "𝓘" => (Icc 0 (2 * Real.pi))
local notation "𝔻" => (ball (0:ℂ) 1)

variable {n : ℕ} {h : ℝ → Source n}

/-- Tangential unit vector to the unit circle. -/
@[expose] def dlsTangent (t : ℝ) := Complex.I * dlsPhase t

theorem dlsTangent_norm (t : ℝ) : ‖dlsTangent t‖ = 1 := by
  simp [dlsTangent,dlsPhase_norm]

theorem dlsPhase_deriv (t : ℝ) : HasDerivAt dlsPhase (dlsTangent t) t := by
  have hd := ((hasDerivAt_id' t).ofReal_comp.mul_const Complex.I).cexp
  rw [Complex.ofReal_one,one_mul,mul_comm (Complex.exp _) Complex.I] at hd
  exact hd

theorem dlsTangent_deriv (t : ℝ) : HasDerivAt dlsTangent (-dlsPhase t) t := by
  have hd := (dlsPhase_deriv t).const_mul Complex.I
  rw [dlsTangent,← mul_assoc,Complex.I_mul_I,neg_one_mul] at hd
  exact hd

theorem dlsFrame_expand (t : ℝ) (v : ℂ) :
    ⟪dlsPhase t,v⟫ • dlsPhase t + ⟪dlsTangent t,v⟫ • dlsTangent t = v := by
  have hv : ⟪dlsTangent t,v⟫ = (v * conj (dlsPhase t)).im := by
    rw [Complex.inner,dlsTangent,map_mul,Complex.conj_I]
    simp [Complex.mul_re,Complex.mul_im]
    ring
  rw [hv,Complex.inner,dlsTangent,Complex.real_smul,Complex.real_smul,
    ← mul_assoc _ Complex.I _,← add_mul,Complex.re_add_im,mul_assoc,Complex.conj_mul',
    dlsPhase_norm]
  simp

/-- Extension by homogeneity of degree one. -/
@[expose] def dlsRadial (h : ℝ → Source n) (z : ℂ) := ‖z‖ • h (dlsAngle z)

/-- Formal gradient in an angular orthonormal frame. -/
@[expose] def dlsRadialFrame (h : ℝ → Source n) (t : ℝ) : ℂ →L[ℝ] Source n :=
  (innerSL ℝ (dlsPhase t)).smulRight (h t) +
    (innerSL ℝ (dlsTangent t)).smulRight (deriv h t)

theorem dlsRadialFrame_apply (h : ℝ → Source n) (t : ℝ) (v : ℂ) :
    dlsRadialFrame h t v = ⟪dlsPhase t,v⟫ • h t + ⟪dlsTangent t,v⟫ • deriv h t := rfl

theorem dlsRadial_phase {r t : ℝ} (hr : 0 < r) (ht : t ∈ Ioc 0 𝓛) :
    dlsRadial h ((r:ℂ) * dlsPhase t) = r • h t := by
  rw [dlsRadial,dlsAngle_phase hr ht,norm_mul,dlsPhase_norm,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hr]

theorem dlsRadialFrame_density (h : ℝ → Source n) (t : ℝ) :
    dlsPlaneDensity (dlsRadialFrame h t) = ‖h t‖^2 + ‖deriv h t‖^2 := by
  have he := dlsPlaneDensity_mul (dlsRadialFrame h t) (dlsPhase t)
  have ht : ⟪dlsTangent t,dlsPhase t⟫ = 0 := by
    rw [real_inner_comm,Complex.inner,dlsTangent,mul_assoc,Complex.mul_conj',dlsPhase_norm]
    simp
  change _ + ‖dlsRadialFrame h t (dlsTangent t)‖^2 = _ at he
  simpa only [dlsRadialFrame_apply,real_inner_self_eq_norm_sq,dlsPhase_norm,dlsTangent_norm,
    ht,real_inner_comm (dlsTangent t) (dlsPhase t),one_pow,one_smul,zero_smul,add_zero,
    zero_add,one_mul] using he.symm

theorem dlsRadial_memLp (hh : MemLp h 2 (volume.restrict 𝓘)) :
    MemLp (dlsRadial h) 2 (volume.restrict 𝔻) := by
  have hn : MemLp (fun z : ℂ => ‖z‖) ⊤ (volume.restrict 𝔻) := by
    refine memLp_top_of_bound continuous_norm.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    simpa [mem_ball] using (mem_ball_zero_iff.mp hz).le
  exact hn.smul (dlsAngle_memLp hh)

theorem dlsRadialFrame_memLp (hh : MemLp h 2 (volume.restrict 𝓘))
    (hd : MemLp (deriv h) 2 (volume.restrict 𝓘)) (v : ℂ) :
    MemLp (fun z => dlsRadialFrame h (dlsAngle z) v) 2 (volume.restrict 𝔻) := by
  have htop (e : ℝ → ℂ) (hc : Continuous e) (he : ∀ t, ‖e t‖ = 1) :
      MemLp (fun t => ⟪e t,v⟫) ⊤ (volume.restrict 𝓘) :=
    memLp_top_of_bound (hc.inner continuous_const).aestronglyMeasurable ‖v‖
      (Eventually.of_forall fun t => by simpa [he] using norm_inner_le_norm (𝕜 := ℝ) (e t) v)
  have hp := htop _ dlsPhase_smooth.continuous dlsPhase_norm
  have ht := htop _ (continuous_const.mul dlsPhase_smooth.continuous) dlsTangent_norm
  exact dlsAngle_memLp ((hp.smul hh).add (ht.smul hd))

theorem dlsRadial_energy (hh : MemLp h 2 (volume.restrict 𝓘))
    (hd : MemLp (deriv h) 2 (volume.restrict 𝓘)) :
    (∫ z in 𝔻, dlsPlaneDensity (dlsRadialFrame h (dlsAngle z))) =
      (1/2) * ((∫ t in 𝓘, ‖h t‖^2) + ∫ t in 𝓘, ‖deriv h t‖^2) := by
  simp only [dlsRadialFrame_density]
  rw [dlsAngle_integral (fun t => ‖h t‖^2 + ‖deriv h t‖^2), smul_eq_mul,integral_add
    ((memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).mp hh)
    ((memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).mp hd)]

end LeanGeometry.QValued
