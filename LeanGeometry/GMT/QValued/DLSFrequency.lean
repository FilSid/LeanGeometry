module

public import LeanGeometry.GMT.QValued.DLSFrequencyAC
public import LeanGeometry.GMT.QValued.DLSRadialDefect
public import LeanGeometry.GMT.QValued.DLSStationarity

/-! # DLS Theorem 3.15, Almgren frequency monotonicity

The derivative has the factor two in item (13) of the authors'
errata. The frequency is nonnegative, including the zero value for
nonzero constants. We use the continuous representative as in Remark 3.14.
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
private theorem frequency_derivative_algebra {D H d N : ℝ} (hH : 0 < H)
    (he : ((m:ℝ)-2)*D = r*d - 2*r*N) (hr : 0 < r) :
    (((1*D + r*d)*H - (r*D)*(((m:ℝ)-1)/r*H + 2*D))/H^2) =
      2*r/H * (N - 2*(D/H)*D + (D/H)^2*H) := by
  rw [show r*d = ((m:ℝ)-2)*D + 2*r*N from by linarith]
  field_simp
  ring

/-- Corrected (3.47), with the equality case of the radial square. -/
theorem dls_frequency_derivative (hb : IsBounded (Ω : Set X))
    (hmin : IsDirMinimizing Ω f) (hcont : ContinuousOn f Ω)
    (hd : ∀ᵐ y ∂μΩ, HasApproxQFDerivAt f (a y) (L y) y)
    (hR : 0 < R) (hx : ball x R ⊆ (Ω : Set X))
    (hp : ∀ s ∈ Ioo 0 R, 0 < dlsHeight f x s) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 R),
      let D := dlsBallEnergy f x r
      let H := dlsHeight f x r
      let N := dlsSurfaceIntegral x r (fun y => dlsNormalEnergy x y (L y))
      HasDerivAt (dlsFrequency f x) (2*r*(N*H - D^2)/H^2) r ∧
      0 ≤ deriv (dlsFrequency f x) r ∧
      (deriv (dlsFrequency f x) r = 0 ↔ ∀ᵐ θ : S ∂σ,
        let y := x + r • (θ : X)
        ∀ i, L y i (dlsRadialUnit x y) = (D / H) • a y i) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    (dls_ball_energy_ac hmin.sobolev hd hR.le hx).2,
    dls_proposition_3_2 hb hmin hd hx,dls_ae_radial_defect hb hmin hd hx]
    with r hr hD he hdef
  have hH := dls_hasDerivAt_height hb hmin hcont hx hr
  have hpos := hp r hr
  have h := ((hasDerivAt_id' r).fun_mul hD).div hH hpos.ne'
  rw [show (fun i => i * dlsBallEnergy f x i) / dlsHeight f x = dlsFrequency f x from rfl,
    frequency_derivative_algebra hpos he.1 hr.1] at h
  have hscale := div_pos (mul_pos (by norm_num : (0:ℝ) < 2) hr.1) hpos
  obtain ⟨hn,hz⟩ := hdef (dlsBallEnergy f x r / dlsHeight f x r)
  dsimp only
  refine ⟨?_,?_,?_⟩
  · convert h using 1
    field_simp
    ring
  · rw [h.deriv]
    exact mul_nonneg hscale.le hn
  · rw [h.deriv,mul_eq_zero,or_iff_right hscale.ne']
    exact hz

/-- DLS Theorem 3.15. R may be the full distance to the boundary.
On the nonvanishing alternative the frequency is AC on every compact
subinterval and has a finite nonnegative limit at the center. -/
theorem dls_theorem_3_15 (hb : IsBounded (Ω : Set X))
    (hmin : IsDirMinimizing Ω f) (hcont : ContinuousOn f Ω)
    (hR : 0 < R) (hx : ball x R ⊆ (Ω : Set X)) :
    (∃ r ∈ Ioo 0 R, ∀ y ∈ ball x r, f y = Sym.replicate Q 0) ∨
    ((∀ s ∈ Ioo 0 R, 0 < dlsHeight f x s ∧ 0 ≤ dlsFrequency f x s) ∧
      (∀ s ∈ Ioo 0 R, ∀ t ∈ Ioo 0 R, AbsolutelyContinuousOnInterval (dlsFrequency f x) s t) ∧
      MonotoneOn (dlsFrequency f x) (Ioo 0 R) ∧
      ∃ α : ℝ, 0 ≤ α ∧ (∀ s ∈ Ioo 0 R, α ≤ dlsFrequency f x s) ∧
        Tendsto (dlsFrequency f x) (𝓝[>] 0) (𝓝 α)) := by
  by_cases hz : ∃ r ∈ Ioo 0 R, dlsHeight f x r = 0
  · obtain ⟨s,hs,he⟩ := hz
    exact Or.inl ⟨s,hs,dls_zero_of_height_eq_zero hb hmin hcont hx hs he⟩
  have hp (s : ℝ) (hs : s ∈ Ioo 0 R) : 0 < dlsHeight f x s :=
    lt_of_le_of_ne (dls_height_nonneg _ _ hs.1.le) fun he => hz ⟨s,hs,he.symm⟩
  have hn (s : ℝ) (hs : s ∈ Ioo 0 R) := dls_frequency_nonneg
    (hmin.sobolev.mono ((ball_subset_ball hs.2.le).trans hx)) hs.1.le
  have hac := dls_frequency_ac hb hmin hcont hx hp
  obtain ⟨_,_,_,_,hd⟩ := dls_memLp_derivative_labels hb hmin.sobolev
  have hm := dls_ac_monotone hac ((dls_frequency_derivative hb hmin hcont hd hR hx hp).mono
    fun _ h => h.2.1)
  exact Or.inr ⟨fun s hs => ⟨hp s hs,hn s hs⟩,hac,hm,dls_limit_at_zero hR hm hn⟩

end LeanGeometry.QValued
