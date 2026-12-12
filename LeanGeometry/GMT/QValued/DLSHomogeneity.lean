module

public import LeanGeometry.GMT.QValued.DLSHomogeneityHeight

/-! # Boundary form of Corollary 3.16 and the value at the center -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω : Opens (Source m)} {f g : Source m → Sym (Source n) Q}
  {a : Source m → Fin Q → Source n} {L : Source m → Fin Q → Source m →L[ℝ] Source n}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))

variable {x y : Source m} {r R α : ℝ}
local notation "X" => Source m
local notation "S" => sphere (0:X) 1
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "B" => ball x R
local notation "μB" => volume.restrict B

/-- Continuity up to the boundary extends the exact scaling law to
all pairs of points in the closed ball. -/
theorem IsDLSHomogeneous.closed (h : IsDLSHomogeneous f x R α)
    (hR : 0 < R) (hc : ContinuousOn f (closedBall x R)) (hy : y ∈ closedBall x R)
    {t : ℝ} (ht : 0 < t) (hz : x + t • (y-x) ∈ closedBall x R) :
    f (x + t • (y-x)) = dilate (t ^ α) (f y) := by
  let p (z : X) (s : ℝ) := x + s • (z-x)
  have hmem (z : X) (hm : z ∈ closedBall x R) {s : ℝ} (hs : s ∈ Ioo 0 1) : p z s ∈ B := by
    unfold p
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hs.1.le]
    exact (mul_le_mul_of_nonneg_left ((dist_eq_norm z x).symm.trans_le (mem_closedBall.mp hm))
      hs.1.le).trans_lt (mul_lt_of_lt_one_left hR hs.2)
  have hlim (z : X) (hm : z ∈ closedBall x R) :
      Tendsto (fun s => f (p z s)) (𝓝[<] (1:ℝ)) (𝓝 (f z)) := by
    apply (hc z hm).tendsto.comp
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hp : Continuous (p z) := by unfold p; fun_prop
      simpa only [p,one_smul,add_sub_cancel] using!
        (hp.tendsto 1).mono_left (nhdsWithin_le_nhds : 𝓝[<] (1:ℝ) ≤ 𝓝 1)
    exact (eventually_mem_set.mpr (Ioo_mem_nhdsLT zero_lt_one)).mono fun s hs =>
      ball_subset_closedBall (hmem _ hm hs)
  have he := (dls_dilate_lipschitz (Q := Q) (n := n) (t ^ α)).continuous.continuousAt.tendsto.comp
    (hlim y hy)
  apply tendsto_nhds_unique (hlim _ hz)
  apply he.congr'
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ) < 1)] with s hs
  have heq : x + t • (p y s - x) = p (x + t • (y-x)) s := by
    simp only [p,add_sub_cancel_left,smul_comm t s]
  exact (h _ (hmem _ hy hs) _ ht (heq.symm ▸ hmem _ hz hs)).symm.trans (congrArg f heq)

/-- Corrected DLS (3.41). The ratio of the two radii is required, and
the direction is used only off the center. -/
theorem IsDLSHomogeneous.boundary (h : IsDLSHomogeneous f x R α)
    (hR : 0 < R) (hc : ContinuousOn f (closedBall x R))
    (hy : y ∈ closedBall x R) (hne : y ≠ x) :
    f y = dilate ((dist y x / R) ^ α) (f (x + R • dlsRadialUnit x y)) := by
  have hd : 0 < dist y x := dist_pos.mpr hne
  have hn : ‖dlsRadialUnit x y‖ = 1 := by
    rw [dlsRadialUnit,norm_smul,← dist_eq_norm,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hd.ne']
  have hz : x + R • dlsRadialUnit x y ∈ closedBall x R := by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,hn,
      Real.norm_of_nonneg hR.le,mul_one]
  have eq : x + (dist y x / R) • (x + R • dlsRadialUnit x y - x) = y := by
    rw [add_sub_cancel_left,smul_smul,div_mul_cancel₀ _ hR.ne',dlsRadialUnit,
      ← dist_eq_norm,smul_inv_smul₀ hd.ne',add_sub_cancel]
  have hh := h.closed hR hc hz (div_pos hd hR) (eq.symm ▸ hy)
  rwa [eq] at hh

/-- Positive homogeneity forces all sheets at the center to vanish. -/
theorem IsDLSHomogeneous.center (h : IsDLSHomogeneous f x R α)
    (hR : 0 < R) (hα : 0 < α) : f x = Sym.replicate Q 0 := by
  have hfix : f x = dilate ((2:ℝ) ^ α) (f x) := by
    simpa using h x (mem_ball_self hR) 2 (by norm_num) (by simpa using (mem_ball_self (x := x) hR))
  have he := dls_matchingDist_dilate ((2:ℝ)^α) (f x) (Sym.replicate Q 0)
  rw [← hfix,dls_dilate_zero,abs_of_pos (by positivity)] at he
  apply dist_eq_zero.mp
  have ht : 1 < (2:ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
  have hh : ((2:ℝ) ^ α - 1) * matchingDist (f x) (Sym.replicate Q 0) = 0 := by
    rw [sub_mul,one_mul,← he,sub_self]
  exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr ht.ne')

/-- The boundary formula for positive degree can also include y=x.
At degree zero no vanishing at the center is imposed. -/
theorem IsDLSHomogeneous.boundary_of_pos (h : IsDLSHomogeneous f x R α)
    (hR : 0 < R) (hc : ContinuousOn f (closedBall x R))
    (hy : y ∈ closedBall x R) (hα : 0 < α) :
    f y = dilate ((dist y x / R) ^ α) (f (x + R • dlsRadialUnit x y)) := by
  by_cases hne : y = x
  · subst y
    simp only [dlsRadialUnit,sub_self,smul_zero,add_zero,h.center hR hα,dls_dilate_zero]
  exact h.boundary hR hc hy hne


/-- The corrected boundary identity is equivalent to homogeneity at
every nonnegative degree. At degree zero the identity at x is tautological. -/
theorem dls_homogeneous_iff_boundary (hR : 0 < R) (hc : ContinuousOn f (closedBall x R))
    (hα : 0 ≤ α) :
    IsDLSHomogeneous f x R α ↔ ∀ y ∈ closedBall x R,
      f y = dilate ((dist y x / R) ^ α) (f (x + R • dlsRadialUnit x y)) := by
  constructor
  · intro h y hy
    rcases hα.eq_or_lt with h₀ | h₀
    · by_cases hy' : y = x
      · simp [hy',← h₀,dlsRadialUnit]
      exact h.boundary hR hc hy hy'
    exact h.boundary_of_pos hR hc hy h₀
  intro h y hy t ht hz
  have hdist : dist (x + t • (y-x)) x = t * dist y x := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.le,dist_eq_norm]
  have hdir : dlsRadialUnit x (x + t • (y-x)) = dlsRadialUnit x y := by
    rw [dlsRadialUnit,dlsRadialUnit,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.le,
      mul_inv_rev,smul_smul,mul_assoc,inv_mul_cancel₀ ht.ne',mul_one]
  rw [h _ (ball_subset_closedBall hz),h _ (ball_subset_closedBall hy),hdist,hdir,dilate_mul,
    mul_div_assoc,Real.mul_rpow ht.le (div_nonneg dist_nonneg hR.le)]

/-- DLS Corollary 3.16 in the corrected boundary form, assuming the
continuous representative is defined on the **closed** ball. -/
theorem dls_formula_3_41 [NeZero m] (hb : IsBounded (Ω : Set X))
    (hmin : IsDirMinimizing Ω f) (hcont : ContinuousOn f Ω)
    (hR : 0 < R) (hx : B ⊆ (Ω : Set X)) (hp : ∀ s ∈ Ioo 0 R, 0 < dlsHeight f x s)
    (hc : ContinuousOn f (closedBall x R)) (hα : 0 ≤ α) :
    (∀ s ∈ Ioo 0 R, dlsFrequency f x s = α) ↔ ∀ y ∈ closedBall x R,
      f y = dilate ((dist y x / R) ^ α) (f (x + R • dlsRadialUnit x y)) :=
  (dls_corollary_3_16 hb hmin hcont hR hx hp).trans (dls_homogeneous_iff_boundary hR hc hα)

end LeanGeometry.QValued
