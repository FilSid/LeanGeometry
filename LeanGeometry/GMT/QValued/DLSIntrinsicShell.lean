module

public import LeanGeometry.GMT.QValued.DLSIntrinsicEnergy
public import LeanGeometry.GMT.QValued.DLSAnnulus
import LeanGeometry.GMT.QValued.LipschitzSobolev

/-! # Intrinsic interpolation along radial lines -/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric TopologicalSpace Bornology Topology
open scoped ENNReal NNReal
attribute [local instance] matchingMetric

variable {d n Q : ℕ} {a R r ε F G D : ℝ}
local notation "X" => Source (d+1)
local notation "S" => (sphere (0:X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "Z" => Sym (Source n) Q
local notation "𝒜" => dlsAnnulus (0:X) a R
local notation "μA" => volume.restrict (𝒜 : Set X)
local notation "M" => ((d+1:ℕ):ℝ)
local notation "E" => dlsIntrinsicEnergyCost Q
variable {f g : sphere (0:Source (d+1)) 1 → Sym (Source n) Q}

/-- A constant tuple has zero Dirichlet energy. -/
theorem dls_constant_energy {U : Opens (Source (d+1))} (hb : IsBounded (U : Set X)) (T : Z) :
    HasDirichletEnergy (U : Set X) (fun _ => T) 0 := by
  obtain ⟨h,h'⟩ := memMetricSobolev_of_lipschitz (U : Set X) U.isOpen hb
    (K:=0) (u:=fun _ => T) (fun _ _ => by change dist T T ≤ _; simp) 2 one_le_two
  obtain ⟨D,hD,-⟩ := h.existsUnique_dirichletEnergy U.isOpen hb
  have he : D = 0 := le_antisymm (by simpa using hD.le_bound_integral h') hD.nonneg
  rwa [← he]

private theorem weight_le (hd : 2 ≤ d+1) (ha : 0 < a) (hR : a < R) (hu : R ≤ 1) :
    (∫ t in Ioo a R, t^d * (t⁻¹)^2) ≤ (R-a)/a := by
  calc
    _ ≤ ∫ _ in Ioo a R, a⁻¹ := by
      have hi : IntegrableOn (fun t : ℝ => t^d * (t⁻¹)^2) (Ioo a R) := by
        have h : ContinuousOn (fun t : ℝ => t^d * (t⁻¹)^2) (Icc a R) :=
          (continuous_pow d).continuousOn.mul
            ((continuousOn_id.inv₀ (fun t (ht : t ∈ Icc a R) => (ha.trans_le ht.1).ne')).pow _)
        exact (h.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
      apply setIntegral_mono_on hi (integrableOn_const measure_Ioo_lt_top.ne) measurableSet_Ioo
      intro t ht
      have ht0 := ha.trans ht.1
      have ht' : t^d ≤ t := by
        simpa only [pow_one] using pow_le_pow_of_le_one ht0.le (ht.2.le.trans hu)
          (show 1 ≤ d by omega)
      refine (mul_le_mul_of_nonneg_right ht' (sq_nonneg _)).trans ?_
      rw [sq,← mul_assoc,mul_inv_cancel₀ ht0.ne',one_mul]
      simpa only [one_div] using one_div_le_one_div_of_le ha ht.1.le
    _ = _ := by
      rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr hR.le),
        div_eq_mul_inv]

/-- Radial energy on a shell in the closed unit ball, with an estimate
uniform whenever the ratio of radii is bounded. -/
theorem HasSphereDirichletEnergy.shell (hd : 2 ≤ d+1) (ha : 0 < a)
    (hR : a < R) (hu : R ≤ 1) (hf : HasSphereDirichletEnergy 1 f F) :
    ∃ D : ℝ, HasDirichletEnergy 𝒜 (f ∘ dlsDirection (0:X)) D ∧ D ≤ (R-a)/a * F := by
  have h : IsDLSShell (0:X) a R 𝒜 := IsDLSShell.annulus _ ha.le hR
  obtain ⟨hf,b,hb,rfl⟩ := hf
  obtain ⟨D,hD,-⟩ := (hf.radial hd h (Or.inr ha)).existsUnique_dirichletEnergy h.isOpen
    (isBounded_ball.subset sdiff_subset)
  simp only [one_pow,div_one,one_mul]
  exact ⟨D,hD,(hb.1.radial_energy hd h (Or.inr ha) hD).trans
    (mul_le_mul_of_nonneg_right (weight_le hd ha hR hu)
      (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))⟩

variable [NeZero Q]

/-- Interpolate between two angular profiles over the annulus (a,R). -/
@[expose] def dlsShellPath (a R : ℝ) (f g : S → Z) (y : X) :=
  dlsIntrinsicPath ((dist y 0 - a)/(R-a)) (f (dlsDirection 0 y)) (g (dlsDirection 0 y))

omit [NeZero Q] in
theorem dlsShellTime_lipschitz (hR : a < R) :
    LipschitzWith ⟨(R-a)⁻¹,inv_nonneg.mpr (sub_nonneg.mpr hR.le)⟩
      (fun y : X => (dist y 0 - a)/(R-a)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos (sub_pos.mpr hR),
    div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (abs_dist_sub_le _ _ _) (inv_nonneg.mpr (sub_nonneg.mpr hR.le))

omit [NeZero Q] in
private theorem shell_discrepancy (hd : 2 ≤ d+1) (ha : 0 < a) (hR : a < R) (hu : R ≤ 1)
    (hi : Integrable (fun y => dist (f (dlsDirection 0 y)) (g (dlsDirection 0 y))^2) μA) :
    (∫ y, dist (f (dlsDirection 0 y)) (g (dlsDirection 0 y))^2 ∂μA) ≤
      (R-a)*R * ∫ θ : S, dist (f θ) (g θ)^2 ∂σ := by
  have h : IsDLSShell (0:X) a R 𝒜 := IsDLSShell.annulus _ ha.le hR
  rw [h.integral_spheres hi]
  calc
    _ = (∫ t in Ioo a R, t^d) * ∫ θ : S, dist (f θ) (g θ)^2 ∂σ := by
      rw [← integral_mul_const]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      simp only [dls_direction_polar _ (ha.trans ht.1),Nat.add_sub_cancel]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun _ => sq_nonneg _)
      have h' : (∫ t in Ioo a R, t^d) ≤ ∫ _ in Ioo a R, R := by
        apply setIntegral_mono_on ((continuous_pow d).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
          (integrableOn_const measure_Ioo_lt_top.ne) measurableSet_Ioo
        intro t ht
        refine le_trans ?_ ht.2.le
        simpa only [pow_one] using pow_le_pow_of_le_one (ha.trans ht.1).le (ht.2.le.trans hu)
          (show 1 ≤ d by omega)
      rwa [setIntegral_const,smul_eq_mul,Real.volume_real_Ioo,max_eq_left (sub_nonneg.mpr hR.le)] at h'

/-- Shell cost in terms of the two exact radial energies and the
discrepancy on the unit sphere. -/
theorem dlsShellPath_energy (hd : 2 ≤ d+1) (ha : 0 < a) (hR : a < R) (hu : R ≤ 1)
    (hf : HasDirichletEnergy 𝒜 (f ∘ dlsDirection (0:X)) F)
    (hg : HasDirichletEnergy 𝒜 (g ∘ dlsDirection (0:X)) G) :
    ∃ D : ℝ, HasDirichletEnergy 𝒜 (dlsShellPath a R f g) D ∧
      D ≤ E * (F + G + M * (R/(R-a)) * (∫ θ : S, dist (f θ) (g θ)^2 ∂σ)) := by
  have hb : IsBounded (𝒜 : Set X) := isBounded_ball.subset sdiff_subset
  obtain ⟨D,hD,h⟩ := dls_intrinsic_energy hb hf hg (dlsShellTime_lipschitz hR)
  obtain ⟨b,hb'⟩ := hf.1.2.2
  obtain ⟨c,hc'⟩ := hg.1.2.2
  have hh := shell_discrepancy (f:=f) (g:=g) hd ha hR hu
    (hb'.dist_scalar hb one_le_two hc').1.integrable_sq
  refine ⟨D,hD,h.trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _)
    (dlsIntrinsicEnergyCost_pos Q).le)⟩
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ M * ((R-a)⁻¹)^2)).trans_eq ?_
  have ht := sub_pos.mpr hR
  field_simp

end LeanGeometry.QValued
