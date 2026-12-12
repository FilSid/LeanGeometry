module

public import LeanGeometry.GMT.QValued.DLSRadialEnergy
public import LeanGeometry.GMT.QValued.DLSBlendPointwise
import LeanGeometry.GMT.QValued.DLSAnnulusPoincare

/-!
# Integrating the radial and angular bounds for annular interpolation
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric
open scoped ENNReal ContDiff Topology

variable {m : ℕ}
local notation "X" => Source m
local notation "S" => (sphere (0 : X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
attribute [local instance] matchingMetric

variable {a R : ℝ}

theorem IsDLSShell.integral_le [NeZero m] {x : Source m} {Ω : Set (Source m)}
    (h : IsDLSShell x a R Ω) (ha : 0 < a) {u : X → ℝ} (hu : IntegrableOn u Ω)
    {W : S → ℝ} (hw : Integrable W σ)
    (hle : ∀ᵐ y ∂volume.restrict Ω, (dist y x)^(m-1) * u y ≤
      dlsShellWeight a R (dist y x) * W (dlsDirection x y)) :
    (∫ y in Ω, u y) ≤ 2 * (R-a) / R * ∫ θ : S, W θ ∂σ := by
  let v (t : ℝ) := dlsShellWeight a R t / t^(m-1)
  have hcont : ContinuousOn (dlsShellWeight a R) (Icc a R) :=
    (continuousOn_const.div (continuousOn_id.pow 2)
      (fun t (ht : t ∈ Icc a R) => pow_ne_zero _ (ha.trans_le ht.1).ne')).add continuousOn_const
  have hi : IntegrableOn (fun t => t^(m-1) * v t) (Ioo a R) := by
    refine ((hcont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self).congr_fun
      (fun t ht => ?_) measurableSet_Ioo
    exact (mul_div_cancel₀ _ (pow_ne_zero _ (ha.trans ht.1).ne')).symm
  have hi' := h.integrable_product hi hw
  refine (integral_mono_ae hu hi' ?_).trans_eq ?_
  · have hne : ∀ᵐ y ∂volume, y ≠ x := by simp [ae_iff]
    filter_upwards [hle,ae_restrict_of_ae hne] with y hy hyx
    have hd := dist_pos.mpr hyx
    change u y ≤ v (dist y x) * W _
    unfold v
    rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos hd _),mul_comm]
    exact hy
  rw [h.integral_spheres hi', ← dls_shellWeight_integral ha h.lt, ← integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have ht0 := ha.trans ht.1
  simp only [dls_direction_polar x ht0,dls_dist_polar x ht0.le,integral_const_mul]
  rw [← mul_assoc, show t^(m-1) * v t = dlsShellWeight a R t from
    mul_div_cancel₀ _ (pow_ne_zero _ ht0.ne')]

variable {n Q : ℕ}
local notation "Z" => Sym (Source n) Q
local instance blendMatchingBorel (n Q : ℕ) : MeasurableSpace (Sym (Source n) Q) := borel _

theorem MemSphereSobolev.memLp_dist {f g : S → Z} (hf : MemSphereSobolev 2 f)
    (hg : MemSphereSobolev 2 g) : MemLp (fun θ => matchingDist (f θ) (g θ)) 2 σ := by
  let : ProperSpace Z := matching_properSpace
  let : BorelSpace Z := ⟨rfl⟩
  let T : Z := Sym.replicate Q 0
  obtain ⟨_,hm,_,hb⟩ := hf
  obtain ⟨_,hm',_,hc⟩ := hg
  refine (((hb.2 T).1).add (hc.2 T).1).mono'
    (hm.dist hm').aestronglyMeasurable (.of_forall fun θ => ?_)
  change ‖dist (f θ) (g θ)‖ ≤ dist (f θ) T + dist (g θ) T
  rw [Real.norm_of_nonneg dist_nonneg]
  exact dist_triangle_right _ _ _

/-- The angular integral of the pointwise majorant. -/
@[expose] def dlsBlendCost (a R : ℝ) (f g : S → Z) (b c : Fin m → S → ℝ) (T : Z)
    (θ : S) : ℝ :=
  a^(m-2) * (∑ j, b j θ ^ 2) + R^(m-2) *
    ((∑ j, c j θ ^ 2) + (R/(R-a))^2 * matchingDist (f θ) (g θ)^2 + matchingDist (g θ) T^2)

theorem dls_blend_cost_integral {f g : S → Z} {b c : Fin m → S → ℝ}
    (hf : MemSphereSobolev 2 f) (hg : MemSphereSobolev 2 g)
    (hb : IsSphereSobolevBound 2 f b) (hc : IsSphereSobolevBound 2 g c) (T : Z) (a R : ℝ) :
    Integrable (dlsBlendCost a R f g b c T) σ ∧
    (∫ θ : S, dlsBlendCost a R f g b c T θ ∂σ) =
      a^(m-2) * (∫ θ : S, ∑ j, b j θ ^ 2 ∂σ) + R^(m-2) *
      ((∫ θ : S, ∑ j, c j θ ^ 2 ∂σ) +
        (R/(R-a))^2 * (∫ θ : S, matchingDist (f θ) (g θ)^2 ∂σ) +
        ∫ θ : S, matchingDist (g θ) T^2 ∂σ) := by
  have hi := integrable_finsetSum Finset.univ fun j _ => (hb.1 j).1.integrable_sq
  have hj := integrable_finsetSum Finset.univ fun j _ => (hc.1 j).1.integrable_sq
  have hk := (hf.memLp_dist hg).integrable_sq.const_mul ((R/(R-a))^2)
  have hl := (hc.2 T).1.integrable_sq
  refine ⟨(hi.const_mul _).add (((hj.add hk).add hl).const_mul _),?_⟩
  unfold dlsBlendCost
  erw [integral_add (hi.const_mul (a^(m-2))) (((hj.add hk).add hl).const_mul (R^(m-2))),
    integral_const_mul,integral_const_mul,integral_add (hj.add hk) hl,integral_add hj hk,
    integral_const_mul]

end LeanGeometry.QValued
