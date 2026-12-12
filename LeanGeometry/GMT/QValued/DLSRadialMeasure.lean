module

public import LeanGeometry.GMT.QValued.DLSSphereSobolev

/-!
# Lebesgue integrals of radial extensions on balls and annuli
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

local notation "I" => Ioi (0:ℝ)
local notation "ρ" => Measure.volumeIoiPow (m-1)
variable [NeZero m]

/-- Unit direction from x to y. The value at the center has no effect on any integral. -/
@[expose] def dlsDirection (x y : X) : S := by
  classical
  by_cases h : y = x
  · exact ⟨(EuclideanSpace.basisFun _ ℝ) 0, by simp⟩
  · exact ⟨‖y-x‖⁻¹ • (y-x), by
      have hn : 0 < ‖y-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
      rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ hn.ne']⟩

theorem dls_direction_polar (x : X) {t : ℝ} (ht : 0 < t) (θ : S) :
    dlsDirection x (x + t • θ.val) = θ := by
  have hne : x + t • θ.val ≠ x := dist_pos.mp ((dls_dist_polar x ht.le θ).symm ▸ ht)
  apply Subtype.ext
  simp only [dlsDirection, dite_eq_right hne, add_sub_cancel_left, norm_smul,
    norm_eq_of_mem_sphere θ, Real.norm_of_nonneg ht.le, mul_one, inv_smul_smul₀ ht.ne']

omit [NeZero m] in
theorem dls_polar_embedding (x : X) :
    MeasurableEmbedding (fun z : I × S => x + (z.1:ℝ) • z.2.val) :=
  (Homeomorph.addLeft x).measurableEmbedding.comp
    ((MeasurableEmbedding.subtype_coe (measurableSet_singleton (0:X)).compl).comp
      ((homeomorphUnitSphereProd X).symm.measurableEmbedding.comp
        (Homeomorph.prodComm (Ioi (0:ℝ)) S).measurableEmbedding))

theorem dls_ae_direction (x : X) {P : S → Prop} (hp : ∀ᵐ θ ∂σ, P θ) :
    ∀ᵐ y ∂volume, P (dlsDirection x y) := by
  rw [← (dls_polar_mp x).map_eq, (dls_polar_embedding x).ae_map_iff]
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hp] with z hz
  rwa [dls_direction_polar x z.1.2]

theorem dls_aemeasurable_direction (x : X) {Z : Type*} [MeasurableSpace Z]
    {g : S → Z} (hg : AEMeasurable g σ) : AEMeasurable (g ∘ dlsDirection x) volume := by
  rw [← (dls_polar_mp x).aemeasurable_comp_iff (dls_polar_embedding x)]
  refine (hg.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).congr ?_
  exact .of_forall fun z => congrArg g (dls_direction_polar x z.1.2 z.2).symm

variable {x : Source m} {a R : ℝ} {Ω : Set (Source m)}

/-- The same shell formulas cover a full ball (a = 0) and an annulus (a > 0). -/
structure IsDLSShell (x : X) (a R : ℝ) (Ω : Set X) : Prop where
  nonneg : 0 ≤ a
  lt : a < R
  isOpen : IsOpen Ω
  subset : Ω ⊆ ball x R
  polar : ∀ {t : ℝ}, 0 < t → ∀ θ : S, x + t • θ.val ∈ Ω ↔ t ∈ Ioo a R

omit [NeZero m] in
theorem IsDLSShell.ball (x : X) (hR : 0 < R) : IsDLSShell x 0 R (Metric.ball x R) :=
  ⟨le_rfl,hR,isOpen_ball,Subset.rfl,fun ht θ => by
    rw [mem_ball,dls_dist_polar x ht.le θ,mem_Ioo,and_iff_right ht]⟩

omit [NeZero m] in
theorem IsDLSShell.annulus (x : X) (ha : 0 ≤ a) (hR : a < R) :
    IsDLSShell x a R (Metric.ball x R \ closedBall x a) :=
  ⟨ha,hR,isOpen_ball.sdiff isClosed_closedBall,sdiff_subset,fun ht θ => by
    rw [Set.mem_sdiff,mem_ball,mem_closedBall,dls_dist_polar x ht.le θ,not_le,mem_Ioo,and_comm]⟩

/-- The product of a radial profile and a lifted integrable spherical function
is integrable for every radially integrable weight. -/
theorem IsDLSShell.integrable_product (h : IsDLSShell x a R Ω) {w : ℝ → ℝ}
    (hw : IntegrableOn (fun t => t^(m-1) * w t) (Ioo a R)) {g : S → ℝ} (hg : Integrable g σ) :
    IntegrableOn (fun y => w (dist y x) * g (dlsDirection x y)) Ω := by
  have hi : Integrable (fun t : I => (Ioo a R).indicator w t.val) ρ := by
    apply dls_volumeIoiPow_integrable.mp
    have hw' := (hw.integrable_indicator measurableSet_Ioo).integrableOn (s := I)
    exact hw'.congr_fun (fun t _ => indicator_mul_right _ (fun t : ℝ => t^(m-1)) w) measurableSet_Ioi
  rw [← integrable_indicator_iff h.isOpen.measurableSet,
    ← (dls_polar_mp x).integrable_comp_emb (dls_polar_embedding x)]
  apply (hi.mul_prod hg).congr
  refine .of_forall fun z => ?_
  simp only [Function.comp_apply,indicator,h.polar z.1.2,dls_direction_polar x z.1.2,
    dls_dist_polar x (show 0 < z.1.val from z.1.2).le]
  split <;> simp



/-- Polar disintegration on the shell, over its actual interval of radii. -/
theorem IsDLSShell.integral_spheres (h : IsDLSShell x a R Ω) {f : X → ℝ}
    (hf : IntegrableOn f Ω) :
    (∫ y in Ω, f y) = ∫ t in Ioo a R, t^(m-1) * ∫ θ : S, f (x + t • θ.val) ∂σ := by
  have hi := (hf.integrable_indicator h.isOpen.measurableSet).integrableOn
    (s := Metric.ball x R)
  have he := dls_integral_ball_spheres hi
  rw [setIntegral_indicator h.isOpen.measurableSet, inter_eq_self_of_subset_right h.subset] at he
  rw [he,← inter_eq_self_of_subset_right
    (show Ioo a R ⊆ Ioo (0:ℝ) R from Ioo_subset_Ioo h.nonneg le_rfl),
    ← setIntegral_indicator measurableSet_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  by_cases ht' : t ∈ Ioo a R
  · rw [indicator_of_mem ht']
    simp only [dlsSurfaceIntegral, indicator_of_mem ((h.polar ht.1 _).mpr ht')]
  · rw [indicator_of_notMem ht']
    simp only [dlsSurfaceIntegral, indicator_of_notMem (mt (h.polar ht.1 _).mp ht'),
      integral_zero,mul_zero]

theorem IsDLSShell.memLp_product (h : IsDLSShell x a R Ω) {w : ℝ → ℝ}
    (hm : Measurable w) (hw : IntegrableOn (fun t => t^(m-1) * w t ^ 2) (Ioo a R))
    {g : S → ℝ} (hg : MemLp g 2 σ) :
    MemLp (fun y => w (dist y x) * g (dlsDirection x y)) 2 (volume.restrict Ω) := by
  have him := dls_aemeasurable_direction x hg.aestronglyMeasurable.aemeasurable
  refine (memLp_two_iff_integrable_sq ?_).mpr ?_
  · exact ((hm.comp (measurable_id.dist measurable_const)).aestronglyMeasurable).mul
      him.restrict.aestronglyMeasurable
  simp only [mul_pow]
  exact h.integrable_product (w := fun t => w t ^ 2) hw hg.integrable_sq

theorem IsDLSShell.memLp_lift (h : IsDLSShell x a R Ω) {g : S → ℝ}
    (hg : MemLp g 2 σ) :
    MemLp (fun y => g (dlsDirection x y)) 2 (volume.restrict Ω) := by
  simpa only [one_mul] using h.memLp_product (w := fun _ => 1) measurable_const
    ((show Continuous fun t : ℝ => t^(m-1) * (1:ℝ)^2 by fun_prop).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self) hg

end LeanGeometry.QValued
