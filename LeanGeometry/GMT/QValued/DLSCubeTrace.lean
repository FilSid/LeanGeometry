module

public import LeanGeometry.GMT.QValued.DLSCubeBoundaryEnergy
import LeanGeometry.GMT.QValued.DLSComplexPlanarBall
import TauCeti.MeasureTheory.Integral.Average

/-!
# Sobolev trace of a radial extension on a cube

Almost every direction gives a Lebesgue point at *every* positive
radius, by dilation. The cube has a uniform interior density bound,
so full-ball differentiation determines interior averages as well.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric TopologicalSpace Bornology
open scoped ENNReal NNReal Topology

variable {d : ℕ} {R : ℝ}
local notation "X" => Source (d+1)
local notation "S" => (sphere (0:X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "M" => ((d+1:ℕ):ℝ)
local notation "H" => dlsCubeGauge
variable {x y : Source (d+1)}
attribute [local instance] matchingMetric

variable {n Q : ℕ} {F D : ℝ} {φ : Source (d+1) → Sym (Source n) Q}
local notation "I" => Fin (d+1)
local notation "Z" => Sym (Source n) Q
local notation "𝒞" => dlsOpenCube x R
local notation "ν" => dlsBoundaryMeasure 𝒞

private theorem ray_lebesgue (x : X) {u : S → ℝ} (hu : Integrable u σ) :
    ∀ᵐ θ : S ∂σ, ∀ r > (0:ℝ), Tendsto
      (fun s => ⨍ y in closedBall (x + r • θ.val) s, ‖u (dlsDirection x y) - u θ‖)
        (𝓝[>] 0) (𝓝 0) := by
  have h := dls_ae_lebesgue_polar (0:X) one_pos hu
  simp only [one_smul,zero_add] at h
  filter_upwards [h] with θ hθ
  intro r hr
  have hal : Tendsto (fun s : ℝ => s/r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0)).div_const r
    · filter_upwards [self_mem_nhdsWithin] with s hs using div_pos hs hr
  have Hdir (y : X) : dlsDirection 0 (dlsZoom x hr y) = dlsDirection x y := by
    by_cases hxy : y = x
    · simp [hxy,dlsDirection,dlsZoom_apply]
    have he : dlsZoom x hr y = 0 + (r⁻¹ * dist y x) • (dlsDirection x y).val := by
      rw [dlsZoom_apply,zero_add,mul_smul,← eq_sub_iff_add_eq'.mpr (dls_center_add_direction x y)]
    rw [he,dls_direction_polar _ (mul_pos (inv_pos.mpr hr) (dist_pos.mpr hxy))]
  refine (hθ.comp hal).congr' (.of_forall fun s => ?_)
  have he : dlsZoom x hr (x + r • θ.val) = θ.val := by
    rw [dlsZoom_apply,add_sub_cancel_left,inv_smul_smul₀ hr.ne']
  have hp : dlsZoom x hr ⁻¹' closedBall θ.val (s/r) = closedBall (x + r • θ.val) s := by
    ext y
    rw [mem_preimage,mem_closedBall,mem_closedBall,← div_le_div_iff_of_pos_right hr
      (a := dist y (x + r • θ.val)) (b := s), ← dlsZoom_dist x hr,he]
  simp only [Function.comp_apply,← dlsZoom_average x hr _ (fun z => ‖u (dlsDirection 0 z) - u θ‖),
    hp,Hdir]

private theorem cube_ratio (x : X) (hR : 0 < R) (θ : S) {s : ℝ} (hs : s ∈ Ioo 0 R) :
    0 < volume.real (ball (dlsCubePolar x R θ) s ∩ (dlsOpenCube x R : Set X)) ∧
    volume.real (closedBall (dlsCubePolar x R θ) s) ≤
      (2*M)^(d+1) * volume.real (ball (dlsCubePolar x R θ) s ∩ (dlsOpenCube x R : Set X)) := by
  let t := R/H θ
  let z := x + (t-s/2) • θ.val
  have hM : 1 ≤ M := by simp
  have hM' : 0 < M := by positivity
  have hh := dlsCubeGauge_pos θ
  have ht : R ≤ t := (dlsCubeGauge_radius hR θ).1
  have hs0 := hs.1
  have hst : 0 ≤ t-s/2 := by linarith [hs.2]
  have hr : 0 < s/(2*M) := by positivity
  have hz : dist z (dlsCubePolar x R θ) = s/2 := by
    change dist (x+(t-s/2) • θ.val) (x+t • θ.val) = _
    rw [dist_add_left,dist_eq_norm,← sub_smul,norm_smul,norm_eq_of_mem_sphere,
      Real.norm_eq_abs,mul_one,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos (by positivity)]
  have hzx : dist z.ofLp x.ofLp = R-s/2*H θ := by
    dsimp [z]
    rw [dist_eq_norm,add_sub_cancel_left,
      norm_smul,Real.norm_of_nonneg hst,sub_mul]
    exact congrArg (fun a => a - s/2*H θ) (div_mul_cancel₀ R hh.ne')
  have hsub : ball z (s/(2*M)) ⊆ ball (dlsCubePolar x R θ) s ∩ (dlsOpenCube x R : Set X) := by
    intro y hy
    rw [mem_ball] at hy
    constructor
    · have h : s/(2*M) ≤ s/2 := by gcongr; linarith
      exact mem_ball.mpr (by linarith [dist_triangle y z (dlsCubePolar x R θ)])
    · have h : s/(2*M) ≤ s/2*H θ := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left (dlsCubeGauge_bound θ) hs0.le]
      change dist y.ofLp x.ofLp < R
      linarith [dist_triangle y.ofLp z.ofLp x.ofLp,dls_cube_ofLp_le y z]
  have hm := measureReal_mono (μ:=volume) hsub
    ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
  have hpos : 0 < volume.real (ball z (s/(2*M))) :=
    ENNReal.toReal_pos (measure_ball_pos volume z hr).ne' measure_ball_lt_top.ne
  refine ⟨hpos.trans_le hm,le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity))⟩
  rw [← Measure.addHaar_real_closedBall_eq_addHaar_real_ball,
    Measure.addHaar_real_closedBall volume _ hs0.le,
    Measure.addHaar_real_closedBall volume z hr.le]
  simp only [Source,finrank_euclideanSpace_fin,div_pow]
  exact le_of_eq (by field_simp)

/-- An extension agreeing with the radial pullback in the outer collar
has the prescribed Sobolev trace on the actual topological boundary. -/
theorem MemCubeBoundarySobolev.radial_trace (hR : 0 < R)
    (hf : MemCubeBoundarySobolev x R φ) {g : X → Z} (hg : MemMetricSobolev 𝒞 2 g)
    (he : ∀ y ∈ (dlsOpenCube x R : Set X), 3*R/4 < dist y x →
      g y = φ (dlsCubePolar x R (dlsDirection x y))) :
    HasSobolevTrace 𝒞 g φ := by
  refine ⟨hf.1,hf.2.1,fun T => ⟨?_,?_⟩⟩
  · intro z s _
    let : IsFiniteMeasure (volume.restrict (dlsOpenCube x R : Set X)) :=
      isFiniteMeasure_restrict.mpr (dlsOpenCube_bounded x R).measure_lt_top.ne
    exact IntegrableOn.mono_set ((hg.probe_memLp T).integrable one_le_two) inter_subset_right
  apply dls_ae_cube_boundary x hR
  let u (θ : S) := matchingDist (φ (dlsCubePolar x R θ)) T
  obtain ⟨b,hb⟩ := hf.2.2.2.2
  have hi : Integrable u σ := (hb.2 T).1.integrable one_le_two
  filter_upwards [ray_lebesgue x hi] with θ hθ
  let z := dlsCubePolar x R θ
  have ht := dlsCubeGauge_radius hR θ
  have hl := (hθ _ (hR.trans_le ht.1)).const_mul ((2*M)^(d+1))
  rw [mul_zero] at hl
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < R/4)] with s hs
  have hsz : dist z x = R/H θ := dls_dist_polar x (hR.trans_le ht.1).le θ
  have hsub : ball z s ∩ (dlsOpenCube x R : Set X) ⊆ closedBall z s :=
    inter_subset_left.trans ball_subset_closedBall
  have ha : (fun y => matchingDist (g y) T) =ᵐ[volume.restrict (ball z s ∩ (dlsOpenCube x R : Set X))]
      u ∘ dlsDirection x := by
    filter_upwards [ae_restrict_mem (measurableSet_ball.inter (dlsOpenCube x R).isOpen.measurableSet)] with y hy
    have h : 3*R/4 < dist y x := by
      linarith [mem_ball.mp hy.1,hs.2,dist_triangle z y x,dist_comm y z,ht.1]
    rw [he y hy.2 h]
    rfl
  obtain ⟨hp,hv⟩ := cube_ratio x hR θ (s:=s) ⟨hs.1,by linarith [hs.2]⟩
  have hp' : volume (ball z s ∩ (dlsOpenCube x R : Set X)) ≠ 0 := (ENNReal.toReal_pos_iff.mp hp).1.ne'
  rw [average_congr ha]
  refine (TauCeti.norm_setAverage_sub_le_of_subset hsub hp' measure_closedBall_lt_top.ne
    ((dls_radial_locallyIntegrable x hi).integrableOn_isCompact (isCompact_closedBall z s))
    (u θ)).trans ?_
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mpr hv)
    (average_nonneg fun _ => norm_nonneg _)

end LeanGeometry.QValued
