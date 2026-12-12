module

public import LeanGeometry.GMT.QValued.DLSCubeBoundaryEnergy
import LeanGeometry.GMT.QValued.DLSLineSphere
import LeanGeometry.GMT.QValued.DLSTheorem08
import LeanGeometry.GMT.QValued.DLSPoincareScalar
import LeanGeometry.GMT.QValued.DLSProbeSobolev
import LeanGeometry.GMT.QValued.DLSEmbeddedTrace
import LeanGeometry.GMT.QValued.DLSRellich
import LeanGeometry.GMT.QValued.LipschitzSobolev
import LeanGeometry.GMT.QValued.HirschRetraction

/-! # The dimension restriction in erratum Lemma E.2

The unit interval has zero tangential energy on its two endpoints.
A nonconstant pair of boundary data cannot have zero extension energy.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TauCeti MeasureTheory Set Filter Metric TopologicalSpace Bornology Topology
open scoped ENNReal NNReal
attribute [local instance] matchingMetric

local notation "X" => Source 1
local notation "Z" => Sym (Source 1) 1
local notation "S" => (sphere (0:X) 1 : Type)
local notation "B" => (ball (0:X) (1/2))
local notation "𝒞" => dlsOpenCube (0:X) (1/2)
local notation "ν" => dlsBoundaryMeasure 𝒞

private theorem line_cube_ball : (𝒞 : Set X) = B := by
  ext y
  change dist y.ofLp (0:X).ofLp < (1/2:ℝ) ↔ dist y 0 < (1/2:ℝ)
  rw [dist_pi_lt_iff (by norm_num),dist_zero_right,EuclideanSpace.norm_eq,Fin.sum_univ_one,
    Real.sqrt_sq (norm_nonneg _)]
  change (∀ i, dist (y i) (0:ℝ) < _) ↔ _
  simp only [dist_zero_right]
  exact ⟨fun h => h 0,fun h i => (Subsingleton.elim (0:Fin 1) i) ▸ h⟩

private theorem line_data :
    let φ (y : X) := Sym.replicate 1 y
    MemMetricSobolev 𝒞 2 φ ∧ HasSobolevTrace 𝒞 φ φ := by
  intro φ
  have hl : LipschitzWith 1 φ := Isometry.lipschitzWith
    (Isometry.of_dist_eq (fun x y => matchingDist_one_replicate x y))
  have hb := dlsOpenCube_bounded (0:X) (1/2)
  have hd : IsDLSLipschitzDomain 𝒞 := by
    have h : 𝒞 = (⟨B,isOpen_ball⟩ : Opens X) := SetLike.coe_injective line_cube_ball
    rw [h]
    exact IsDLSLipschitzDomain.ball _ _
  have hf := (memMetricSobolev_of_lipschitz 𝒞 (𝒞).isOpen hb
    (K:=1) (u:=φ) hl.dist_le_mul 2 one_le_two).1
  obtain ⟨a,ha,_⟩ := hd.trace_exists hb hf
  have hv : HasSobolevTrace 𝒞 φ φ := by
    refine ha.congr_boundary (boundary_ae_eq_iff_probes.mpr (fun T => ?_))
    exact (ha.2.2 T).unique (hasBallAverageTrace_of_continuousOn (dls_ae_frontier 𝒞)
      (hl.continuous.dist continuous_const).continuousOn)
  exact ⟨hf,hv⟩

private theorem line_sobolev_boundary : HasCubeBoundaryEnergy (0:X) (1/2)
    (fun y => Sym.replicate 1 y) 0 := by
  let φ (y : X) := Sym.replicate 1 y
  have hv := line_data.2
  obtain ⟨hs,b,hb',_⟩ := dls_line_sphere_energy 1 (φ ∘ dlsCubePolar (0:X) (1/2))
  refine ⟨⟨hv.1,hv.2.1,hs⟩,b,hb',?_⟩
  simp [dlsCubeAngularDensity]

private theorem line_zero_trace {f : X → Z} {D : ℝ}
    (hf : HasDirichletEnergy 𝒞 f D) (hD : D ≤ 0) (T : Z)
    (ht : HasSobolevTrace 𝒞 f (fun y => Sym.replicate 1 y)) :
    ∃ c : ℝ, ∀ᵐ y ∂ν, matchingDist (Sym.replicate 1 y) T = c := by
  obtain ⟨b,hb,rfl⟩ := hf.lp_bounds
  obtain ⟨hval,hder⟩ := hb.2 T
  choose g hg hd hg' using hder
  obtain ⟨w,hw,hw'⟩ := dls_w1p_of_weak_partials (Ω:=𝒞) hval hg hd
  have hzero : W1p.gradient w = 0 := by
    apply norm_eq_zero.mp
    suffices ‖W1p.gradient w‖ ^ 2 ≤ 0 by nlinarith [norm_nonneg (W1p.gradient w)]
    refine le_trans ?_ hD
    rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,← dls_integral_sum_sq b]
    apply integral_mono_ae ((Lp.memLp (W1p.gradient w)).norm.integrable_sq)
      (integrable_finsetSum Finset.univ (fun j _ => (Lp.memLp (b j)).integrable_sq))
    filter_upwards [ae_all_iff.mpr hw',ae_all_iff.mpr hg'] with x hx hx'
    simp only [PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs]
    apply Finset.sum_le_sum
    intro j _
    rw [show W1p.gradient w x j = g j x from hx j]
    exact sq_le_sq.mpr ((hx' j).trans (le_abs_self _))
  have hc : IsConnected (𝒞 : Set X) := by
    rw [line_cube_ball]
    exact (convex_ball _ _).isConnected (nonempty_ball.mpr (by norm_num))
  obtain ⟨c,hc'⟩ := dls_constant_of_gradient_eq_zero hc w hzero
  refine ⟨c,?_⟩
  rw [W1p.valueL_apply] at hw
  have hh : HasBallAverageTrace 𝒞 ν (fun _ => c)
      (fun y => matchingDist (Sym.replicate 1 y) T) :=
    (ht.2.2 T).congr (hw.symm.trans hc') EventuallyEq.rfl
  exact hh.unique (hasBallAverageTrace_of_continuousOn (dls_ae_frontier 𝒞) continuousOn_const)

private theorem line_point {u : X → Prop} (h : ∀ᵐ y ∂ν, u y) (z : X) (hz : ‖z‖ = 1/2) : u z := by
  have h0 : z ∈ frontier (𝒞 : Set X) := by
    rw [line_cube_ball,frontier_ball _ (by norm_num),mem_sphere_zero_iff_norm,hz]
  have hν : ν {z} = 1 := by
    rw [dlsBoundaryMeasure,Measure.restrict_apply (measurableSet_singleton _),
      inter_eq_left.mpr (singleton_subset_iff.mpr h0)]
    norm_num [Measure.hausdorffMeasure_zero_singleton]
  by_contra hn
  have hsub : {z} ⊆ {y | ¬ u y} := singleton_subset_iff.mpr hn
  have hm := measure_mono (μ:=ν) hsub
  rw [hν,ae_iff.mp h] at hm
  exact one_ne_zero (le_antisymm hm bot_le)

private theorem line_positive (f : X → Z) (D : ℝ) (hf : HasDirichletEnergy 𝒞 f D)
    (ht : HasSobolevTrace 𝒞 f (fun y => Sym.replicate 1 y)) : 0 < D := by
  by_contra! hD
  let p : X := EuclideanSpace.single 0 (1/2:ℝ)
  have hp : ‖p‖ = 1/2 := by norm_num [p]
  obtain ⟨c,hc⟩ := line_zero_trace hf hD (Sym.replicate 1 p) ht
  have h := (line_point hc (-p) (by rw [norm_neg,hp])).trans (line_point hc p hp).symm
  rw [matchingDist_self,matchingDist_one_replicate,dist_eq_zero] at h
  have h' := congrArg (fun z : X => z 0) h
  norm_num [p] at h'

/-- Erratum Lemma E.2 fails in dimension one even for one real-valued sheet.
The cube is the translate [−1/2, 1/2] of the unit interval. -/
theorem dls_lemma_E_2_counterexample :
    ∃ (x : X) (R : ℝ) (φ : X → Z), 0 < R ∧ 2 * R = 1 ∧
      HasCubeBoundaryEnergy x R φ 0 ∧
      ∀ (f : X → Z) (D : ℝ), HasDirichletEnergy (dlsOpenCube x R) f D →
        HasSobolevTrace (dlsOpenCube x R) f φ → 0 < D := by
  exact ⟨0,1/2,fun y => Sym.replicate 1 y,by norm_num,by norm_num,line_sobolev_boundary,line_positive⟩

/-- The dimension restriction in DLS (3.19) is essential. On an interval
a single-valued minimizer with unequal traces has positive energy, but
the zero-dimensional sphere has zero tangential energy. -/
theorem dls_proposition_3_10_line_counterexample :
    ∃ (f a : X → Z) (D : ℝ), IsDirMinimizing ⟨B,isOpen_ball⟩ f ∧
      HasDirichletEnergy B f D ∧ HasSobolevTrace ⟨B,isOpen_ball⟩ f a ∧
      HasSphereDirichletEnergy (1/2) (dlsSphereSlice 0 (1/2) a) 0 ∧
      ∀ C : ℝ, C * (1/2) * 0 < D := by
  let φ (y : X) := Sym.replicate 1 y
  let V : Opens X := ⟨B,isOpen_ball⟩
  have hV : 𝒞 = V := SetLike.coe_injective line_cube_ball
  have data : MemMetricSobolev V 2 φ ∧ HasSobolevTrace V φ φ := by
    rw [← hV]
    exact line_data
  obtain ⟨f,D,ha,hm,he,_⟩ :=
    dls_dirichlet_of_trace (IsDLSLipschitzDomain.ball _ _) isBounded_ball data.1 data.2
  refine ⟨f,φ,D,hm,he,ha,dls_line_sphere_energy _ _,fun C => ?_⟩
  rw [mul_zero]
  exact line_positive f D (by rw [hV]; exact he) (by rw [hV]; exact ha)

end LeanGeometry.QValued
