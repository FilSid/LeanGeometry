module

public import LeanGeometry.GMT.QValued.DLSLineSphere
public import LeanGeometry.GMT.QValued.DLSCubeCone
import LeanGeometry.GMT.QValued.DLSBanachProbe
public import LeanGeometry.GMT.QValued.DLSTraceOperator
import LeanGeometry.GMT.QValued.LipschitzSobolev

/-! # Filling the two ends of a unit interval

The two radial segments meet at the multiple origin. Keeping the
Lipschitz estimates separate on the two rays gives constant one.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric TopologicalSpace Bornology Topology
open scoped ENNReal NNReal
attribute [local instance] matchingMetric

variable {n Q : ℕ} {a R ε F G : ℝ}
local notation "X" => Source 1
local notation "S" => (sphere (0:X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "Z" => Sym (Source n) Q
local notation "o" => Sym.replicate Q (0 : Source n)
variable {x y : X} {f g : S → Z} {Ω : Opens X}
local notation "𝒜" => dlsAnnulus x a R
local notation "𝔹" => ball (0:X) 1

private theorem ray_change (T : Z) (y z : X) :
    dist (radialSheets 0 ‖y‖ T) (radialSheets 0 ‖z‖ T) ≤ dist y z * dist T o := by
  have h := radialSheets_dist 0 ‖y‖ ‖z‖ T T
  rw [dist_self,mul_zero,zero_add] at h
  exact h.trans (mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) dist_nonneg)

private theorem ray_zero (T : Z) : radialSheets 0 0 T = o := by
  apply Subtype.ext
  simp only [radialSheets,zero_smul,zero_add,Sym.val_replicate]
  exact (Multiset.map_const T.val 0).trans (by rw [T.property])

private theorem ray_lip (g : S → Z) :
    ∃ K : ℝ≥0, LipschitzWith K (fun y : X => radialSheets 0 ‖y‖ (g (dlsDirection 0 y))) := by
  let : Finite S := dls_line_sphere_finite
  obtain ⟨C,hC⟩ := (Set.finite_range (fun θ => dist (g θ) o)).bddAbove
  have hc : ∀ θ, dist (g θ) o ≤ C := fun _ => hC (mem_range_self _)
  refine ⟨⟨C,dist_nonneg.trans (hc (dlsDirection 0 0))⟩,LipschitzWith.of_dist_le_mul ?_⟩
  intro y z
  rcases dls_line_direction 0 y z with h|h
  · rw [h,mul_comm]
    exact (ray_change _ y z).trans (mul_le_mul_of_nonneg_left (hc _) dist_nonneg)
  rw [← h,mul_comm,add_mul]
  apply le_trans (dist_triangle _ o _)
  rw [dist_comm o]
  have hi (u : X) : dist (radialSheets 0 ‖u‖ (g (dlsDirection 0 u))) o ≤ dist u 0 * C := by
    have hv := ray_change (g (dlsDirection 0 u)) u 0
    rw [norm_zero,ray_zero] at hv
    exact hv.trans (mul_le_mul_of_nonneg_left (hc _) dist_nonneg)
  exact add_le_add (hi y) (hi z)

/-- DLS Corollary 2.16 on the interval, with no angular energy term. -/
theorem dls_line_filling (g : S → Z) :
    ∃ (h : X → Z) (D : ℝ), HasDirichletEnergy 𝔹 h D ∧
      HasSobolevTrace ⟨𝔹,isOpen_ball⟩ h (g ∘ dlsDirection 0) ∧
      D ≤ ∫ θ : S, matchingDist (g θ) o ^ 2 ∂σ := by
  let h (y : X) := radialSheets 0 ‖y‖ (g (dlsDirection 0 y))
  obtain ⟨K,hK⟩ := ray_lip g
  have hu := (memMetricSobolev_of_lipschitz 𝔹 isOpen_ball isBounded_ball
    (u:=h) (K:=K) hK.dist_le_mul 2 one_le_two).1
  obtain ⟨D,hD,_⟩ := hu.existsUnique_dirichletEnergy isOpen_ball isBounded_ball
  refine ⟨h,D,hD,?_,?_⟩
  · apply ((IsDLSLipschitzDomain.ball (n:=0) 0 1).trace_iff_continuousOn
      isBounded_ball hK.continuous.continuousOn EventuallyEq.rfl).mpr
    filter_upwards [dls_ae_frontier ⟨𝔹,isOpen_ball⟩] with y hy
    change y ∈ frontier 𝔹 at hy
    rw [frontier_ball _ one_ne_zero,mem_sphere,dist_zero_right] at hy
    rw [hy,radialSheets_one]
    rfl
  obtain ⟨_,b,hb,rfl⟩ := hD
  have hs := IsDLSShell.ball (0:X) one_pos
  let w (θ : S) := dist (g θ) o
  have hw : MemLp (w ∘ dlsDirection 0) 2 (volume.restrict 𝔹) := by
    obtain ⟨_,_,_,hg⟩ := (dls_line_sphere_energy 1 g).1
    exact hs.memLp_lift (hg.2 o).1
  have he : ∀ᵐ y ∂volume.restrict 𝔹, b 0 y ≤ w (dlsDirection 0 y) := by
    apply hb.le_local_lipschitz isBounded_ball hK hw _ 0
    have hn : ∀ᵐ y : X ∂volume, y ≠ 0 := by simp [ae_iff]
    filter_upwards [ae_restrict_of_ae hn] with y hy
    refine ⟨⟨w (dlsDirection 0 y),dist_nonneg⟩,le_rfl,_,ball_mem_nhds y (dist_pos.mpr hy),?_⟩
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    unfold h
    rw [dls_line_direction_local hu,dls_line_direction_local hv,mul_comm]
    exact ray_change _ _ _
  have hl := dls_line_integral (w := fun θ => w θ^2) hs hw.integrable_sq
  rw [sub_zero,one_mul] at hl
  refine le_trans ?_ hl.le
  simp only [Fin.sum_univ_one]
  apply integral_mono_ae (hb.1.1 0).1.integrable_sq hw.integrable_sq
  filter_upwards [he,(hb.1.1 0).2] with y hy hy' using pow_le_pow_left₀ hy' hy 2

end LeanGeometry.QValued
