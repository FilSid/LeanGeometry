module

public import LeanGeometry.GMT.QValued.DLSRadialEnergy
public import LeanGeometry.GMT.QValued.DLSSphereBoundary
public import LeanGeometry.GMT.QValued.DLSRadialDensity
public import LeanGeometry.GMT.QValued.DLSTheorem08
import LeanGeometry.GMT.QValued.DLSApproxDiffLocal
import LeanGeometry.GMT.QValued.DLSMetricTraceAll
import Mathlib.MeasureTheory.Covering.DensityTheorem

/-!
# The radial comparison preceding DLS Proposition 3.10

The radial extension is an actual competitor for the variational trace.
The non-strict coefficient 1/(m−2) here precedes the induction on multiplicity.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric TopologicalSpace
open scoped ENNReal Topology
attribute [local instance] matchingMetric

variable {n Q : ℕ} {R : ℝ}
local notation "X" => Source (n+1)
local notation "S" => (sphere (0:X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)

private theorem scalar_trace_ae {c : Source (n+1)} {u : X → ℝ}
    (hu : IntegrableOn u (ball c R)) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 R), ∀ᵐ x ∂dlsBoundaryMeasure ⟨ball c r,isOpen_ball⟩,
      Tendsto u (dlsInteriorDensity ⟨ball c r,isOpen_ball⟩ x) (𝓝 (u x)) := by
  let v := (ball c R).indicator u
  have hv : Integrable v volume := hu.integrable_indicator measurableSet_ball
  have he : ∀ᵐ x ∂volume.restrict (ball c R), Tendsto
      (fun s => ⨍ y in closedBall x s, ‖v y - v x‖) (𝓝[>] 0) (𝓝 0) := by
    filter_upwards [ae_restrict_of_ae
      (IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume hv.locallyIntegrable 1)] with x hx
    refine hx (fun _ => x) id tendsto_id ?_
    filter_upwards [self_mem_nhdsWithin] with s hs using
      mem_closedBall_self (mul_nonneg zero_le_one (show 0 < s from hs).le)
  filter_upwards [ae_restrict_mem measurableSet_Ioo,dls_ae_spheres he] with r hr ht
  apply dls_ae_boundary_of_spheres c hr.1
  filter_upwards [ht] with θ h
  let x := c + r • θ.val
  have hx : dist x c = r := dls_dist_polar c hr.1.le θ
  have hc := (IsDLSShell.ball c hr.1).density_of_lebesgue hr.1 (Or.inr rfl) θ hv.locallyIntegrable h
  have hu' : v x = u x := indicator_of_mem (mem_ball.mpr (hx.trans_lt hr.2)) _
  rw [hu'] at hc
  apply hc.congr'
  have hb : ball c r ∈ dlsInteriorDensity ⟨ball c r,isOpen_ball⟩ x :=
    ⟨fun _ => 0,fun _ _ => le_rfl,fun _ _ => integrableOn_zero,by
      simp only [average_zero]; exact tendsto_const_nhds,fun _ h _ => h⟩
  filter_upwards [hb] with y hy using indicator_of_mem (ball_subset_ball hr.2.le hy) _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {c : Source (n+1)} {f a : Source (n+1) → Sym E Q}

/-- In every positive dimension, almost every restriction is the Sobolev trace
on the corresponding concentric subball. -/
theorem dls_ae_ball_trace (hf : MemMetricSobolev (ball c R) 2 f) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 R), HasSobolevTrace ⟨ball c r,isOpen_ball⟩ f f := by
  let : IsFiniteMeasure (volume.restrict (ball c R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let : ProperSpace (Sym E Q) := matching_properSpace
  let : Nonempty (Sym E Q) := ⟨Sym.replicate Q 0⟩
  let T := TopologicalSpace.denseSeq (Sym E Q)
  have hT : DenseRange T := TopologicalSpace.denseRange_denseSeq _
  have h (i : ℕ) := scalar_trace_ae ((hf.probe_memLp (T i)).integrable hf.1)
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_all_iff.mpr h] with r hr ht
  rw [← hasSobolevTraceAt_two]
  apply (hasSobolevTraceAt_iff_density (IsDLSLipschitzDomain.ball (n:=n) c r) isBounded_ball
    (hf.mono (ball_subset_ball hr.2.le))).mpr
  filter_upwards [ae_all_iff.mpr ht] with x hx
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨i,hi⟩ := hT.exists_dist_lt (f x) (half_pos hε)
  filter_upwards [(hx i).eventually (gt_mem_nhds hi)] with y hy
  change dist (f y) (T i) < ε/2 at hy
  exact (dist_triangle_right (f y) (f x) (T i)).trans_lt (by simpa using add_lt_add hy hi)

/-- The trace of the radial competitor agrees with the prescribed sphere data. -/
theorem MemSphereSobolev.radial_trace (hm : 3 ≤ n+1) (hR : 0 < R)
    (hu : MemSphereSobolev 2 (dlsSphereSlice c R a)) :
    HasSobolevTrace ⟨ball c R,isOpen_ball⟩ (dlsSphereSlice c R a ∘ dlsDirection c) a := by
  let h := IsDLSShell.ball c hR
  rw [← hasSobolevTraceAt_two]
  apply (hasSobolevTraceAt_iff_density (IsDLSLipschitzDomain.ball (n := n) c R)
    isBounded_ball (hu.radial (by omega) h (Or.inl hm))).mpr
  exact dls_ae_boundary_of_spheres c hR (h.radial_density hR (Or.inr rfl) hu)

/-- The radial comparison for minimizers, with no restriction on the
multiplicity or on the diameter of the boundary data. -/
theorem IsDirMinimizing.radial_comparison (hm : 3 ≤ n+1) (hR : 0 < R)
    (hmin : IsDirMinimizing ⟨ball c R,isOpen_ball⟩ f)
    {D B : ℝ} (hD : HasDirichletEnergy (ball c R) f D)
    (ht : HasSobolevTrace ⟨ball c R,isOpen_ball⟩ f a)
    (hB : HasSphereDirichletEnergy R (dlsSphereSlice c R a) B) :
    D ≤ R / (((n+1:ℕ):ℝ) - 2) * B := by
  obtain ⟨_,he,hmin⟩ := hmin
  obtain ⟨e,hv,hle⟩ := hB.radial hm c hR
  have htr := hB.1.radial_trace hm hR
  have hs := ((IsDLSLipschitzDomain.ball (n := n) c R).sameTrace_iff isBounded_ball
    hv.1 hD.1 htr ht).mpr EventuallyEq.rfl
  exact (hD.unique he).trans_le ((hmin _ e hv hs).trans hle)

end LeanGeometry.QValued
