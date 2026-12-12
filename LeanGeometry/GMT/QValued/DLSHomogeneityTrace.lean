module

public import LeanGeometry.GMT.QValued.DLSHomogeneity
public import LeanGeometry.GMT.QValued.DLSSphereBoundary
public import LeanGeometry.GMT.QValued.DLSTraceOperator
import LeanGeometry.GMT.QValued.DLSTraceBall

/-!
# Homogeneity and boundary values in DLS (3.41)

Homogeneity in the open ball gives an explicit continuous extension across
the sphere by scaling down by half. Its boundary values agree with the
trace. Conversely, knowledge of the trace formula on a full-measure set of
directions implies the pointwise scaling law, including at the center.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology TauCeti
open scoped ENNReal NNReal RealInnerProductSpace ContDiff Distributions Gradient
attribute [local instance] matchingMetric

variable {d : ℕ} {x : Source (d+1)} {r R : ℝ}
local notation "X" => Source (d+1)
local notation "S" => (sphere (0:X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "V" => (Opens.mk (ball x R) isOpen_ball)
local notation "μB" => volume.restrict (ball x R)
variable {n Q : ℕ} {f a : Source (d+1) → Sym (Source n) Q} {α : ℝ}

/-- A continuous homogeneous map on the open ball extends continuously
to the closed ball, with the prescribed trace almost everywhere. -/
theorem IsDLSHomogeneous.continuous_extension (h : IsDLSHomogeneous f x R α)
    (hR : 0 < R) (hc : ContinuousOn f (ball x R)) (ht : HasSobolevTrace V f a) :
    ∃ g : X → Sym (Source n) Q, EqOn g f (ball x R) ∧ ContinuousOn g (closedBall x R) ∧
      a =ᵐ[dlsBoundaryMeasure V] g ∧ IsDLSHomogeneous g x R α := by
  let b : ℝ := 1/2
  have hb : 0 < b := by norm_num [b]
  let c (y : X) := x + b • (y-x)
  let g (y : X) := dilate (b^α)⁻¹ (f (c y))
  have hmap : MapsTo c (closedBall x R) (ball x R) := by
    intro y hy
    rw [mem_closedBall] at hy
    unfold c
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hb.le,
      ← dist_eq_norm]
    exact (mul_le_mul_of_nonneg_left hy hb.le).trans_lt (by unfold b; linarith)
  have hcg : ContinuousOn g (closedBall x R) :=
    (dls_dilate_lipschitz _).continuous.comp_continuousOn (hc.comp (by unfold c; fun_prop) hmap)
  have he : EqOn g f (ball x R) := by
    intro y hy
    unfold g c
    rw [h _ hy _ hb (hmap (ball_subset_closedBall hy)),dilate_mul,
      inv_mul_cancel₀ (Real.rpow_pos_of_pos hb _).ne',dilate_one]
  refine ⟨g,he,hcg,?_,?_⟩
  · have hcg' : ContinuousOn g (closure (ball x R)) := by rwa [closure_ball x hR.ne']
    have he' : f =ᵐ[μB] g := (ae_restrict_mem measurableSet_ball).mono fun _ hy => (he hy).symm
    exact ((IsDLSLipschitzDomain.ball x R).trace_iff_continuousOn isBounded_ball hcg' he').mp ht
  · intro y hy t ht' hz
    rw [he hz,he hy,h _ hy _ ht' hz]

/-- Almost every radial slice agrees at *all* interior radii with the
homogeneous profile of the Sobolev boundary data. -/
theorem IsDLSHomogeneous.ray_trace (h : IsDLSHomogeneous f x R α)
    (hR : 0 < R) (hc : ContinuousOn f (ball x R)) (ht : HasSobolevTrace V f a) :
    ∀ᵐ θ : S ∂σ, ∀ r ∈ Ioo 0 R,
      f (x + r • θ.val) = dilate ((r/R)^α) (a (x + R • θ.val)) := by
  obtain ⟨g,he,hcg,ha,hg⟩ := h.continuous_extension hR hc ht
  filter_upwards [dls_ae_spheres_of_boundary x hR (P := fun y => a y = g y) ha] with θ hθ
  intro r hr
  have hx := mem_ball.mpr ((dls_dist_polar x hr.1.le θ).trans_lt hr.2)
  have hRθ := mem_closedBall.mpr (dls_dist_polar x hR.le θ).le
  have hh : x + (r/R) • (x + R • θ.val - x) = x + r • θ.val := by
    rw [add_sub_cancel_left,smul_smul,div_mul_cancel₀ _ hR.ne']
  rw [← he hx,hθ,← hg.closed hR hcg hRθ (div_pos hr.1 hR) (hh.symm ▸ ball_subset_closedBall hx),hh]


/-- A full-measure set of homogeneous profiles determines the map in
the entire ball by continuity. -/
theorem dls_homogeneous_of_ray_trace (hc : ContinuousOn f (ball x R))
    (hray : ∀ᵐ θ : S ∂σ, ∀ r ∈ Ioo 0 R,
      f (x + r • θ.val) = dilate ((r/R)^α) (a (x + R • θ.val))) :
    IsDLSHomogeneous f x R α := by
  have hsmall (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
      EqOn (fun z => f (x + t • (z-x))) (fun z => dilate (t^α) (f z)) (ball x R) := by
    let u (z : X) := f (x + t • (z-x))
    let v (z : X) := dilate (t^α) (f z)
    have hu : ContinuousOn u (ball x R) := by
      refine hc.comp (f:=fun z => x + t • (z-x)) (by fun_prop) ?_
      intro z hz
      rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.le,
        ← dist_eq_norm]
      exact (mul_le_of_le_one_left dist_nonneg ht').trans_lt hz
    have hv : ContinuousOn v (ball x R) :=
      (dls_dilate_lipschitz _).continuous.comp_continuousOn hc
    have hdist : AEStronglyMeasurable (fun z => dist (u z) (v z)) μB :=
      (continuous_dist.comp_continuousOn (hu.prodMk hv)).aestronglyMeasurable
      measurableSet_ball
    have he : u =ᵐ[μB] v := by
      apply Eventually.mono (dls_zero_of_ae_spheres hdist ?_) (fun z hz => dist_eq_zero.mp hz)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      filter_upwards [hray] with θ hθ
      have htr : t*r ∈ Ioo 0 R :=
        ⟨mul_pos ht hr.1,(mul_le_of_le_one_left hr.1.le ht').trans_lt hr.2⟩
      change dist (u (x+r•θ.val)) (v (x+r•θ.val)) = 0
      unfold u v
      rw [add_sub_cancel_left,smul_smul,hθ _ htr,hθ _ hr,dilate_mul,mul_div_assoc,
        Real.mul_rpow ht.le (div_nonneg hr.1.le (hr.1.trans hr.2).le),dist_self]
    exact Measure.eqOn_of_ae_eq he hu hv (by rw [isOpen_ball.interior_eq]; exact subset_closure)
  intro y hy t ht hz
  rcases le_total t 1 with ht' | ht'
  · exact hsmall t ht ht' hy
  have hh := congrArg (dilate (t ^ α)) (hsmall t⁻¹ (inv_pos.mpr ht) (inv_le_one_of_one_le₀ ht') hz)
  simpa only [add_sub_cancel_left,inv_smul_smul₀ ht.ne',add_sub_cancel,Real.inv_rpow ht.le,
    dilate_mul,mul_inv_cancel₀ (Real.rpow_pos_of_pos ht α).ne',dilate_one] using hh.symm

/-- DLS (3.41), with an arbitrary trace representative and the scale
factor (r/R)^α. No continuity up to the boundary is assumed. -/
theorem dls_formula_3_41_trace (hmin : IsDirMinimizing V f) (hc : ContinuousOn f (ball x R))
    (hR : 0 < R) (hp : ∀ s ∈ Ioo 0 R, 0 < dlsHeight f x s)
    (ht : HasSobolevTrace V f a) :
    (∀ s ∈ Ioo 0 R, dlsFrequency f x s = α) ↔ ∀ᵐ θ : S ∂σ, ∀ r ∈ Ioo 0 R,
      f (x + r • θ.val) = dilate ((r/R)^α) (a (x + R • θ.val)) :=
  (dls_corollary_3_16 isBounded_ball hmin hc hR Subset.rfl hp).trans
    ⟨fun h => h.ray_trace hR hc ht,dls_homogeneous_of_ray_trace hc⟩

end LeanGeometry.QValued
