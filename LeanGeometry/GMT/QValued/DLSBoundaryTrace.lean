module

public import LeanGeometry.GMT.QValued.DLSFixedTrace
public import Mathlib.MeasureTheory.Integral.Average
import LeanGeometry.GMT.QValued.DistanceProbes
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith

/-! # Boundary values from scalar distance traces

De Lellis–Spadaro, *Q-valued functions revisited*, arXiv:0803.0060v4,
Definition 0.7 (p. 4) and the uniqueness argument of Proposition 4.5 (p. 59),
at exponent two. Boundary functions are represented on the ambient space,
with equality up to the boundary measure ν. The scalar trace relation is
fixed before choosing the unordered maps. Domain Sobolev membership is
imposed separately.

The equivalence with the variational fixed-trace class uses a scalar
trace-kernel theorem as input. We also give a concrete scalar trace by
interior averages and prove its compatibility with continuous extensions.
No trace-kernel identification for general domains is asserted here.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Set Metric
open scoped Topology ENNReal
attribute [local instance] matchingMetric
local instance boundaryMatchingBorel (Q : ℕ) (E : Type*) [NormedAddCommGroup E] :
    MeasurableSpace (Sym E Q) := borel _

variable {m Q : ℕ} {E : Type*} [NormedAddCommGroup E]
  {Ω : Opens (Source m)} {ν : Measure (Source m)}
  {tr : (Source m → ℝ) → (Source m → ℝ) → Prop}
  {f f' g g' : Source m → Sym E Q}

/-- Definition 0.7 with boundary measure ν and scalar trace relation tr.
Every distance probe has the prescribed scalar boundary value. -/
@[expose] def HasBoundaryTrace (ν : Measure (Source m))
    (tr : (Source m → ℝ) → (Source m → ℝ) → Prop)
    (f g : Source m → Sym E Q) : Prop :=
  AEMeasurable g ν ∧ (∀ T, MemLp (fun x => matchingDist (g x) T) 2 ν) ∧
    ∀ T, tr (fun x => matchingDist (f x) T) (fun x => matchingDist (g x) T)

section Uniqueness

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Probe equalities may each have their own exceptional set. A countable
dense sequence suffices to recover a single almost-everywhere equality. -/
theorem boundary_ae_eq_iff_probes :
    g =ᵐ[ν] g' ↔ ∀ T, (fun x => matchingDist (g x) T) =ᵐ[ν]
      (fun x => matchingDist (g' x) T) := by
  refine ⟨fun h T => h.fun_comp (fun s => matchingDist s T),fun h => ?_⟩
  let : Nonempty (Sym E Q) := ⟨Sym.replicate Q 0⟩
  let : ProperSpace (Sym E Q) := matching_properSpace
  let T := TopologicalSpace.denseSeq (Sym E Q)
  have hT : DenseRange T := TopologicalSpace.denseRange_denseSeq _
  filter_upwards [ae_all_iff.mpr (fun n => h (T n))] with x hx
  apply dist_le_zero.mp
  apply (matchingDist_le_iff_probes T hT _ _ 0).mpr
  intro n
  rw [hx n,sub_self,abs_zero]

/-- Uniqueness of the unordered trace follows from uniqueness of scalar
traces. No common null set across all scalar traces is assumed. -/
theorem HasBoundaryTrace.unique (h : HasBoundaryTrace ν tr f g)
    (h' : HasBoundaryTrace ν tr f g')
    (huniq : ∀ u a b, tr u a → tr u b → a =ᵐ[ν] b) : g =ᵐ[ν] g' :=
  boundary_ae_eq_iff_probes.mpr fun T => huniq _ _ _ (h.2.2 T) (h'.2.2 T)

/-- The scalar trace-kernel identity transfers to all Q-valued maps
admitting boundary traces. -/
theorem sameSobolevTrace_iff_boundary_ae_eq (h : HasBoundaryTrace ν tr f g)
    (h' : HasBoundaryTrace ν tr f' g')
    (hker : ∀ u v a b, tr u a → tr v b →
      (HasZeroProbeTrace Ω (fun x => u x - v x) ↔ a =ᵐ[ν] b)) :
    SameSobolevTrace Ω f f' ↔ g =ᵐ[ν] g' := by
  rw [boundary_ae_eq_iff_probes]
  exact forall_congr' fun T => hker _ _ _ _ (h.2.2 T) (h'.2.2 T)

end Uniqueness

variable {u u' v v' : Source m → ℝ}

/-- The trace obtained by averaging over the part of each ball inside Ω.
Local integrability on the ball intersections ensures that the averages
are genuine integrals. -/
@[expose] def HasBallAverageTrace (Ω : Opens (Source m)) (ν : Measure (Source m))
    (u v : Source m → ℝ) : Prop :=
  (∀ z : Source m, ∀ r > (0 : ℝ), IntegrableOn u (ball z r ∩ (Ω : Set (Source m)))) ∧
    ∀ᵐ z ∂ν, Tendsto (fun r : ℝ => ⨍ y in ball z r ∩ (Ω : Set (Source m)), u y)
      (𝓝[>] 0) (𝓝 (v z))

theorem HasBallAverageTrace.unique (h : HasBallAverageTrace Ω ν u v)
    (h' : HasBallAverageTrace Ω ν u v') : v =ᵐ[ν] v' := by
  filter_upwards [h.2,h'.2] with z hz hz' using tendsto_nhds_unique hz hz'

/-- The averaging relation only depends on the interior and boundary
almost-everywhere classes, with their respective measures. -/
theorem HasBallAverageTrace.congr (h : HasBallAverageTrace Ω ν u v)
    (hu : u =ᵐ[volume.restrict (Ω : Set (Source m))] u') (hv : v =ᵐ[ν] v') :
    HasBallAverageTrace Ω ν u' v' := by
  have he (z : Source m) (r : ℝ) : u =ᵐ[volume.restrict (ball z r ∩ (Ω : Set (Source m)))] u' :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_right hu
  refine ⟨fun z r hr => (h.1 z r hr).congr_fun_ae (he z r),?_⟩
  filter_upwards [h.2,hv] with z hz hvz
  rw [← hvz]
  exact hz.congr' (Eventually.of_forall fun r => average_congr (he z r))

/-- For an extension continuous on the closure, the scalar averages converge
at every boundary point. This uses openness of the domain and does not
require boundary smoothness. -/
theorem hasBallAverageTrace_of_continuousOn
    (hν : ∀ᵐ z ∂ν, z ∈ frontier (Ω : Set (Source m)))
    (hu : ContinuousOn u (closure (Ω : Set (Source m)))) : HasBallAverageTrace Ω ν u u := by
  have hi (z : Source m) (r : ℝ) :
      IntegrableOn u (ball z r ∩ (Ω : Set (Source m))) := by
    have hc := (isCompact_closedBall z r).inter_right
      (isClosed_closure (s := (Ω : Set (Source m))))
    exact (ContinuousOn.integrableOn_compact hc (hu.mono inter_subset_right)).mono_set
      (inter_subset_inter ball_subset_closedBall subset_closure)
  refine ⟨fun z r _ => hi z r,?_⟩
  filter_upwards [hν] with z hz
  have hzc := frontier_subset_closure hz
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousWithinAt_iff.mp (hu z hzc) ε hε
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  obtain ⟨w,hw,hwz⟩ := Metric.mem_closure_iff.mp hzc r hr.1
  have hpos : volume (ball z r ∩ (Ω : Set (Source m))) ≠ 0 :=
    (isOpen_ball.inter Ω.isOpen).measure_ne_zero volume ⟨w,mem_ball'.mpr hwz,hw⟩
  have hfin : volume (ball z r ∩ (Ω : Set (Source m))) ≠ ∞ :=
    ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
  obtain ⟨l,hl,h₁⟩ := exists_le_setAverage hpos hfin (hi z r)
  obtain ⟨k,hk,h₂⟩ := exists_setAverage_le hpos hfin (hi z r)
  have hl' := hd (subset_closure hl.2) ((mem_ball.mp hl.1).trans hr.2)
  have hk' := hd (subset_closure hk.2) ((mem_ball.mp hk.1).trans hr.2)
  rw [Real.dist_eq,abs_lt] at hl' hk' ⊢
  constructor <;> linarith

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Uniqueness for the concrete boundary trace obtained from ball averages. -/
theorem HasBoundaryTrace.ballAverage_unique
    (h : HasBoundaryTrace ν (HasBallAverageTrace Ω ν) f g)
    (h' : HasBoundaryTrace ν (HasBallAverageTrace Ω ν) f g') : g =ᵐ[ν] g' :=
  h.unique h' (fun _ _ _ hv hw => hv.unique hw)

/-- On a bounded open set a continuous representative on the closure gives
the unique trace in the ball-average formulation. The original map can be
changed on any interior null set. The boundary measure is finite and
concentrated on the frontier. -/
theorem hasBoundaryTrace_ballAverage_iff [IsFiniteMeasure ν]
    (hb : Bornology.IsBounded (Ω : Set (Source m)))
    (hν : ∀ᵐ z ∂ν, z ∈ frontier (Ω : Set (Source m)))
    (hc : ContinuousOn f' (closure (Ω : Set (Source m))))
    (he : f =ᵐ[volume.restrict (Ω : Set (Source m))] f') :
    HasBoundaryTrace ν (HasBallAverageTrace Ω ν) f g ↔ g =ᵐ[ν] f' := by
  let : BorelSpace (Sym E Q) := ⟨rfl⟩
  let : ProperSpace (Sym E Q) := matching_properSpace
  have hcl : ∀ᵐ z ∂ν, z ∈ closure (Ω : Set (Source m)) := hν.mono fun _ hz => frontier_subset_closure hz
  have hm : AEMeasurable f' ν := by
    have h := hc.aemeasurable (μ := ν) isClosed_closure.measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem hcl] at h
  have htrace (G : Source m → Sym E Q) (hG : G =ᵐ[ν] f') :
      HasBoundaryTrace ν (HasBallAverageTrace Ω ν) f G := by
    have hcont (T : Sym E Q) :
        ContinuousOn (fun x => matchingDist (f' x) T) (closure (Ω : Set (Source m))) :=
      (LipschitzWith.dist_left T).continuous.comp_continuousOn hc
    refine ⟨hm.congr hG.symm,fun T => ?_,fun T => ?_⟩
    · obtain ⟨C,hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn (hcont T)
      have hlp : MemLp (fun x => matchingDist (f' x) T) 2 ν :=
        MemLp.of_bound (hm.dist aemeasurable_const).aestronglyMeasurable C
          (hcl.mono fun x hx => hC x hx)
      exact hlp.ae_eq (hG.symm.fun_comp (fun s => matchingDist s T))
    · exact (hasBallAverageTrace_of_continuousOn hν (hcont T)).congr
        (he.symm.fun_comp (fun s => matchingDist s T)) (hG.symm.fun_comp (fun s => matchingDist s T))
  exact ⟨fun h => h.ballAverage_unique (htrace f' EventuallyEq.rfl),htrace g⟩

end LeanGeometry.QValued
