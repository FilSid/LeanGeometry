module

public import LeanGeometry.Ilmanen1995.NestedUnitLimits
public import LeanGeometry.Ilmanen1995.UnitComponentArea
import all LeanGeometry.Ilmanen1995.ComponentMassLimit
import all LeanGeometry.Ilmanen1995.LabeledMaterialCuts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Support, ball bounds and sphere-null restriction for component limits -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {p z : E} {a r b s u δ : ℝ} {m : ℕ}
    {W : Measure (SurfaceVarifoldPoint E)} {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    {U : Set E}
    {θ : E → ℝ}
open ProperImmersedSurfaceSlice

local notation "Plane" => ℝ × ℝ
open scoped Manifold ContDiff
local notation "IP" => 𝓘(ℝ, Plane)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [BorelSpace M] {X : ℕ → ProperImmersedSurfaceSlice M E}
    {A : ℕ → Fin m → Set M} {t : ℕ → ℝ}

variable {η : ℝ}

/-- The full component measures vanish outside the limiting closed ball. -/
public theorem HasEmbeddedComponentSequence.support_subset
    (h : HasEmbeddedComponentSequence X p a s η V) (j : Fin m) :
    (surfaceVarifoldMass (V j)).support ⊆ Metric.closedBall p s := by
  obtain ⟨hr,φ,t,A,_,ht,hl,_,hc⟩ := h
  let := hr j
  intro z hz
  by_contra hn
  have hd := lt_of_not_ge (mt Metric.mem_closedBall.mpr hn)
  obtain ⟨b,hb,hb'⟩ := exists_between hd
  obtain ⟨i,hi,hi'⟩ := ((ht.eventually (Iio_mem_nhds hb)).and
    (part_hit (X := X ∘ φ) (A := A) j (hc j) hz (sub_pos.mpr hb'))).exists
  obtain ⟨x,hx,hx'⟩ := hi'
  obtain ⟨_,e,he⟩ := hl i
  rw [he] at hx
  obtain ⟨w,_,rfl⟩ := hx
  have hw : dist ((X (φ i)).position w.val) p ≤ t i := Metric.mem_closedBall.mp w.property
  have hz' : dist z ((X (φ i)).position w.val) < dist z p - b := by
    rw [dist_comm]
    exact Metric.mem_ball.mp hx'
  linarith only [show t i < b from hi,hw,hz',dist_triangle z ((X (φ i)).position w.val) p]

private theorem upper_limit_inner
    (h : HasEmbeddedComponentSequence X p a s η V) (hη : 0 < η) (j : Fin m)
    (hz : z ∈ Metric.ball p s) (hr : r ∈ Ioo (0:ℝ) s) :
    (surfaceVarifoldMass (V j)).real (Metric.ball z r) ≤ Real.pi*(1+η)*r^2 := by
  obtain ⟨hreg,φ,t,A,_,ht,_,hb,hc⟩ := h
  let := hreg j
  apply upper_part (X := X ∘ φ) (A := A) j (hc j) (by positivity)
  filter_upwards [ht.eventually (Ioi_mem_nhds (Metric.mem_ball.mp hz)),
    ht.eventually (Ioi_mem_nhds hr.2)] with i hzi hri
  exact (hb i j).2 _ (Metric.mem_closedBall.mpr (le_of_lt hzi)) r ⟨hr.1,le_of_lt hri⟩

/-- The area upper bound survives with the same slack, including
at the endpoint radius. The normalization of Euclidean area is πr². -/
public theorem HasEmbeddedComponentSequence.mass_le
    (h : HasEmbeddedComponentSequence X p a s η V) (hη : 0 < η) (j : Fin m)
    (hz : z ∈ Metric.ball p s) (hr : r ∈ Ioc (0:ℝ) s) :
    (surfaceVarifoldMass (V j)).real (Metric.ball z r) ≤ Real.pi*(1+η)*r^2 := by
  let := h.1 j
  let := isFiniteMeasureOnCompacts_surfaceVarifoldMass (V j)
  have hp : 0 < r := hr.1
  rw [Measure.real,← ENNReal.le_ofReal_iff_toReal_le
    (ne_top_of_le_ne_top (isCompact_closedBall z r).measure_lt_top.ne
      (measure_mono Metric.ball_subset_closedBall)) (by positivity),
    Metric.isOpen_ball.measure_eq_iSup_isCompact]
  refine iSup_le fun K ↦ iSup_le fun hK ↦ iSup_le fun hC ↦ ?_
  obtain ⟨u,hu,hu'⟩ := compact_in_limit_ball hC hK
  let v := max u (r/2)
  have hv : 0 < v := lt_of_lt_of_le (half_pos hp) (le_max_right ..)
  have hv' : v < r := max_lt hu (half_lt_self hp)
  refine (measure_mono (hu'.trans (Metric.ball_subset_ball (le_max_left u (r/2))))).trans ?_
  rw [ENNReal.le_ofReal_iff_toReal_le
    (ne_top_of_le_ne_top (isCompact_closedBall z v).measure_lt_top.ne
      (measure_mono Metric.ball_subset_closedBall)) (by positivity)]
  exact (upper_limit_inner h hη j hz ⟨hv,hv'.trans_le hr.2⟩).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le hv'.le 2) (by positivity))

/-- On a sphere carrying no total mass, the exterior remainder can
be removed by restricting only the total measure to the open ball. -/
public theorem HasEmbeddedComponentSequence.sum_of_sphere_null
    (h : HasEmbeddedComponentSequence X p a s η V)
    (hw : IsLocalComponentSum W V (Metric.ball p s))
    (hz : surfaceVarifoldMass W (Metric.sphere p s) = 0) :
    ∑ j, V j = W.restrict (Prod.fst ⁻¹' Metric.ball p s) := by
  rw [hw.restrict]
  refine Finset.sum_congr rfl fun j _ ↦ Eq.symm (Measure.restrict_eq_self_of_ae_mem ?_)
  refine ae_of_ae_map (f := Prod.fst) (p := fun x ↦ x ∈ Metric.ball p s)
    measurable_fst.aemeasurable ?_
  change ∀ᵐ x ∂surfaceVarifoldMass (V j), x ∈ Metric.ball p s
  have hm : surfaceVarifoldMass (V j) ≤ surfaceVarifoldMass W :=
    Measure.map_mono (hw.le j) measurable_fst
  have hs : ∀ᵐ x ∂surfaceVarifoldMass (V j), x ∉ Metric.sphere p s := by
    rw [ae_iff]
    simpa only [not_not,ofPred_mem_eq] using ((hm (Metric.sphere p s)).trans_eq hz).antisymm bot_le
  filter_upwards [Measure.support_mem_ae,hs] with x hx hx'
  exact lt_of_le_of_ne (Metric.mem_closedBall.mp (h.support_subset j hx))
    (fun he ↦ hx' (Metric.mem_sphere.mpr he))

end LeanGeometry.Ilmanen1995
