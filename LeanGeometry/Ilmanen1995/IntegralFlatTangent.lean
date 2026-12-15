module

public import LeanGeometry.Ilmanen1995.IntegralFlatLimit
public import LeanGeometry.Ilmanen1995.ParabolicCurvatureBallEnergy
public import LeanGeometry.Ilmanen1995.VagueLocalMassBounds
import Mathlib.Order.Filter.Curry
import Mathlib.Tactic.Linarith

/-! # Integer coefficients at flat tangents of a marked limit

The curried filter takes the immersed-slice limit first and the tangent
limit second. The two-dimensional curvature energy of a zoom is bounded
by the original energy on a fixed compact ball.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Plane" => ℝ × ℝ

variable [MeasurableSpace E] [BorelSpace E]

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M]

variable {ι : Type*} {l : Filter ι}

/-- Fixed positive spatial zoom preserves vague convergence of the marked measures. -/
public theorem VagueMeasureTendsto.parabolicSurfaceVarifoldRescale
    {μ : ι → Measure (SurfaceVarifoldPoint E)} {ν : Measure (SurfaceVarifoldPoint E)}
    (h : VagueMeasureTendsto μ l ν) (x : E) {r : ℝ} (hr : 0 < r) :
    VagueMeasureTendsto (fun i ↦ parabolicSurfaceVarifoldRescale x r (μ i)) l
      (parabolicSurfaceVarifoldRescale x r ν) := by
  let e := ((Homeomorph.subRight x).trans
    (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne'))).prodCongr
      (Homeomorph.refl (SurfacePlane E))
  intro f hf hk
  have he (ρ : Measure (SurfaceVarifoldPoint E)) :
      (∫ u, f u ∂LeanGeometry.Ilmanen1995.parabolicSurfaceVarifoldRescale x r ρ) =
      (r⁻¹ ^ 2) * (∫ u, (f ∘ e) u ∂ρ) := by
    change (∫ u, f u ∂(ENNReal.ofReal (r⁻¹ ^ 2) • (ρ.map e))) = _
    rw [integral_smul_measure,integral_map e.measurable.aemeasurable hf.aestronglyMeasurable,
      ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]
    rfl
  simp_rw [he]
  exact (h (f ∘ e) (hf.comp e.continuous) (hk.comp_homeomorph e)).const_mul _

private theorem tendsto_curry_limit {κ : Type*} {k : Filter κ}
    {f : ι → ℝ} {b : ℝ} {g : ι × κ → ℝ} (hf : Tendsto f l (𝓝 b))
    (hg : ∀ᶠ i in l, Tendsto (fun j ↦ g (i,j)) k (𝓝 (f i))) :
    Tendsto g (l.curry k) (𝓝 b) := by
  refine tendsto_nhds.mpr fun U ho hb ↦ mem_curry_iff.mpr ?_
  filter_upwards [hg,hf.eventually (ho.mem_nhds hb)] with i hi hu
  exact hi.eventually (ho.mem_nhds hu)

omit [T2Space M] in
private theorem zoom_away_limit
    (S : ℕ → ProperImmersedSurfaceSlice M E) {Λ : Measure E} [Λ.Regular]
    (hΛ : VagueMeasureTendsto (fun i ↦ (S i).curvatureEnergyMeasure) atTop Λ)
    (x : E) {r : ι → ℝ} (hr : Tendsto r l (𝓝[>] 0))
    (T : ι × ℕ → ProperImmersedSurfaceSlice M E)
    (hT : ∀ i (hi : 0 < r i) j, T (i,j) = (S j).parabolicZoom x hi)
    (K : Set E) (hk : IsCompact K) (hz : 0 ∉ K) :
    Tendsto (fun p ↦ (T p).curvatureEnergyMeasure K) (l.curry atTop) (𝓝 0) := by
  let (j : ℕ) : IsFiniteMeasureOnCompacts (S j).curvatureEnergyMeasure :=
    (S j).isFiniteMeasureOnCompacts_curvatureEnergyMeasure
  refine ENNReal.tendsto_nhds_zero.mpr fun b hb ↦ eventually_curry_iff.mpr ?_
  obtain ⟨U,hx,hU,_,hu⟩ := (measurableSet_singleton x).exists_isOpen_sdiff_lt
    (μ := Λ) (isCompact_singleton.measure_lt_top.ne) hb.ne'
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hx (mem_singleton x)))
  obtain ⟨R,hR⟩ := hk.isBounded.subset_ball (0:E)
  have ht : Tendsto (fun i ↦ r i * R) l (𝓝 0) := by
    simpa using (hr.mono_right nhdsWithin_le_nhds).mul_const R
  filter_upwards [hr.eventually self_mem_nhdsWithin,ht.eventually_lt_const hδ] with i hi hri
  have hi' : 0 < r i := hi
  let e : E ≃ₜ E := (Homeomorph.subRight x).trans
    (Homeomorph.smulOfNeZero (r i)⁻¹ (inv_ne_zero hi'.ne'))
  have he : e ⁻¹' K ⊆ U \ {x} := by
    intro z h
    have hm := Metric.mem_ball.mp (hR h)
    change dist ((r i)⁻¹ • (z-x)) 0 < R at hm
    rw [dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hi').le,
      inv_mul_lt_iff₀ hi'] at hm
    refine ⟨hsub (Metric.mem_ball.mpr ((dist_eq_norm z x).trans_lt (hm.trans hri))),?_⟩
    rintro (rfl : z = x)
    exact hz (by simpa [e] using h)
  filter_upwards [hΛ.eventually_measure_compact_lt (e.isCompact_preimage.mpr hk)
    ((measure_mono he).trans_lt hu)] with j hj
  rw [hT i hi',ProperImmersedSurfaceSlice.curvatureEnergyMeasure_parabolicZoom]
  change ((S j).curvatureEnergyMeasure.map e) K ≤ b
  rw [Measure.map_apply e.measurable hk.measurableSet]
  exact hj.le

omit [T2Space M] in
/-- A marked tangent is itself a limit of actual smooth immersed slices,
with bounded energy on the fixed observation ball. For a Radon energy
limit the zoomed energy tends to zero on all compact sets off the origin.
The inner approximation index is allowed to depend on the radius. -/
public theorem exists_immersed_family_of_vague_tangent [l.NeBot]
    (S : ℕ → ProperImmersedSurfaceSlice M E)
    (h3 : ∀ i j, ContDiffOn ℝ 3 ((S i).position ∘ (S i).inverse j) ((S i).charts j).target)
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E}
    (hV : VagueMeasureTendsto (fun i ↦ (S i).varifold) atTop W)
    (hΛ : VagueMeasureTendsto (fun i ↦ (S i).curvatureEnergyMeasure) atTop Λ)
    (x : E) {r : ι → ℝ} (hr : Tendsto r l (𝓝[>] 0))
    {V : Measure (SurfaceVarifoldPoint E)}
    (ht : VagueMeasureTendsto (fun i ↦ parabolicSurfaceVarifoldRescale x (r i) W) l V) :
    let L := l.curry (atTop : Filter ℕ)
    L.NeBot ∧ ∃ (T : ι × ℕ → ProperImmersedSurfaceSlice M E) (D : ℝ),
      (∀ p j, ContDiffOn ℝ 3 ((T p).position ∘ (T p).inverse j) ((T p).charts j).target) ∧
      VagueMeasureTendsto (fun p ↦ (T p).varifold) L V ∧
      (∀ᶠ p in L, (T p).curvatureEnergyMeasure.real (Metric.closedBall (0:E) 5) ≤ D) ∧
      (Λ.Regular → ∀ K : Set E, IsCompact K → 0 ∉ K →
        Tendsto (fun p ↦ (T p).curvatureEnergyMeasure K) L (𝓝 0)) := by
  intro L
  let T (p : ι × ℕ) := if h : 0 < r p.1 then (S p.2).parabolicZoom x h else S p.2
  have hT (i : ι) (hi : 0 < r i) (j : ℕ) :
      T (i,j) = (S j).parabolicZoom x hi := dite_eq_left hi
  have hT3 (p : ι × ℕ) (k : ℕ) :
      ContDiffOn ℝ 3 ((T p).position ∘ (T p).inverse k) ((T p).charts k).target := by
    dsimp only [T]
    split
    · exact ((h3 p.2 k).sub contDiffOn_const).const_smul _
    · exact h3 p.2 k
  let (j : ℕ) : IsFiniteMeasureOnCompacts (S j).curvatureEnergyMeasure :=
    (S j).isFiniteMeasureOnCompacts_curvatureEnergyMeasure
  obtain ⟨K,hK⟩ := hΛ.exists_uniform_compact_mass (isCompact_closedBall x 6) x
  have hnb : L.NeBot := by
    refine ⟨fun he ↦ ?_⟩
    have hu := empty_mem_iff_bot.mpr he
    obtain ⟨i,hi⟩ := (mem_curry_iff.mp hu).exists
    obtain ⟨j,hj⟩ := hi.exists
    exact hj
  refine ⟨hnb,T,K,hT3,?_,?_,?_⟩
  · intro f hf hk
    apply tendsto_curry_limit (ht f hf hk)
    filter_upwards [hr.eventually self_mem_nhdsWithin] with i hi
    have hi' : 0 < r i := hi
    simp_rw [hT i hi',ProperImmersedSurfaceSlice.varifold_parabolicZoom]
    exact hV.parabolicSurfaceVarifoldRescale x hi' f hf hk
  · apply eventually_curry_iff.mpr
    filter_upwards [hr.eventually (Ioo_mem_nhdsGT zero_lt_one)] with i hi
    refine Eventually.of_forall fun j ↦ ?_
    rw [hT i hi.1]
    let U := (S j).parabolicZoom x hi.1
    let : IsFiniteMeasureOnCompacts U.curvatureEnergyMeasure :=
      U.isFiniteMeasureOnCompacts_curvatureEnergyMeasure
    refine (measureReal_mono (μ := U.curvatureEnergyMeasure)
      (Metric.closedBall_subset_ball (by norm_num : (5:ℝ) < 6))).trans ?_
    rw [show U = (S j).parabolicZoom x hi.1 from rfl,
      (S j).curvatureEnergyMeasure_real_ball_origin_parabolicZoom x hi.1]
    refine (measureReal_mono ((Metric.ball_subset_ball
      (show r i * 6 ≤ 6 by linarith [hi.2])).trans Metric.ball_subset_closedBall)
      (ne_top_of_le_ne_top ENNReal.coe_ne_top (hK j))).trans ?_
    simpa only [Measure.real,ENNReal.coe_toReal] using
      ENNReal.toReal_mono ENNReal.coe_ne_top (hK j)
  · intro hΛ'
    exact zoom_away_limit S hΛ x hr T hT

/-- Any flat marked tangent of a vague limit of smooth immersed slices
with vaguely converging curvature energies has integer coefficient.
The radii can tend to zero through a subsequence. The index at which
the immersed slices approximate the limit can depend on the radius. -/
public theorem exists_nat_of_flat_tangent_of_vague_curvature [l.NeBot]
    (S : ℕ → ProperImmersedSurfaceSlice M E)
    (h3 : ∀ i j, ContDiffOn ℝ 3 ((S i).position ∘ (S i).inverse j) ((S i).charts j).target)
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E}
    (hV : VagueMeasureTendsto (fun i ↦ (S i).varifold) atTop W)
    (hΛ : VagueMeasureTendsto (fun i ↦ (S i).curvatureEnergyMeasure) atTop Λ)
    (x : E) (Q : SurfacePlane E) {b : ℝ} (hb : 0 ≤ b)
    {r : ι → ℝ} (hr : Tendsto r l (𝓝[>] 0))
    (ht : VagueMeasureTendsto (fun i ↦ parabolicSurfaceVarifoldRescale x (r i) W) l
      ((ENNReal.ofReal b • Q.area).map (fun z ↦ (z,Q)))) :
    ∃ n : ℕ, b = n := by
  obtain ⟨hnb,T,_,hT,hv,hk,_⟩ :=
    exists_immersed_family_of_vague_tangent S h3 hV hΛ x hr ht
  exact exists_nat_of_vague_flat_limit_of_bounded_curvature T hT Q hb hv hk

end LeanGeometry.Ilmanen1995
