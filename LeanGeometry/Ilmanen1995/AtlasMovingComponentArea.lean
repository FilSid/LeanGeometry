module

public import LeanGeometry.Ilmanen1995.AtlasCompactCoverage
public import LeanGeometry.Ilmanen1995.ConcentrationThreshold
import all LeanGeometry.Ilmanen1995.AtlasMaterialCoverage
import all LeanGeometry.Ilmanen1995.ApproximationInteriorMass
import all LeanGeometry.Ilmanen1995.ComponentAreaLower
import LeanGeometry.Ilmanen1995.GraphFaceFrontier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Local area bounds for moving material components

Ilmanen (1995), §4, Theorem 1, pp. 23–25. We restrict the mass estimates
to the open material component through the chosen point. The center may
move with the slice in a fixed compact set away from the punctures.
-/

namespace LeanGeometry.Ilmanen1995.UnconditionalShrinkerAtlasData

open Filter Function Set MeasureTheory Topology
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)

variable {F : ℝ × M → E} {μ : ℝ → Measure M} {y : E} {T : ℝ}
    {m : ℝ → Measure E} {k_seq t_seq : ℕ → ℝ}
    {Λ : Measure E} {A : Set E} {τ : A → SurfacePlane E}
    {P : ℝ → E → SurfacePlane E} {d C : ℝ} {B : ℝ → ℝ}

variable [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M]

omit [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M] in
private theorem small_energy_on_compact
    (hsel : HasGaussianBlowupSelection F μ y T k_seq t_seq S W (ν (-1)) Λ C B)
    {K : Set E} (hK : IsCompact K) {b : ℝ} (hb : 0 < b) :
    ∃ a > 0, ∀ᶠ k in atTop, ∀ p ∈ K, ∀ r ∈ Ioc (0 : ℝ) a,
      (∫ x in (S k).position ⁻¹' Metric.ball p r,
        ‖(S k).meanCurvature x‖ ^ 2 ∂(S k).area) ≤ b := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : E)
  let L := max R 0 + 1
  have hL : 0 < L := by unfold L; linarith [le_max_right R 0]
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, L ^ 2 / 2 * (max C 0 * r ^ 2) < b / 2 := by
    have hc : Continuous (fun r : ℝ ↦ L ^ 2 / 2 * (max C 0 * r ^ 2)) := by fun_prop
    exact ((hc.continuousAt (x := 0)).eventually (Iio_mem_nhds
      (a := b / 2) (by simpa using half_pos hb))).filter_mono nhdsWithin_le_nhds
  obtain ⟨a, ha, hsmall'⟩ := ((show ∀ᶠ a : ℝ in 𝓝[>] 0, a ∈ Ioo 0 1 from
    Ioo_mem_nhdsGT zero_lt_one).and hsmall).exists
  refine ⟨a, ha.1, ?_⟩
  filter_upwards [(hsel.1.unit_defect L hL).eventually
    (eventually_lt_nhds (by positivity : (0 : ℝ) < b / 4))] with k hk p hp r hr
  have hsub : Metric.ball p r ⊆ Metric.ball 0 L := by
    intro q hq
    rw [Metric.mem_ball]
    unfold L
    linarith [dist_triangle q p 0, Metric.mem_ball.mp (hR hp), Metric.mem_ball.mp hq,
      le_max_left R 0, hr.2, ha.2]
  have hm := (hsel.1.2.2.2.1 k).2.2.2.2.2.2 p r hr.1
  have hm' : (surfaceVarifoldMass (S k).varifold).real (Metric.ball p r) ≤ max C 0 * a ^ 2 := by
    have hle : C * r ^ 2 ≤ max C 0 * a ^ 2 :=
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg r)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1.le hr.2 2) (le_max_right C 0))
    have hfinite := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (hm.trans (ENNReal.ofReal_le_ofReal hle))
    rwa [ENNReal.toReal_ofReal (mul_nonneg (le_max_right C 0) (sq_nonneg a))] at hfinite
  apply ((S k).meanCurvatureBallEnergy_le_unit_defect p r L hsub).trans
  linarith only [hk, hsmall',
    mul_le_mul_of_nonneg_left hm' (show 0 ≤ L ^ 2 / 2 by positivity)]

private theorem component_lower (X : ProperImmersedSurfaceSlice M E) (x : M)
    {δ η r : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hη' : η < 1 / 2)
    (hc : (7 / 8 * Real.pi) / (1 - η) ^ 2 + η / 16 < (1 - η) * Real.pi)
    (hr : r ∈ Ioc (0 : ℝ) δ)
    (he : (∫ u in X.position ⁻¹' Metric.ball (X.position x) r,
      ‖X.meanCurvature u‖ ^ 2 ∂X.area) ≤ η ^ 2) :
    let U := connectedComponentIn (X.position ⁻¹' Metric.ball (X.position x) (2 * δ)) x
    IsCompact (U ∩ X.position ⁻¹' Metric.closedBall (X.position x) r) ∧
    3 / 4 * Real.pi * r ^ 2 < X.area.real (U ∩ X.position ⁻¹' Metric.ball (X.position x) r) := by
  intro U
  let := ChartedSpace.locallyConnectedSpace Plane M
  let K := X.position ⁻¹' Metric.closedBall (X.position x) r
  have hu : IsOpen U := (Metric.isOpen_ball.preimage X.proper.continuous).connectedComponentIn
  have hK : IsCompact (U ∩ K) := by
    have heq : U ∩ K = closure U ∩ K := by
      refine Subset.antisymm (inter_subset_inter_left _ subset_closure) ?_
      intro y hy
      exact ⟨closure_connectedComponentIn_inter_subset
        ⟨hy.1, Metric.closedBall_subset_ball (by linarith [hr.2] : r < 2 * δ) hy.2⟩, hy.2⟩
    rw [heq, inter_comm]
    exact (X.proper.isCompact_preimage (isCompact_closedBall _ _)).inter_right isClosed_closure
  have hx : x ∈ U := mem_connectedComponentIn (Metric.mem_ball_self (by positivity))
  refine ⟨hK, lt_of_lt_of_le ?_ (area_of_inner_hit X hr.1 hη hη' hc he hu hK
    ⟨x, hx, Metric.mem_ball_self (mul_pos hr.1 hη)⟩)⟩
  exact mul_lt_mul_of_pos_right (by linarith [Real.pi_pos]) (sq_pos_of_pos hr.1)

omit [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M]
    [MeasurableSpace E] [BorelSpace E] in
private theorem shell_area (X : ProperImmersedSurfaceSlice M E)
    {U : Set M} (hU : IsOpen U) {p : E} {a : ℝ} (ha : 0 < a)
    (hl : 3 / 4 * Real.pi * a ^ 2 < X.area.real (U ∩ X.position ⁻¹' Metric.ball p a))
    (hu : X.area.real (U ∩ X.position ⁻¹' Metric.ball p (a * 2)) <
      Real.pi * (1 + 1 / 8) * (a * 2) ^ 2) :
    X.area.real (U ∩ (fun u ↦ ‖X.position u - p‖) ⁻¹' Ioo a (a * 2)) <
      15 / 4 * Real.pi * a ^ 2 := by
  let V (t : ℝ) := U ∩ X.position ⁻¹' Metric.ball p t
  have hsub : V a ⊆ V (a * 2) :=
    inter_subset_inter_right _ (preimage_mono (Metric.ball_subset_ball (by linarith)))
  have hf : X.area (V (a * 2)) ≠ ⊤ := ne_top_of_le_ne_top
    (ProperImmersedSurfaceSlice.material_mass_ne_top (S := X) p (a * 2))
    (measure_mono inter_subset_right)
  have hshell : U ∩ (fun u ↦ ‖X.position u - p‖) ⁻¹' Ioo a (a * 2) ⊆ V (a * 2) \ V a := by
    intro u h
    exact ⟨⟨h.1, Metric.mem_ball.mpr ((dist_eq_norm _ _).trans_lt h.2.2)⟩,
      fun hv ↦ h.2.1.not_gt ((dist_eq_norm _ _).symm.trans_lt (Metric.mem_ball.mp hv.2))⟩
  refine (measureReal_mono hshell (ne_top_of_le_ne_top hf (measure_mono sdiff_subset))).trans_lt ?_
  rw [measureReal_sdiff hsub (hU.inter (Metric.isOpen_ball.preimage
    X.proper.continuous)).measurableSet hf]
  unfold V
  linarith only [hu, hl]

/-- For each moving material center over K, the open component through that
point lies on a single embedded chart sheet. Both bounds are on its actual
open-ball area with one common radius and tail, even at higher density.
The shell bound uses the same component for all radii. -/
public theorem exists_moving_component_area_bounds
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k_seq t_seq S W (ν (-1)) Λ C B)
    (hQ : IsClosed Q) {K : Set E} (hK : IsCompact K) (hKQ : K ⊆ Qᶜ) :
    ∃ (s : Finset D.atlas.ι) (δ : ℝ), 0 < δ ∧ ∀ᶠ k in atTop,
      let X := S (D.diag k)
      ∀ x, X.position x ∈ K →
        let p := X.position x
        let U := connectedComponentIn (X.position ⁻¹' Metric.ball p (2 * δ)) x
        IsOpen U ∧ IsConnected U ∧
        (∃ i ∈ s, D.tailIdx i ≤ k ∧ U ⊆ D.compSet i k ∧
          IsClosedEmbedding ((D.compSet i k).domRestrict X.position) ∧
          Metric.closedBall p (2 * δ) ⊆ D.atlas.U i \ Q) ∧
        (∀ r ∈ Ioc (0 : ℝ) δ, IsCompact (U ∩ X.position ⁻¹' Metric.closedBall p r) ∧
          X.area.real (U ∩ X.position ⁻¹' Metric.ball p r) ∈
            Ioo (3 / 4 * Real.pi * r ^ 2) (Real.pi * (1 + 1 / 8) * r ^ 2)) ∧
        ∀ a > 0, a * 2 ≤ δ →
          X.area.real (U ∩ (fun u ↦ ‖X.position u - p‖) ⁻¹' Ioo a (a * 2)) <
            15 / 4 * Real.pi * a ^ 2 := by
  obtain ⟨_, w, s, b, hb, _, hs, _, hev⟩ := D.exists_compact_material_cover h hsel hQ hK hKQ
  obtain ⟨η, hη, hη', hc⟩ := ProperImmersedSurfaceSlice.choose_inner_fraction
    (by linarith [Real.pi_pos] : 7 / 8 * Real.pi < Real.pi)
  obtain ⟨a₀, ha₀, henergy⟩ := small_energy_on_compact hsel hK (sq_pos_of_pos hη)
  choose R hR hEmb using D.eventually_embedded_compSet
  have hrs : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i ∈ s, δ < R i := s.eventually_all.mpr fun i _ ↦
    (eventually_lt_nhds (hR i)).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, hδ, hδb, hδa, hδR⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from
    self_mem_nhdsWithin).and (((eventually_lt_nhds (half_pos hb)).filter_mono
      nhdsWithin_le_nhds).and (((eventually_lt_nhds ha₀).filter_mono
      nhdsWithin_le_nhds).and hrs))).exists
  refine ⟨s, δ, hδ, ?_⟩
  filter_upwards [hev, s.eventually_all.mpr fun i _ ↦ hEmb i,
      D.strictMono_diag.tendsto_atTop.eventually henergy] with k hk hemb he
  intro X x hx p U
  let := ChartedSpace.locallyConnectedSpace Plane M
  have hU : IsOpen U := (Metric.isOpen_ball.preimage X.proper.continuous).connectedComponentIn
  have hconn : IsConnected U :=
    isConnected_connectedComponentIn_iff.mpr (Metric.mem_ball_self (by positivity))
  obtain ⟨j, _, hj⟩ := hk.2.2 x hx
  have hball : Metric.closedBall p (2 * δ) ⊆ Metric.closedBall (w j).center (w j).radius :=
    (Metric.closedBall_subset_closedBall (by linarith : 2 * δ ≤ b)).trans
      (hj.trans ((Metric.ball_subset_ball (half_le_self (w j).radius_pos.le)).trans
        Metric.ball_subset_closedBall))
  have hmap : MapsTo X.position U (Metric.closedBall (w j).center (w j).radius) :=
    fun _ hu ↦ hball (Metric.ball_subset_closedBall
      (connectedComponentIn_subset (X.position ⁻¹' Metric.ball p (2 * δ)) x hu))
  obtain ⟨q, hq, _⟩ := (hk.1 j).connected U hconn hmap
  let i := (w j).label q
  have hi : i ∈ s := (hs _).mpr ⟨j, q, rfl⟩
  have hsub : Metric.closedBall p (2 * δ) ⊆ D.atlas.U i \ Q :=
    fun _ hz ↦ ⟨(w j).inside q (hball hz), (w j).avoids (hball hz)⟩
  have hp : p ∈ D.atlas.U i := (hsub (Metric.mem_closedBall_self (by positivity))).1
  have hbds (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) δ) :
      IsCompact (U ∩ X.position ⁻¹' Metric.closedBall p r) ∧
      X.area.real (U ∩ X.position ⁻¹' Metric.ball p r) ∈
        Ioo (3 / 4 * Real.pi * r ^ 2) (Real.pi * (1 + 1 / 8) * r ^ 2) := by
    obtain ⟨hcomp, hlo⟩ := component_lower X x hδ hη hη' hc hr
      (he p hx r ⟨hr.1, hr.2.trans hδa.le⟩)
    refine ⟨hcomp, hlo, ?_⟩
    have hf : X.area (D.compSet i k ∩ X.position ⁻¹' Metric.ball p r) ≠ ⊤ :=
      ne_top_of_le_ne_top (ProperImmersedSurfaceSlice.material_mass_ne_top (S := X) p r)
        (measure_mono inter_subset_right)
    exact (measureReal_mono (inter_subset_inter_left _ hq) hf).trans_lt
      ((hemb i hi).2.2.2 p hp r ⟨hr.1, hr.2.trans (hδR i hi).le⟩)
  refine ⟨hU, hconn, ⟨i, hi, (hk.2.1 i hi).1, hq, (hemb i hi).2.2.1, hsub⟩,
    hbds, fun a ha haδ ↦ ?_⟩
  exact shell_area X hU ha (hbds a ⟨ha, by linarith⟩).2.1 (hbds (a * 2) ⟨by positivity, haδ⟩).2.2

omit [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M] in
private theorem threshold_at_nonempty_support
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    {L ε : ℝ} (hd : d ≤ L) (hε : ε ∈ Ioc 0 (branchedConcentrationThreshold L))
    {z : E} (hz : z ∈ (ν (-1)).support) :
    ε ^ 2 < Real.pi / 16 / (32 : ℝ) ^ 3 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ht⟩ := h
  have h1 := ((ht (-1) (by norm_num)).2.2.2.2.2 z hz)
  have hd' : 1 ≤ d := h1.1.trans h1.2
  have hm : (32 : ℝ) ≤ 16 * (max d 0 + 1) := by linarith [le_max_left d 0]
  exact ((pow_le_pow_left₀ hε.1.le hε.2 2).trans_lt
    (branchedConcentrationThreshold_sq_lt d L hd)).trans_le
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by norm_num) hm 3))

/-- The three annular estimates on a single moving component at every
sufficiently small scale. For each k and x the component U is fixed before
choosing the scale a. This works uniformly on the same diagonal. -/
public theorem exists_moving_component_annular_bounds
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k_seq t_seq S W (ν (-1)) Λ C B)
    {L ε : ℝ} (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B)
    (hd : d ≤ L) (hε : ε ∈ Ioc 0 (branchedConcentrationThreshold L))
    {K : Set E} (hK : IsCompact K) (hKQ : K ⊆ Qᶜ) :
    ∃ δ > 0, ∃ δ₀ ∈ Ioc (0 : ℝ) δ, ∀ᶠ k in atTop,
      let X := S (D.diag k)
      ∀ x, X.position x ∈ K →
        let p := X.position x
        let U := connectedComponentIn (X.position ⁻¹' Metric.ball p (2 * δ)) x
        ∀ a > 0, a * 2 ≤ δ₀ →
          X.area.real (U ∩ (fun u ↦ ‖X.position u - p‖) ⁻¹' Ioo a (a * 2)) <
            4 * Real.pi * a ^ 2 ∧
          (∀ r ∈ Ioo a (a * 2), 3 / 4 * Real.pi * r ^ 2 ≤
            X.area.real (U ∩ X.position ⁻¹' Metric.ball p r)) ∧
          (32 : ℝ) ^ 3 * (∫ u in U ∩ X.position ⁻¹' Metric.closedBall p (a * 2),
            X.secondFundamentalSq u ∂X.area) < Real.pi / 16 := by
  obtain ⟨_, δ, hδ, harea⟩ := D.exists_moving_component_area_bounds h hsel hQ.2.2.2.1 hK hKQ
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : E)
  have hRK : K ⊆ Metric.ball 0 (max R 1) \ Q :=
    fun _ hx ↦ ⟨Metric.ball_subset_ball (le_max_left _ _) (hR hx), hKQ hx⟩
  obtain ⟨ρ, hρ, _, b, hb, _, hcurv⟩ := hQ.2.2.2.2.2.2 _ (by positivity) K hK hRK
  have ht : TendstoLocallyHausdorff (fun k ↦ range (S k).position) (ν (-1)).support :=
    hsel.1.2.2.2.2.2.2.2.1
  refine ⟨δ, hδ, min δ ρ, ⟨lt_min hδ hρ, min_le_left _ _⟩, ?_⟩
  filter_upwards [harea, D.strictMono_diag.tendsto_atTop.eventually hcurv,
    D.strictMono_diag.tendsto_atTop.eventually (ht K hK 1 zero_lt_one)] with k hk hA hsup
  intro X x hx p U a ha ha'
  have haδ := ha'.trans (min_le_left _ _)
  obtain ⟨_, _, _, hball, hshell⟩ := hk x hx
  refine ⟨(hshell a ha haδ).trans ?_, fun r hr ↦ (hball r
    ⟨ha.trans hr.1, hr.2.le.trans haδ⟩).2.1.le, ?_⟩
  · exact mul_lt_mul_of_pos_right (by linarith [Real.pi_pos]) (sq_pos_of_pos ha)
  -- A material point over K supplies a limiting support point on this tail.
  -- This justifies the threshold for multiplicity one also when d is small.
  obtain ⟨q, hq, _⟩ := Metric.mem_thickening_iff.mp (hsup.1 ⟨hx, mem_range_self x⟩)
  have hsmall := threshold_at_nonempty_support h hd hε hq
  have hmass : X.curvatureEnergyMeasure (Metric.closedBall p ρ) < ENNReal.ofReal (ε ^ 2) :=
    (hA p hx).trans hb
  have hmass' : X.curvatureEnergyMeasure.real (Metric.closedBall p ρ) < ε ^ 2 :=
    (ENNReal.lt_ofReal_iff_toReal_lt (ne_top_of_lt hmass)).mp hmass
  rw [X.curvatureEnergyMeasure_real_apply_of_subset_isCompact Metric.isClosed_closedBall.measurableSet
    Subset.rfl (isCompact_closedBall _ _)] at hmass'
  have hsub : U ∩ X.position ⁻¹' Metric.closedBall p (a * 2) ⊆
      X.position ⁻¹' Metric.closedBall p ρ :=
    inter_subset_right.trans (preimage_mono
      (Metric.closedBall_subset_closedBall (ha'.trans (min_le_right _ _))))
  have hint := setIntegral_mono_set (X.integrableOn_secondFundamentalSq_of_subset_isCompact
    Subset.rfl (isCompact_closedBall p ρ)) (.of_forall X.secondFundamentalSq_nonneg)
    (.of_forall hsub)
  rw [mul_comm, ← lt_div_iff₀ (by positivity : 0 < (32 : ℝ) ^ 3)]
  exact (hint.trans_lt hmass').trans hsmall

end LeanGeometry.Ilmanen1995.UnconditionalShrinkerAtlasData
