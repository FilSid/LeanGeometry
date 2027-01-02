module

public import LeanGeometry.Ilmanen1995.EmbeddedEndFlatness
public import LeanGeometry.Ilmanen1995.EmbeddedEndSingleSheet
public import LeanGeometry.Ilmanen1995.EmbeddedSheetContact
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# End Flatness, Dyadic Annulus Telescoping, and Single-Sheet Rigidity (Ilmanen 1995, Theorem 2)

Builds on `EmbeddedEndFlatness.lean` and `EmbeddedEndSingleSheet.lean` to provide:

1. `euclideanHausdorffArea_planar_annulus_le` and `euclideanHausdorffArea_graph_annulus_le`:
   2D Hausdorff area bound for an `η`-Lipschitz graph over a subset of a planar annulus
   `ball (0 : L) r_out \ closedBall (0 : L) r_in`, without requiring a fixed plane across scales.
2. `theta_le_one_of_dyadic_plane_annuli` and `theta_eq_one_of_dyadic_plane_annuli`:
   upper density bound `θ_c ≤ 1` (and `θ_c = 1` when `1 ≤ θ_c`) when each dyadic annulus
   `ball q ((1/2)^m * r) \ ball q ((1/2)^(m+1) * r)` is covered by a single `η`-Lipschitz graph
   over its **own** scale-dependent 2-plane `L_m` (no uniqueness of the blowup tangent plane
   required before point removal).
3. `radial_proj_ne_zero_of_flat_plane_and_tilt`: if a point `z ≠ q` lies within `η * ‖z - q‖`
   of a 2-plane `P_L` and its tangent plane `T_z` satisfies `‖T_z.val - P_L.val‖ ≤ η` with
   `2 * η < 1`, then `T_z.val (z - q) ≠ 0`.
4. `radial_norm_sq_strictMonoOn_ray`: strict monotonicity of `t ↦ t^2 + (u (t • ω))^2` along rays
   for a flat `η`-Lipschitz graph over an annulus.
5. `isPreconnected_shells_of_overlapping_annuli`: overlapping-annulus component propagation
   showing that if `C = ⋃ m, S_m` is preconnected and every connected component of `S_m` (resp.
   `S_{m+1}`) intersects `O_m = S_m ∩ S_{m+1}` in a nonempty connected set, then every shell
   `S_m` is preconnected (zero ODEs, zero Morse flow).
6. `false_of_distinct_planes_embedded_disk_limits`: contradiction when two distinct 2-planes in
   `dim E = 3` are simultaneously approximated in volume inside `ball x₀ ρ` (`x₀ ∈ L₁ ∩ L₂`) by
   disjoint connected embedded disk frontiers.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal Real Topology

section DyadicAnnulusArea

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- The 2-dimensional Euclidean Hausdorff area of a planar annulus
`ball (0 : L) r_out \ closedBall (0 : L) r_in` in a 2-plane `L` is at most
`π * (r_out^2 - r_in^2)`. -/
public theorem euclideanHausdorffArea_planar_annulus_le
    (L : Submodule ℝ E) (hL : Module.finrank ℝ L = 2)
    {r_in r_out : ℝ} (h_in : 0 ≤ r_in) (h_le : r_in ≤ r_out) :
    (μHE[2] : Measure L) (ball (0 : L) r_out \ closedBall (0 : L) r_in) ≤
      ENNReal.ofReal (Real.pi * (r_out ^ 2 - r_in ^ 2)) := by
  have hsub : ball (0 : L) r_out \ closedBall (0 : L) r_in ⊆
      ball (0 : L) r_out \ ball (0 : L) r_in :=
    Set.sdiff_subset_sdiff_right ball_subset_closedBall
  have hdiff : (μHE[2] : Measure L) (ball (0 : L) r_out \ ball (0 : L) r_in) =
      (μHE[2] : Measure L) (ball (0 : L) r_out) - (μHE[2] : Measure L) (ball (0 : L) r_in) :=
    measure_sdiff (ball_subset_ball h_le) isOpen_ball.nullMeasurableSet
      (by
        rw [euclideanHausdorffArea_ball_of_finrank_two hL 0 h_in]
        exact ENNReal.ofReal_ne_top)
  calc (μHE[2] : Measure L) (ball (0 : L) r_out \ closedBall (0 : L) r_in)
      ≤ (μHE[2] : Measure L) (ball (0 : L) r_out \ ball (0 : L) r_in) := measure_mono hsub
    _ = (μHE[2] : Measure L) (ball (0 : L) r_out) - (μHE[2] : Measure L) (ball (0 : L) r_in) :=
          hdiff
    _ = ENNReal.ofReal (Real.pi * r_out ^ 2) - ENNReal.ofReal (Real.pi * r_in ^ 2) := by
          rw [euclideanHausdorffArea_ball_of_finrank_two hL 0 (h_in.trans h_le),
            euclideanHausdorffArea_ball_of_finrank_two hL 0 h_in]
    _ = ENNReal.ofReal (Real.pi * (r_out ^ 2 - r_in ^ 2)) := by
          rw [← ENNReal.ofReal_sub _ (by positivity)]
          congr 1; ring

/-- The 2-dimensional Euclidean Hausdorff area of the image of a subset
`Ω ⊆ ball (0 : L) r_out \ closedBall (0 : L) r_in` under an `η`-Lipschitz graph
over a 2-plane `L` is at most `(1 + η^2) * π * (r_out^2 - r_in^2)`. -/
public theorem euclideanHausdorffArea_graph_annulus_le
    (L : Submodule ℝ E) (hL : Module.finrank ℝ L = 2)
    {ν : E} (hν_orth : ν ∈ Lᗮ) (hν_norm : ‖ν‖ = 1)
    (q : E) {r_in r_out η : ℝ} (h_in : 0 ≤ r_in) (h_le : r_in ≤ r_out) (hη : 0 ≤ η)
    {Ω : Set L} (hΩ : Ω ⊆ ball (0 : L) r_out \ closedBall (0 : L) r_in)
    {u : L → ℝ} (hu : LipschitzOnWith (Real.toNNReal η) u Ω) :
    (μHE[2] : Measure E) ((fun x : L ↦ q + (x : E) + u x • ν) '' Ω) ≤
      ENNReal.ofReal ((1 + η ^ 2) * (Real.pi * (r_out ^ 2 - r_in ^ 2))) := by
  let G : L → E := fun x ↦ q + (x : E) + u x • ν
  have hLip : LipschitzOnWith (Real.toNNReal (Real.sqrt (1 + η ^ 2))) G Ω :=
    lipschitzOnWith_graph_of_lipschitzOnWith L hν_orth hν_norm q hη hu
  have hmul : (μHE[2] : Measure E) (G '' Ω) ≤
      (Real.toNNReal (Real.sqrt (1 + η ^ 2)) : ℝ≥0∞) ^ (2 : ℕ) * (μHE[2] : Measure L) Ω :=
    euclideanHausdorffMeasure_image_le_of_lipschitzOnWith hLip 2
  have hcoeff : (Real.toNNReal (Real.sqrt (1 + η ^ 2)) : ℝ≥0∞) ^ (2 : ℕ) =
      ENNReal.ofReal (1 + η ^ 2) := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  have hΩ_le : (μHE[2] : Measure L) Ω ≤ ENNReal.ofReal (Real.pi * (r_out ^ 2 - r_in ^ 2)) :=
    (measure_mono hΩ).trans (euclideanHausdorffArea_planar_annulus_le L hL h_in h_le)
  calc (μHE[2] : Measure E) (G '' Ω)
      ≤ ENNReal.ofReal (1 + η ^ 2) * (μHE[2] : Measure L) Ω := by rwa [hcoeff] at hmul
    _ ≤ ENNReal.ofReal (1 + η ^ 2) * ENNReal.ofReal (Real.pi * (r_out ^ 2 - r_in ^ 2)) :=
          mul_le_mul_right hΩ_le _
    _ = ENNReal.ofReal ((1 + η ^ 2) * (Real.pi * (r_out ^ 2 - r_in ^ 2))) :=
          (ENNReal.ofReal_mul (by positivity)).symm

/-- Scale-dependent dyadic single-sheet annular covering property:
for every tolerance `η ∈ (0, 1/2)` and every `δ > 0`, there is a scale
`r ∈ (0, min r₀ δ)` such that for every dyadic index `m : ℕ`, the half-open
dyadic annulus `ball q ((1/2)^m * r) \ ball q ((1/2)^(m+1) * r)` is covered by
a single `η`-Lipschitz graph over some (possibly `m`-dependent!) 2-plane `L_m`
through `q` with domain in
`ball 0 ((1 + η) * (1/2)^m * r) \ closedBall 0 ((1 - η) * (1/2)^(m+1) * r)`. -/
@[expose] public def HasDyadicSingleGraphAnnuli
    (V_c : Measure (SurfaceVarifoldPoint E)) (q : E) (r₀ : ℝ) : Prop :=
  ∀ η ∈ Ioo (0 : ℝ) (1 / 2), ∀ δ > 0,
    ∃ r ∈ Ioo (0 : ℝ) (min r₀ δ),
      ∀ m : ℕ,
        let ρ := (1 / 2 : ℝ) ^ m * r
        ∃ (L : Submodule ℝ E) (_ : Module.finrank ℝ L = 2) (ν : E),
          ν ∈ Lᗮ ∧ ‖ν‖ = 1 ∧
          ∃ (Ω : Set L) (u : L → ℝ),
            Ω ⊆ ball (0 : L) ((1 + η) * ρ) \ closedBall (0 : L) ((1 - η) * (ρ / 2)) ∧
            LipschitzOnWith (Real.toNNReal η) u Ω ∧
            (surfaceVarifoldMass V_c).support ∩ (ball q ρ \ ball q (ρ / 2)) ⊆
              (fun x : L ↦ q + (x : E) + u x • ν) '' Ω

/-- Finite geometric sum bound `∑ m ∈ range N, (1/4)^m ≤ 4/3`. -/
private theorem sum_quarter_pow_le (N : ℕ) :
    ∑ m ∈ Finset.range N, ((1 / 4 : ℝ) ^ m) ≤ 4 / 3 := by
  have hgeom : ∑ m ∈ Finset.range N, ((1 / 4 : ℝ) ^ m) =
      (1 - (1 / 4 : ℝ) ^ N) / (1 - (1 / 4 : ℝ)) := by
    rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
    ring
  rw [hgeom]
  have hpow : 0 ≤ (1 / 4 : ℝ) ^ N := by positivity
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, div_le_iff₀ (by norm_num : (0 : ℝ) < 3 / 4)]
  linarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Half-open dyadic annuli plus the inner ball cover `ball q r`. -/
private theorem ball_subset_inner_union_dyadic_annuli {q : E} {r : ℝ} (N : ℕ) :
    ball q r ⊆ ball q ((1 / 2 : ℝ) ^ N * r) ∪
      ⋃ m ∈ Finset.range N,
        (ball q ((1 / 2 : ℝ) ^ m * r) \ ball q ((1 / 2 : ℝ) ^ m * r / 2)) := by
  intro x hx
  have hxd : dist x q < r := mem_ball.mp hx
  by_cases hin : dist x q < (1 / 2 : ℝ) ^ N * r
  · exact Or.inl (mem_ball.mpr hin)
  · push Not at hin
    let S_m := {m : ℕ | (1 / 2 : ℝ) ^ m * r ≤ dist x q}
    have hS_ne : S_m.Nonempty := ⟨N, hin⟩
    let k := Nat.find hS_ne
    have hk_mem : (1 / 2 : ℝ) ^ k * r ≤ dist x q := Nat.find_spec hS_ne
    have hk_le_N : k ≤ N := Nat.find_min' hS_ne hin
    have hk_pos : 0 < k := by
      by_contra hk0
      have : k = 0 := by omega
      rw [this, pow_zero, one_mul] at hk_mem
      linarith
    let m := k - 1
    have hm_lt : m < N := by omega
    have hm_lt_k : m < k := by omega
    have hgt_m : dist x q < (1 / 2 : ℝ) ^ m * r := lt_of_not_ge (Nat.find_min hS_ne hm_lt_k)
    have hle_m : (1 / 2 : ℝ) ^ m * r / 2 ≤ dist x q := by
      have heq : (1 / 2 : ℝ) ^ m * r / 2 = (1 / 2 : ℝ) ^ k * r := by
        have hkm : k = m + 1 := by omega
        rw [hkm, pow_succ]; ring
      rwa [heq]
    exact Or.inr (mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr hm_lt,
      mem_ball.mpr hgt_m, fun hb ↦ (not_lt.mpr hle_m) (mem_ball.mp hb)⟩)

/-- **Upper density bound `θ_c ≤ 1` from scale-dependent dyadic single-sheet
annular graphs** (does **not** require uniqueness of the blowup tangent plane
before point removal!). -/
public theorem theta_le_one_of_dyadic_plane_annuli
    {V_c : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts V_c]
    {q : E} {r₀ θ_c : ℝ} (hr₀ : 0 < r₀)
    (hShrink : IsWeakStaticSurfaceShrinkerOn V_c (ball q r₀))
    (hArea : (surfaceVarifoldMass V_c).restrict (ball q r₀) =
      (μHE[2] : Measure E).restrict ((surfaceVarifoldMass V_c).support ∩ ball q r₀))
    (hθ : Tendsto (fun r ↦ (surfaceVarifoldMass V_c).real (ball q r) / (Real.pi * r ^ 2))
      (𝓝[>] 0) (𝓝 θ_c))
    (hDyadic : HasDyadicSingleGraphAnnuli V_c q r₀) :
    θ_c ≤ 1 := by
  have : IsFiniteMeasureOnCompacts (surfaceVarifoldMass V_c) :=
    isFiniteMeasureOnCompacts_surfaceVarifoldMass V_c
  let ρ_max : ℝ := min (r₀ / 2) (1 / 2)
  have hρ_max_pos : 0 < ρ_max := lt_min (half_pos hr₀) (by norm_num)
  let C₀ : ℝ := Real.exp (((‖q‖ + 1) / 2) * ρ_max) *
    ((surfaceVarifoldMass V_c).real (ball q ρ_max) / (Real.pi * ρ_max ^ 2))
  have hinner_bound : ∀ s ∈ Ioo (0 : ℝ) ρ_max,
      (surfaceVarifoldMass V_c).real (ball q s) ≤ C₀ * (Real.pi * s ^ 2) := by
    intro s hs
    have hρ_le_r0 : ρ_max < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀)
    have hρ_le_1 : ρ_max < 1 := (min_le_right _ _).trans_lt (by norm_num)
    let δ_ext : ℝ := min ((r₀ - ρ_max) / 2) ((1 - ρ_max) / 2)
    have hδ_ext_pos : 0 < δ_ext := lt_min (half_pos (sub_pos.mpr hρ_le_r0))
      (half_pos (sub_pos.mpr hρ_le_1))
    have hmono := hShrink.corrected_ratio_mono
      (ball_subset_ball (by linarith [min_le_left ((r₀ - ρ_max) / 2) ((1 - ρ_max) / 2)] :
        ρ_max + δ_ext ≤ r₀))
      (by linarith [min_le_right ((r₀ - ρ_max) / 2) ((1 - ρ_max) / 2)] : ρ_max + δ_ext ≤ 1)
      ⟨hs.1, by linarith [hs.2]⟩ ⟨hρ_max_pos, by linarith⟩ hs.2.le
    have hexp_ge : 1 ≤ Real.exp (((‖q‖ + 1) / 2) * s) :=
      Real.one_le_exp (mul_nonneg (by positivity) hs.1.le)
    have hratio : (surfaceVarifoldMass V_c).real (ball q s) / (Real.pi * s ^ 2) ≤ C₀ := by
      have h1 : (surfaceVarifoldMass V_c).real (ball q s) / (Real.pi * s ^ 2) ≤
          Real.exp (((‖q‖ + 1) / 2) * s) *
            ((surfaceVarifoldMass V_c).real (ball q s) / (Real.pi * s ^ 2)) :=
        le_mul_of_one_le_left (div_nonneg measureReal_nonneg (by positivity)) hexp_ge
      exact h1.trans hmono
    exact (div_le_iff₀ (mul_pos Real.pi_pos (sq_pos_of_pos hs.1))).mp hratio
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let η : ℝ := min (1 / 4) (ε / 20)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_lt : η < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hη_le_quarter : η ≤ 1 / 4 := min_le_left _ _
  have hη_coeff : (1 + η ^ 2) * (1 + 4 * η + η ^ 2) ≤ 1 + ε / 2 := by
    have hη_eps : η ≤ ε / 20 := min_le_right _ _
    have hη_sq_le : η ^ 2 ≤ η := by nlinarith
    have h1 : (1 + η ^ 2) * (1 + 4 * η + η ^ 2) ≤ 1 + 10 * η := by nlinarith
    linarith
  have hstep : ∀ δ > 0, ∃ r ∈ Ioo (0 : ℝ) δ,
      (surfaceVarifoldMass V_c).real (ball q r) / (Real.pi * r ^ 2) ≤ 1 + ε := by
    intro δ hδ
    let δ' : ℝ := min δ ρ_max
    have hδ'_pos : 0 < δ' := lt_min hδ hρ_max_pos
    obtain ⟨r, ⟨hr_pos, hr_lt⟩, hcov_all⟩ := hDyadic η ⟨hη_pos, hη_lt⟩ δ' hδ'_pos
    have hr_r0 : r < r₀ := hr_lt.trans_le (min_le_left _ _)
    have hr_δ : r < δ := hr_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hr_ρ : r < ρ_max := hr_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨r, ⟨hr_pos, hr_δ⟩, ?_⟩
    have hAnn : ∀ m : ℕ,
        let ρ := (1 / 2 : ℝ) ^ m * r
        surfaceVarifoldMass V_c (ball q ρ \ ball q (ρ / 2)) ≤
          ENNReal.ofReal
            ((1 + η ^ 2) * (Real.pi * ((3 / 4 : ℝ) * (1 + 4 * η + η ^ 2) * ρ ^ 2))) := by
      intro m ρ
      have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
      have hρ_le_r : ρ ≤ r := by
        dsimp [ρ]
        have h1 : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith
      obtain ⟨L, hL, ν, hν_orth, hν_norm, Ω, u, hΩ_sub, hu_lip, hcov⟩ := hcov_all m
      have hmeas_ann : MeasurableSet (ball q ρ \ ball q (ρ / 2)) :=
        isOpen_ball.measurableSet.diff isOpen_ball.measurableSet
      have hres : surfaceVarifoldMass V_c (ball q ρ \ ball q (ρ / 2)) =
          (surfaceVarifoldMass V_c).restrict (ball q r₀) (ball q ρ \ ball q (ρ / 2)) := by
        rw [Measure.restrict_apply hmeas_ann,
          inter_eq_self_of_subset_left
            (sdiff_subset.trans (ball_subset_ball (hρ_le_r.trans hr_r0.le)))]
      rw [hres, hArea, Measure.restrict_apply hmeas_ann]
      have hsub : (ball q ρ \ ball q (ρ / 2)) ∩
            ((surfaceVarifoldMass V_c).support ∩ ball q r₀) ⊆
          (fun x : L ↦ q + (x : E) + u x • ν) '' Ω := by
        intro x ⟨hx1, hx2, _⟩
        exact hcov ⟨hx2, hx1⟩
      have h_in_nn : 0 ≤ (1 - η) * (ρ / 2) := mul_nonneg (by linarith) (by positivity)
      have h_in_le : (1 - η) * (ρ / 2) ≤ (1 + η) * ρ := by nlinarith
      refine (measure_mono hsub).trans ?_
      refine (euclideanHausdorffArea_graph_annulus_le L hL hν_orth hν_norm q h_in_nn h_in_le
        hη_pos.le hΩ_sub hu_lip).trans ?_
      apply ENNReal.ofReal_le_ofReal
      have hdiff_le : ((1 + η) * ρ) ^ 2 - ((1 - η) * (ρ / 2)) ^ 2 ≤
          (3 / 4 : ℝ) * (1 + 4 * η + η ^ 2) * ρ ^ 2 := by
        nlinarith [sq_nonneg ρ, sq_nonneg η]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiff_le Real.pi_pos.le) (by positivity)
    have hpow_zero : Tendsto (fun N : ℕ ↦ (1 / 4 : ℝ) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hN_ev : ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧ C₀ * (1 / 4 : ℝ) ^ N ≤ ε / 2 := by
      have ht : Tendsto (fun N : ℕ ↦ C₀ * (1 / 4 : ℝ) ^ N) atTop (𝓝 0) := by
        simpa using hpow_zero.const_mul C₀
      exact (eventually_ge_atTop 1).and (ht.eventually (Iic_mem_nhds (half_pos hε)))
    obtain ⟨N, _hN_ge, hN_le⟩ := hN_ev.exists
    have hinner_mem : (1 / 2 : ℝ) ^ N * r ∈ Ioo (0 : ℝ) ρ_max := by
      refine ⟨by positivity, ?_⟩
      have hpow_lt : (1 / 2 : ℝ) ^ N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
    have hinner : (surfaceVarifoldMass V_c).real (ball q ((1 / 2 : ℝ) ^ N * r)) ≤
        (ε / 2) * (Real.pi * r ^ 2) := by
      calc (surfaceVarifoldMass V_c).real (ball q ((1 / 2 : ℝ) ^ N * r))
          ≤ C₀ * (Real.pi * ((1 / 2 : ℝ) ^ N * r) ^ 2) := hinner_bound _ hinner_mem
        _ = C₀ * (1 / 4 : ℝ) ^ N * (Real.pi * r ^ 2) := by
            rw [mul_pow, ← pow_mul, mul_comm N 2, pow_mul]
            norm_num; ring
        _ ≤ (ε / 2) * (Real.pi * r ^ 2) :=
            mul_le_mul_of_nonneg_right hN_le (by positivity)
    have houter_sum_real :
        (surfaceVarifoldMass V_c).real
          (⋃ m ∈ Finset.range N,
            (ball q ((1 / 2 : ℝ) ^ m * r) \ ball q ((1 / 2 : ℝ) ^ m * r / 2))) ≤
        (1 + ε / 2) * (Real.pi * r ^ 2) := by
      let c : ℝ := (1 + η ^ 2) * ((3 / 4 : ℝ) * (1 + 4 * η + η ^ 2)) * (Real.pi * r ^ 2)
      have hc_nn : 0 ≤ c := by positivity
      have h_each_real : ∀ m : ℕ,
          (surfaceVarifoldMass V_c).real
            (ball q ((1 / 2 : ℝ) ^ m * r) \ ball q ((1 / 2 : ℝ) ^ m * r / 2)) ≤
          c * (1 / 4 : ℝ) ^ m := by
        intro m
        have h_enn := hAnn m
        have h_nn : 0 ≤ (1 + η ^ 2) *
            (Real.pi * ((3 / 4 : ℝ) * (1 + 4 * η + η ^ 2) * ((1 / 2 : ℝ) ^ m * r) ^ 2)) := by
          positivity
        have h_to := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_enn
        rw [ENNReal.toReal_ofReal h_nn] at h_to
        refine h_to.trans_eq ?_
        dsimp [c]
        rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul]
        norm_num; ring
      have h_union_le :
          surfaceVarifoldMass V_c
            (⋃ m ∈ Finset.range N,
              (ball q ((1 / 2 : ℝ) ^ m * r) \ ball q ((1 / 2 : ℝ) ^ m * r / 2))) ≤
          ∑ m ∈ Finset.range N,
            surfaceVarifoldMass V_c
              (ball q ((1 / 2 : ℝ) ^ m * r) \ ball q ((1 / 2 : ℝ) ^ m * r / 2)) :=
        measure_biUnion_finset_le _ _
      have h_fin_each : ∀ m ∈ Finset.range N,
          surfaceVarifoldMass V_c
            (ball q ((1 / 2 : ℝ) ^ m * r) \ ball q ((1 / 2 : ℝ) ^ m * r / 2)) ≠ ⊤ := fun m _ ↦
        ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono sdiff_subset)
      have h_fin_sum : ∑ m ∈ Finset.range N,
          surfaceVarifoldMass V_c
            (ball q ((1 / 2 : ℝ) ^ m * r) \ ball q ((1 / 2 : ℝ) ^ m * r / 2)) ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr h_fin_each
      calc (surfaceVarifoldMass V_c).real
            (⋃ m ∈ Finset.range N,
              (ball q ((1 / 2 : ℝ) ^ m * r) \ ball q ((1 / 2 : ℝ) ^ m * r / 2)))
          ≤ (∑ m ∈ Finset.range N,
              surfaceVarifoldMass V_c
                (ball q ((1 / 2 : ℝ) ^ m * r) \ ball q ((1 / 2 : ℝ) ^ m * r / 2))).toReal :=
              ENNReal.toReal_mono h_fin_sum h_union_le
        _ = ∑ m ∈ Finset.range N,
              (surfaceVarifoldMass V_c).real
                (ball q ((1 / 2 : ℝ) ^ m * r) \ ball q ((1 / 2 : ℝ) ^ m * r / 2)) :=
              ENNReal.toReal_sum h_fin_each
        _ ≤ ∑ m ∈ Finset.range N, c * (1 / 4 : ℝ) ^ m :=
              Finset.sum_le_sum fun m _ ↦ h_each_real m
        _ = c * ∑ m ∈ Finset.range N, (1 / 4 : ℝ) ^ m := (Finset.mul_sum _ _ _).symm
        _ ≤ c * (4 / 3) := mul_le_mul_of_nonneg_left (sum_quarter_pow_le N) hc_nn
        _ = (1 + η ^ 2) * (1 + 4 * η + η ^ 2) * (Real.pi * r ^ 2) := by dsimp [c]; ring
        _ ≤ (1 + ε / 2) * (Real.pi * r ^ 2) :=
              mul_le_mul_of_nonneg_right hη_coeff (by positivity)
    have hcov := ball_subset_inner_union_dyadic_annuli (q := q) (r := r) N
    have hfin_in : surfaceVarifoldMass V_c (ball q ((1 / 2 : ℝ) ^ N * r)) ≠ ⊤ :=
      measure_ball_lt_top.ne
    have hfin_out : surfaceVarifoldMass V_c
        (⋃ m ∈ Finset.range N,
          (ball q ((1 / 2 : ℝ) ^ m * r) \ ball q ((1 / 2 : ℝ) ^ m * r / 2))) ≠ ⊤ := by
      refine ne_top_of_le_ne_top (measure_ball_lt_top (x := q) (r := r)).ne (measure_mono ?_)
      refine iUnion₂_subset fun m _ ↦ sdiff_subset.trans (ball_subset_ball ?_)
      have h1 : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
    have hfin_U := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfin_in, hfin_out⟩)
      (measure_union_le _ _)
    have htot : (surfaceVarifoldMass V_c).real (ball q r) ≤
        (surfaceVarifoldMass V_c).real (ball q ((1 / 2 : ℝ) ^ N * r)) +
        (surfaceVarifoldMass V_c).real
          (⋃ m ∈ Finset.range N,
            (ball q ((1 / 2 : ℝ) ^ m * r) \ ball q ((1 / 2 : ℝ) ^ m * r / 2))) :=
      (measureReal_mono hcov hfin_U).trans (measureReal_union_le _ _)
    have hbound : (surfaceVarifoldMass V_c).real (ball q r) ≤ (1 + ε) * (Real.pi * r ^ 2) := by
      linarith
    exact (div_le_iff₀ (mul_pos Real.pi_pos (sq_pos_of_pos hr_pos))).mpr hbound
  by_contra hgt
  push Not at hgt
  have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, 1 + ε <
      (surfaceVarifoldMass V_c).real (ball q r) / (Real.pi * r ^ 2) :=
    hθ.eventually (lt_mem_nhds hgt)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hev
  obtain ⟨r, ⟨hr_pos, hr_lt⟩, hle⟩ := hstep δ hδ_pos
  have hr_mem : r ∈ ball (0 : ℝ) δ ∩ Ioi 0 := by
    refine ⟨?_, hr_pos⟩
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr_pos]
    exact hr_lt
  have hlt_r : 1 + ε < (surfaceVarifoldMass V_c).real (ball q r) / (Real.pi * r ^ 2) :=
    hδ_sub hr_mem
  linarith

/-- Combined with `1 ≤ θ_c`, `HasDyadicSingleGraphAnnuli` gives exact unit
density `θ_c = 1` at `q`. -/
public theorem theta_eq_one_of_dyadic_plane_annuli
    {V_c : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts V_c]
    {q : E} {r₀ θ_c : ℝ} (hr₀ : 0 < r₀)
    (hShrink : IsWeakStaticSurfaceShrinkerOn V_c (ball q r₀))
    (hArea : (surfaceVarifoldMass V_c).restrict (ball q r₀) =
      (μHE[2] : Measure E).restrict ((surfaceVarifoldMass V_c).support ∩ ball q r₀))
    (hθ : Tendsto (fun r ↦ (surfaceVarifoldMass V_c).real (ball q r) / (Real.pi * r ^ 2))
      (𝓝[>] 0) (𝓝 θ_c))
    (hge : 1 ≤ θ_c)
    (hDyadic : HasDyadicSingleGraphAnnuli V_c q r₀) :
    θ_c = 1 :=
  le_antisymm (theta_le_one_of_dyadic_plane_annuli hr₀ hShrink hArea hθ hDyadic) hge

end DyadicAnnulusArea

section RadialFlatnessAndOverlap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- If `z ≠ q` lies within distance `η * ‖z - q‖` of a 2-plane `P_L` and the
tangent plane `T_z` satisfies `‖T_z.val - P_L.val‖ ≤ η` with `2 * η < 1`, then
the radial projection `T_z.val (z - q)` is nonzero. -/
public theorem radial_proj_ne_zero_of_flat_plane_and_tilt
    {q z : E} (hne : z ≠ q) (P_L T_z : SurfacePlane E) {η : ℝ}
    (hflat : ‖(z - q) - P_L.val (z - q)‖ ≤ η * ‖z - q‖)
    (htilt : ‖T_z.val - P_L.val‖ ≤ η) (hη : 2 * η < 1) :
    T_z.val (z - q) ≠ 0 := by
  intro hzero
  have hpos : 0 < ‖z - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have h1 : ‖P_L.val (z - q)‖ ≤ η * ‖z - q‖ := by
    calc ‖P_L.val (z - q)‖
        = ‖(T_z.val - P_L.val) (z - q)‖ := by
            simp only [sub_apply, hzero, zero_sub, norm_neg]
      _ ≤ ‖T_z.val - P_L.val‖ * ‖z - q‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ η * ‖z - q‖ := mul_le_mul_of_nonneg_right htilt hpos.le
  have htri : ‖z - q‖ ≤ ‖(z - q) - P_L.val (z - q)‖ + ‖P_L.val (z - q)‖ := by
    simpa only [sub_add_cancel] using norm_add_le ((z - q) - P_L.val (z - q)) (P_L.val (z - q))
  nlinarith

omit [FiniteDimensional ℝ E] in
/-- For a flat `η`-Lipschitz height function `u` along a unit ray `t ↦ t • ω`
on `[a, b]` (`0 < a`) with `|u (t • ω)| ≤ c * a` and `c * η < 1`, the squared
graph radius `t ↦ t^2 + (u (t • ω))^2` is strictly increasing on `[a, b]`. -/
public theorem radial_norm_sq_strictMonoOn_ray
    {L : Submodule ℝ E} {u : L → ℝ} {ω : L} (hω : ‖ω‖ = 1)
    {a b c η : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hη : 0 ≤ η) (hcη : c * η < 1)
    (hLip : LipschitzOnWith (Real.toNNReal η) u ((fun t : ℝ ↦ t • ω) '' Icc a b))
    (hbd : ∀ t ∈ Icc a b, |u (t • ω)| ≤ c * a) :
    StrictMonoOn (fun t : ℝ ↦ t ^ 2 + (u (t • ω)) ^ 2) (Icc a b) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have ht1_pos : 0 < t₁ := lt_of_lt_of_le ha ht₁.1
  have hu_diff : |u (t₂ • ω) - u (t₁ • ω)| ≤ η * (t₂ - t₁) := by
    have hd := hLip.dist_le_mul (t₂ • ω) ⟨t₂, ht₂, rfl⟩ (t₁ • ω) ⟨t₁, ht₁, rfl⟩
    rw [Real.dist_eq, dist_eq_norm, ← sub_smul, norm_smul, hω, mul_one,
      Real.norm_of_nonneg (sub_nonneg.mpr hlt.le), Real.coe_toNNReal η hη] at hd
    exact hd
  have hu_sum : |u (t₂ • ω) + u (t₁ • ω)| ≤ 2 * c * a := by
    calc |u (t₂ • ω) + u (t₁ • ω)|
        ≤ |u (t₂ • ω)| + |u (t₁ • ω)| := abs_add_le _ _
      _ ≤ c * a + c * a := add_le_add (hbd t₂ ht₂) (hbd t₁ ht₁)
      _ = 2 * c * a := by ring
  have hsq_diff : |(u (t₂ • ω)) ^ 2 - (u (t₁ • ω)) ^ 2| ≤ 2 * c * η * a * (t₂ - t₁) := by
    have heq : (u (t₂ • ω)) ^ 2 - (u (t₁ • ω)) ^ 2 =
        (u (t₂ • ω) + u (t₁ • ω)) * (u (t₂ • ω) - u (t₁ • ω)) := by ring
    rw [heq, abs_mul]
    calc |u (t₂ • ω) + u (t₁ • ω)| * |u (t₂ • ω) - u (t₁ • ω)|
        ≤ (2 * c * a) * (η * (t₂ - t₁)) :=
            mul_le_mul hu_sum hu_diff (abs_nonneg _) (by positivity)
      _ = 2 * c * η * a * (t₂ - t₁) := by ring
  have hsq_base : 2 * a * (t₂ - t₁) < t₂ ^ 2 - t₁ ^ 2 := by
    have : t₂ ^ 2 - t₁ ^ 2 = (t₂ + t₁) * (t₂ - t₁) := by ring
    rw [this]
    have hsum : 2 * a < t₂ + t₁ := by linarith [ht₁.1, ht₂.1]
    exact mul_lt_mul_of_pos_right hsum (sub_pos.mpr hlt)
  have hlow : -(2 * c * η * a * (t₂ - t₁)) ≤ (u (t₂ • ω)) ^ 2 - (u (t₁ • ω)) ^ 2 :=
    neg_le_of_abs_le hsq_diff
  have hcmp : 2 * c * η * a * (t₂ - t₁) < 2 * a * (t₂ - t₁) := by
    have : 0 < a * (t₂ - t₁) := mul_pos ha (sub_pos.mpr hlt)
    nlinarith
  linarith

/-- **Overlapping-annulus connectedness propagation (zero ODEs, zero Morse flow)**:
Let `C` be a preconnected set covered by open subsets `S_m` (`m : ℕ`) with
overlaps `O_m = S_m ∩ S_{m+1}` such that `S_m` and `S_k` are disjoint when
`|m - k| ≥ 2` (as holds for dyadic shells `ρ_m / 2 < ‖z - q‖ < 2 * ρ_m`).
If every connected component of `S_m` meets `O_m` in a nonempty connected set
and every connected component of `S_{m+1}` meets `O_m` in a nonempty connected
set, then **every shell `S_m` is preconnected**. -/
public theorem isPreconnected_shells_of_overlapping_annuli
    {X : Type*} [TopologicalSpace X]
    {C : Set X} (hC : IsPreconnected C)
    (S : ℕ → Set X)
    (hS_cover : C = ⋃ m : ℕ, S m)
    (hS_far : ∀ m k, m + 2 ≤ k → Disjoint (S m) (S k))
    (hS_loc : ∀ m, ∀ x ∈ S m, IsOpen (connectedComponentIn (S m) x))
    (hOv_left : ∀ m, ∀ x ∈ S m,
      (connectedComponentIn (S m) x ∩ (S m ∩ S (m + 1))).Nonempty ∧
      IsPreconnected (connectedComponentIn (S m) x ∩ (S m ∩ S (m + 1))))
    (hOv_right : ∀ m, ∀ y ∈ S (m + 1),
      (connectedComponentIn (S (m + 1)) y ∩ (S m ∩ S (m + 1))).Nonempty ∧
      IsPreconnected (connectedComponentIn (S (m + 1)) y ∩ (S m ∩ S (m + 1)))) :
    ∀ m : ℕ, IsPreconnected (S m) := by
  have hcomp_step : ∀ m x y, x ∈ S m → y ∈ S (m + 1) →
      (connectedComponentIn (S m) x ∩ connectedComponentIn (S (m + 1)) y).Nonempty →
      connectedComponentIn (S m) x ∩ (S m ∩ S (m + 1)) =
        connectedComponentIn (S (m + 1)) y ∩ (S m ∩ S (m + 1)) := by
    intro m x y hx hy ⟨z, hzx, hzy⟩
    have hzS : z ∈ S m ∩ S (m + 1) :=
      ⟨connectedComponentIn_subset _ _ hzx, connectedComponentIn_subset _ _ hzy⟩
    have hx_eq : connectedComponentIn (S m) x = connectedComponentIn (S m) z :=
      connectedComponentIn_eq hzx
    have hy_eq : connectedComponentIn (S (m + 1)) y = connectedComponentIn (S (m + 1)) z :=
      connectedComponentIn_eq hzy
    ext w
    constructor
    · intro ⟨hwx, hwOv⟩
      refine ⟨?_, hwOv⟩
      rw [hy_eq]
      exact (hOv_left m x hx).2.subset_connectedComponentIn ⟨hzx, hzS⟩ (fun _ h ↦ h.2.2)
        ⟨hwx, hwOv⟩
    · intro ⟨hwy, hwOv⟩
      refine ⟨?_, hwOv⟩
      rw [hx_eq]
      exact (hOv_right m y hy).2.subset_connectedComponentIn ⟨hzy, hzS⟩ (fun _ h ↦ h.2.1)
        ⟨hwy, hwOv⟩
  let IsComp (m : ℕ) (A : Set X) : Prop := ∃ x ∈ S m, A = connectedComponentIn (S m) x
  have hex_up : ∀ m A, IsComp m A → ∃ B, IsComp (m + 1) B ∧
      A ∩ (S m ∩ S (m + 1)) = B ∩ (S m ∩ S (m + 1)) := by
    rintro m A ⟨x, hx, rfl⟩
    obtain ⟨z, hzx, _, hzS1⟩ := (hOv_left m x hx).1
    exact ⟨connectedComponentIn (S (m + 1)) z, ⟨z, hzS1, rfl⟩,
      hcomp_step m x z hx hzS1 ⟨z, hzx, mem_connectedComponentIn hzS1⟩⟩
  have hex_dn : ∀ m B, IsComp (m + 1) B → ∃ A, IsComp m A ∧
      A ∩ (S m ∩ S (m + 1)) = B ∩ (S m ∩ S (m + 1)) := by
    rintro m B ⟨y, hy, rfl⟩
    obtain ⟨z, hzy, hzS0, _⟩ := (hOv_right m y hy).1
    exact ⟨connectedComponentIn (S m) z, ⟨z, hzS0, rfl⟩,
      hcomp_step m z y hzS0 hy ⟨z, mem_connectedComponentIn hzS0, hzy⟩⟩
  intro m₀
  by_contra hnot
  have hne_S : (S m₀).Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty] at he
    exact hnot (he ▸ isPreconnected_empty)
  obtain ⟨x₀, hx₀⟩ := hne_S
  -- Build coherent component sequence `K : ℕ → Set X` with ZERO dependent casts!
  classical
  let stepUp (m : ℕ) (A : Set X) : Set X :=
    if h : IsComp m A then (hex_up m A h).choose else ∅
  let stepDn (m : ℕ) (B : Set X) : Set X :=
    if h : IsComp (m + 1) B then (hex_dn m B h).choose else ∅
  let upSeq : ℕ → Set X := fun k ↦ Nat.rec (connectedComponentIn (S m₀) x₀)
    (fun k A ↦ stepUp (m₀ + k) A) k
  let dnSeq : ℕ → Set X := fun k ↦ Nat.rec (connectedComponentIn (S m₀) x₀)
    (fun k B ↦ stepDn (m₀ - (k + 1)) B) k
  have hup_zero : upSeq 0 = connectedComponentIn (S m₀) x₀ := rfl
  have hdn_zero : dnSeq 0 = connectedComponentIn (S m₀) x₀ := rfl
  have hup_succ : ∀ k, upSeq (k + 1) = stepUp (m₀ + k) (upSeq k) := fun _ ↦ rfl
  have hdn_succ : ∀ k, dnSeq (k + 1) = stepDn (m₀ - (k + 1)) (dnSeq k) := fun _ ↦ rfl
  have hup_comp : ∀ k : ℕ, IsComp (m₀ + k) (upSeq k) := by
    intro k
    induction k with
    | zero => exact ⟨x₀, hx₀, rfl⟩
    | succ k ih =>
      rw [hup_succ]
      simp only [stepUp, ih, ↓reduceDIte]
      simpa only [Nat.add_assoc] using (hex_up (m₀ + k) (upSeq k) ih).choose_spec.1
  have hup_ov : ∀ k : ℕ,
      upSeq k ∩ (S (m₀ + k) ∩ S (m₀ + k + 1)) =
        upSeq (k + 1) ∩ (S (m₀ + k) ∩ S (m₀ + k + 1)) := by
    intro k
    have ih := hup_comp k
    rw [hup_succ]
    simp only [stepUp, ih, ↓reduceDIte]
    exact (hex_up (m₀ + k) (upSeq k) ih).choose_spec.2
  have hdn_comp : ∀ k : ℕ, k ≤ m₀ → IsComp (m₀ - k) (dnSeq k) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨x₀, hx₀, rfl⟩
    | succ k ih =>
      intro hk
      have hih : IsComp ((m₀ - (k + 1)) + 1) (dnSeq k) := by
        have heq : (m₀ - (k + 1)) + 1 = m₀ - k := by omega
        rw [heq]; exact ih (by omega)
      rw [hdn_succ]
      simp only [stepDn, hih, ↓reduceDIte]
      exact (hex_dn (m₀ - (k + 1)) (dnSeq k) hih).choose_spec.1
  have hdn_ov : ∀ k : ℕ, k < m₀ →
      dnSeq (k + 1) ∩ (S (m₀ - (k + 1)) ∩ S (m₀ - (k + 1) + 1)) =
        dnSeq k ∩ (S (m₀ - (k + 1)) ∩ S (m₀ - (k + 1) + 1)) := by
    intro k hk
    have hih : IsComp ((m₀ - (k + 1)) + 1) (dnSeq k) := by
      have heq : (m₀ - (k + 1)) + 1 = m₀ - k := by omega
      rw [heq]; exact hdn_comp k (by omega)
    rw [hdn_succ]
    simp only [stepDn, hih, ↓reduceDIte]
    exact (hex_dn (m₀ - (k + 1)) (dnSeq k) hih).choose_spec.2
  let K : ℕ → Set X := fun m ↦ if m₀ ≤ m then upSeq (m - m₀) else dnSeq (m₀ - m)
  have hK_m0 : K m₀ = connectedComponentIn (S m₀) x₀ := by simp [K, hup_zero]
  have hK_comp : ∀ m : ℕ, IsComp m (K m) := by
    intro m
    by_cases hle : m₀ ≤ m
    · simp only [K, hle, ↓reduceIte]
      have heq : m₀ + (m - m₀) = m := by omega
      have := hup_comp (m - m₀)
      rwa [heq] at this
    · simp only [K, hle, ↓reduceIte]
      have heq : m₀ - (m₀ - m) = m := by omega
      have := hdn_comp (m₀ - m) (by omega)
      rwa [heq] at this
  have hK_ov : ∀ m : ℕ, K m ∩ (S m ∩ S (m + 1)) = K (m + 1) ∩ (S m ∩ S (m + 1)) := by
    intro m
    by_cases hle : m₀ ≤ m
    · have hle1 : m₀ ≤ m + 1 := by omega
      simp only [K, hle, hle1, ↓reduceIte]
      have hsub1 : m + 1 - m₀ = m - m₀ + 1 := by omega
      have heq : m₀ + (m - m₀) = m := by omega
      rw [hsub1]
      have := hup_ov (m - m₀)
      rwa [heq] at this
    · have hlt : m < m₀ := Nat.lt_of_not_ge hle
      by_cases hlast : m + 1 = m₀
      · have hle1 : m₀ ≤ m + 1 := by omega
        simp only [K, hle, hle1, ↓reduceIte]
        have hsub1 : m + 1 - m₀ = 0 := by omega
        have hsub0 : m₀ - m = 1 := by omega
        rw [hsub1, hsub0]
        have := hdn_ov 0 (by omega)
        have heq0 : m₀ - (0 + 1) = m := by omega
        rw [heq0] at this
        simpa [hup_zero, hdn_zero] using this
      · have hle1 : ¬ (m₀ ≤ m + 1) := by omega
        simp only [K, hle, hle1, ↓reduceIte]
        have hsub0 : m₀ - m = (m₀ - (m + 1)) + 1 := by omega
        rw [hsub0]
        have := hdn_ov (m₀ - (m + 1)) (by omega)
        have heq0 : m₀ - (m₀ - (m + 1) + 1) = m := by omega
        rwa [heq0] at this
  let U : Set X := ⋃ m : ℕ, K m
  let V : Set X := ⋃ m : ℕ, (S m \ K m)
  have hU_open : IsOpen U := isOpen_iUnion fun m ↦ by
    obtain ⟨x, hx, hKm⟩ := hK_comp m
    rw [hKm]
    exact hS_loc m x hx
  have hV_open : IsOpen V := isOpen_iUnion fun m ↦ by
    obtain ⟨x, hx, hKm⟩ := hK_comp m
    rw [hKm]
    have hcl_K : ∀ y ∈ S m, y ∉ connectedComponentIn (S m) x →
        connectedComponentIn (S m) y ⊆ S m \ connectedComponentIn (S m) x := by
      intro y hy hynot z hz
      refine ⟨connectedComponentIn_subset _ _ hz, fun hzx ↦ hynot ?_⟩
      have hcy : connectedComponentIn (S m) y = connectedComponentIn (S m) z :=
        connectedComponentIn_eq hz
      have hcx : connectedComponentIn (S m) x = connectedComponentIn (S m) z :=
        connectedComponentIn_eq hzx
      rw [hcx, ← hcy]
      exact mem_connectedComponentIn hy
    rw [isOpen_iff_mem_nhds]
    intro y ⟨hyS, hynot⟩
    exact Filter.mem_of_superset ((hS_loc m y hyS).mem_nhds (mem_connectedComponentIn hyS))
      (hcl_K y hyS hynot)
  have hUV_cover : C ⊆ U ∪ V := by
    intro z hz
    rw [hS_cover] at hz
    obtain ⟨m, hzm⟩ := mem_iUnion.mp hz
    by_cases hzK : z ∈ K m
    · exact Or.inl (mem_iUnion.mpr ⟨m, hzK⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨m, hzm, hzK⟩)
  have hUV_disj : Disjoint U V := by
    refine Set.disjoint_left.mpr fun z hzU hzV ↦ ?_
    obtain ⟨m, hzmK⟩ := mem_iUnion.mp hzU
    obtain ⟨k, hzkS, hzk_not⟩ := mem_iUnion.mp hzV
    have hzmS : z ∈ S m := by
      obtain ⟨x, _, hKm⟩ := hK_comp m
      exact connectedComponentIn_subset _ _ (hKm ▸ hzmK)
    rcases lt_trichotomy m k with hlt | rfl | hgt
    · by_cases heq : k = m + 1
      · subst heq
        have : z ∈ K (m + 1) ∩ (S m ∩ S (m + 1)) := by
          rw [← hK_ov m]; exact ⟨hzmK, hzmS, hzkS⟩
        exact hzk_not this.1
      · exact Set.disjoint_left.mp (hS_far m k (by omega)) hzmS hzkS
    · exact hzk_not hzmK
    · by_cases heq : m = k + 1
      · subst heq
        have : z ∈ K k ∩ (S k ∩ S (k + 1)) := by
          rw [hK_ov k]; exact ⟨hzmK, hzkS, hzmS⟩
        exact hzk_not this.1
      · exact Set.disjoint_left.mp (hS_far k m (by omega)) hzkS hzmS
  have hx₀_U : (C ∩ U).Nonempty :=
    ⟨x₀, hS_cover ▸ mem_iUnion.mpr ⟨m₀, hx₀⟩,
      mem_iUnion.mpr ⟨m₀, hK_m0.symm ▸ mem_connectedComponentIn hx₀⟩⟩
  have hU_sub : C ⊆ U :=
    hC.subset_left_of_subset_union hU_open hV_open hUV_disj hUV_cover hx₀_U
  have hS_sub_K : S m₀ ⊆ K m₀ := by
    intro y hy
    have hyU : y ∈ U := hU_sub (hS_cover ▸ mem_iUnion.mpr ⟨m₀, hy⟩)
    obtain ⟨m, hymK⟩ := mem_iUnion.mp hyU
    have hymS : y ∈ S m := by
      obtain ⟨x, _, hKm⟩ := hK_comp m
      exact connectedComponentIn_subset _ _ (hKm ▸ hymK)
    rcases lt_trichotomy m m₀ with hlt | heq_m | hgt
    · by_cases heq : m₀ = m + 1
      · subst heq
        have : y ∈ K (m + 1) ∩ (S m ∩ S (m + 1)) := by
          rw [← hK_ov m]; exact ⟨hymK, hymS, hy⟩
        exact this.1
      · exact False.elim (Set.disjoint_left.mp (hS_far m m₀ (by omega)) hymS hy)
    · exact heq_m ▸ hymK
    · by_cases heq : m = m₀ + 1
      · subst heq
        have : y ∈ K m₀ ∩ (S m₀ ∩ S (m₀ + 1)) := by
          rw [hK_ov m₀]; exact ⟨hymK, hy, hymS⟩
        exact this.1
      · exact False.elim (Set.disjoint_left.mp (hS_far m₀ m (by omega)) hy hymS)
  rw [hK_m0] at hS_sub_K
  have hEq : connectedComponentIn (S m₀) x₀ = S m₀ :=
    le_antisymm (connectedComponentIn_subset _ _) hS_sub_K
  exact hnot (hEq ▸ isPreconnected_connectedComponentIn)

end RadialFlatnessAndOverlap

section DistinctPlanesContradiction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- **Transverse-plane embedded contradiction (Ilmanen 1995, Theorem 2, Step 2)**:
In a 3-dimensional real inner product space, two distinct 2-planes `L₁ ≠ L₂`
with nonzero normals `ν₁ ∈ L₁ᗮ`, `ν₂ ∈ L₂ᗮ` meeting at `x₀ ∈ L₁ ∩ L₂` cannot
both be approximated in volume inside `ball x₀ ρ` by disjoint connected
embedded disk frontiers of a single sequence of embeddings `η k : M → E`. -/
public theorem false_of_distinct_planes_embedded_disk_limits
    {M ι : Type*} [TopologicalSpace M] {l : Filter ι} [l.NeBot]
    (hdim : Module.finrank ℝ E = 3)
    {L₁ L₂ : Submodule ℝ E} (hL₁ : Module.finrank ℝ L₁ = 2) (hL₂ : Module.finrank ℝ L₂ = 2)
    (hne : L₁ ≠ L₂)
    {ν₁ ν₂ : E} (hν₁_orth : ν₁ ∈ L₁ᗮ) (hν₂_orth : ν₂ ∈ L₂ᗮ)
    (hν₁_ne : ν₁ ≠ 0) (hν₂_ne : ν₂ ≠ 0)
    {x₀ : E} (hx₁ : x₀ ∈ L₁) (hx₂ : x₀ ∈ L₂)
    {ρ : ℝ} (hρ : 0 < ρ)
    {η : ι → M → E} {a b : ι → Set M} {P Q : ι → Set E}
    (hdisks : ∀ᶠ k in l, Continuous (η k) ∧ Injective (η k) ∧
      IsConnected (a k) ∧ IsConnected (b k) ∧ Disjoint (a k) (b k) ∧
      η k '' a k = ball x₀ ρ ∩ frontier (P k) ∧
      η k '' b k = ball x₀ ρ ∩ frontier (Q k))
    (hP : Tendsto (fun k ↦ (volume : Measure E)
      (ball x₀ ρ ∩ symmDiff {z : E | ⟪z, ν₁⟫_ℝ < 0} (P k))) l (𝓝 0))
    (hQ : Tendsto (fun k ↦ (volume : Measure E)
      (ball x₀ ρ ∩ symmDiff {z : E | ⟪z, ν₂⟫_ℝ < 0} (Q k))) l (𝓝 0)) :
    False := by
  obtain ⟨b₁, b₂, hnull⟩ := exists_null_sheetSide_inter_of_embedded_disk_limits
    (volume : Measure E) (convex_ball x₀ ρ).isPreconnected hdisks hP hQ
  have hpos := volume_pos_sheetSide_inter_of_distinct_planes
    hdim hL₁ hL₂ hne hν₁_orth hν₂_orth hν₁_ne hν₂_ne hx₁ hx₂ hρ b₁ b₂
  exact hpos.ne' hnull

end DistinctPlanesContradiction

end LeanGeometry.Ilmanen1995
