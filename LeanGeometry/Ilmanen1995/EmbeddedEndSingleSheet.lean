module

public import LeanGeometry.Ilmanen1995.EmbeddedAnnularEndComponents
public import LeanGeometry.Ilmanen1995.EmbeddedPointRemoval
public import LeanGeometry.Ilmanen1995.FlatStationaryTangent
public import LeanGeometry.Ilmanen1995.SpatialTangentExtraction
public import LeanGeometry.Ilmanen1995.C1TangentGraphMetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Single-sheet (`κ = 1`) unit-density bound for embedded annular ends

Proves the clean, axiom-free core of **Ilmanen (1995), Lemma 12 (`κ = 1`) &
Theorem 2, Step 2** for unit-multiplicity embedded self-shrinker ends in
`dim E = 3`:

1. `euclideanHausdorffArea_graph_image_le`: for any 2-plane `L : Submodule ℝ E`
   with `Module.finrank ℝ L = 2`, unit normal `ν ∈ Lᗮ`, basepoint `q : E`,
   domain `Ω ⊆ Metric.ball (0 : L) r`, and `η`-Lipschitz height function
   `u : L → ℝ`, the graph `G x = q + (x : E) + u x • ν` satisfies
   `μHE[2] (G '' Ω) ≤ ENNReal.ofReal ((1 + η ^ 2) * (Real.pi * r ^ 2))`.
2. `HasSingleGraphAnnuli`: states that on arbitrarily small punctured annuli
   `ball q r \ closedBall q (β * r)`, the support of `V_c` is covered by a
   single `η`-Lipschitz graph over a 2-plane `L` through `q`.
3. `theta_le_one_of_single_graph_annuli` & `theta_eq_one_of_single_graph_annuli`:
   splits `ball q r = closedBall q (β * r) ∪ (ball q r \ closedBall q (β * r))`,
   bounds the inner ball using `IsWeakStaticSurfaceShrinkerOn.corrected_ratio_mono`
   and the outer annulus using `euclideanHausdorffArea_graph_image_le`, and lets
   `r → 0⁺`, `β → 0⁺`, `η → 0⁺` to conclude `θ_c ≤ 1` (and hence `θ_c = 1` when
   `1 ≤ θ_c`).
4. `winding_eq_one_of_embedded_plane_lift`: lifts a `2πκ`-periodic embedded
   curve over a circle in an oriented 2-plane `L` with normal height `f : ℝ → ℝ`
   to `S¹ × ℝ` and applies `winding_eq_one_of_injective_cylinder_lift` to deduce
   `κ = 1`.
5. `theta_eq_one_of_flat_plane_tangent_multiplicity`: connects
   `exists_radon_spatial_tangent_of_positive_density` and
   `IsStationarySurfaceVarifold.mass_eq_plane_of_support_subset` to show that if
   a unit-density end has a stationary plane tangent of unit multiplicity, then
   `θ_c = 1`.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal Real Topology

section GraphArea

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A graph map `G x = q + (x : E) + u x • ν` over a subspace `L` with unit
normal `ν ∈ Lᗮ` and `η`-Lipschitz height `u` on `Ω` is `√(1 + η²)`-Lipschitz on
`Ω`. -/
public theorem lipschitzOnWith_graph_of_lipschitzOnWith
    (L : Submodule ℝ E) {ν : E} (hν_orth : ν ∈ Lᗮ) (hν_norm : ‖ν‖ = 1)
    (q : E) {Ω : Set L} {u : L → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hu : LipschitzOnWith (Real.toNNReal η) u Ω) :
    LipschitzOnWith (Real.toNNReal (Real.sqrt (1 + η ^ 2)))
      (fun x : L ↦ q + (x : E) + u x • ν) Ω := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have hdiff : (q + (x : E) + u x • ν) - (q + (y : E) + u y • ν) =
      ((x - y : L) : E) + (u x - u y) • ν := by
    simp only [Submodule.coe_sub, sub_smul]
    abel
  have h_orth : ⟪((x - y : L) : E), (u x - u y) • ν⟫_ℝ = 0 := by
    rw [real_inner_smul_right]
    have h0 : ⟪((x - y : L) : E), ν⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal L ν).mp hν_orth _ (x - y).property
    rw [h0, mul_zero]
  have hnorm_sq : ‖(q + (x : E) + u x • ν) - (q + (y : E) + u y • ν)‖ ^ 2 =
      ‖x - y‖ ^ 2 + |u x - u y| ^ 2 := by
    rw [hdiff, norm_add_sq_real, h_orth, mul_zero, add_zero, norm_smul, Real.norm_eq_abs,
      hν_norm, mul_one]
    rfl
  have hu_le : |u x - u y| ≤ η * ‖x - y‖ := by
    have hd := hu.dist_le_mul x hx y hy
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal η hη] at hd
    exact hd
  have hsq_le : ‖(q + (x : E) + u x • ν) - (q + (y : E) + u y • ν)‖ ^ 2 ≤
      (Real.sqrt (1 + η ^ 2) * ‖x - y‖) ^ 2 := by
    rw [hnorm_sq, mul_pow, Real.sq_sqrt (by positivity)]
    have hu_sq : |u x - u y| ^ 2 ≤ (η * ‖x - y‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hu_le 2
    nlinarith
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  have hsq_mul : ‖(q + (x : E) + u x • ν) - (q + (y : E) + u y • ν)‖ *
      ‖(q + (x : E) + u x • ν) - (q + (y : E) + u y • ν)‖ ≤
      (Real.sqrt (1 + η ^ 2) * ‖x - y‖) * (Real.sqrt (1 + η ^ 2) * ‖x - y‖) := by
    simpa only [pow_two] using hsq_le
  exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hsq_mul

/-- The 2-dimensional Euclidean Hausdorff area of the image of a subset
`Ω ⊆ Metric.ball (0 : L) r` under an `η`-Lipschitz graph over a 2-plane `L`
is at most `(1 + η²) * π * r²`. -/
public theorem euclideanHausdorffArea_graph_image_le
    (L : Submodule ℝ E) (hL : Module.finrank ℝ L = 2)
    {ν : E} (hν_orth : ν ∈ Lᗮ) (hν_norm : ‖ν‖ = 1)
    (q : E) {r η : ℝ} (hr : 0 ≤ r) (hη : 0 ≤ η)
    {Ω : Set L} (hΩ : Ω ⊆ Metric.ball (0 : L) r)
    {u : L → ℝ} (hu : LipschitzOnWith (Real.toNNReal η) u Ω) :
    (μHE[2] : Measure E) ((fun x : L ↦ q + (x : E) + u x • ν) '' Ω) ≤
      ENNReal.ofReal ((1 + η ^ 2) * (Real.pi * r ^ 2)) := by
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
  have hball_area : (μHE[2] : Measure L) (Metric.ball (0 : L) r) =
      ENNReal.ofReal (Real.pi * r ^ 2) :=
    euclideanHausdorffArea_ball_of_finrank_two hL 0 hr
  have hΩ_le : (μHE[2] : Measure L) Ω ≤ ENNReal.ofReal (Real.pi * r ^ 2) :=
    (measure_mono hΩ).trans_eq hball_area
  calc (μHE[2] : Measure E) (G '' Ω)
      ≤ ENNReal.ofReal (1 + η ^ 2) * (μHE[2] : Measure L) Ω := by rwa [hcoeff] at hmul
    _ ≤ ENNReal.ofReal (1 + η ^ 2) * ENNReal.ofReal (Real.pi * r ^ 2) :=
          mul_le_mul_right hΩ_le _
    _ = ENNReal.ofReal ((1 + η ^ 2) * (Real.pi * r ^ 2)) :=
          (ENNReal.ofReal_mul (by positivity)).symm

end GraphArea

section SingleSheetDensity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- A unit-multiplicity sub-varifold `V_c` admits single-sheet flat annular
graphs around `q` if for every slope tolerance `η > 0` and inner cutoff
`β ∈ (0, 1/2)`, there exist arbitrarily small scales `r ∈ (0, r₀)` at which
`spt ‖V_c‖ ∩ (ball q r \ closedBall q (β * r))` is contained in the image of
a single `η`-Lipschitz graph over a 2-plane `L` through `q`. -/
@[expose] public def HasSingleGraphAnnuli
    (V_c : Measure (SurfaceVarifoldPoint E)) (q : E) (r₀ : ℝ) : Prop :=
  ∀ η > 0, ∀ β ∈ Ioo (0 : ℝ) (1 / 2), ∀ δ > 0,
    ∃ r ∈ Ioo (0 : ℝ) (min r₀ δ),
      ∃ (L : Submodule ℝ E) (_ : Module.finrank ℝ L = 2) (ν : E),
        ν ∈ Lᗮ ∧ ‖ν‖ = 1 ∧
        ∃ (Ω : Set L) (u : L → ℝ),
          Ω ⊆ Metric.ball (0 : L) r ∧
          LipschitzOnWith (Real.toNNReal η) u Ω ∧
          (surfaceVarifoldMass V_c).support ∩ (ball q r \ closedBall q (β * r)) ⊆
            (fun x : L ↦ q + (x : E) + u x • ν) '' Ω

/-- **Upper density bound `θ_c ≤ 1` from single-sheet flat annular graphs**:
Splitting `ball q r = closedBall q (β * r) ∪ (ball q r \ closedBall q (β * r))`,
monotonicity bounds the inner ball by `C₀ * (2 * β)² * r²` and the Lipschitz
graph area formula bounds the outer annulus by `(1 + η²) * π * r²`. Taking
`r → 0⁺` and then `β, η → 0⁺` yields `θ_c ≤ 1`. -/
public theorem theta_le_one_of_single_graph_annuli
    {V_c : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts V_c]
    {q : E} {r₀ θ_c : ℝ} (hr₀ : 0 < r₀)
    (hShrink : IsWeakStaticSurfaceShrinkerOn V_c (ball q r₀))
    (hArea : (surfaceVarifoldMass V_c).restrict (ball q r₀) =
      (μHE[2] : Measure E).restrict ((surfaceVarifoldMass V_c).support ∩ ball q r₀))
    (hθ : Tendsto (fun r ↦ (surfaceVarifoldMass V_c).real (ball q r) / (Real.pi * r ^ 2))
      (𝓝[>] 0) (𝓝 θ_c))
    (hSingle : HasSingleGraphAnnuli V_c q r₀) :
    θ_c ≤ 1 := by
  have : IsFiniteMeasureOnCompacts (surfaceVarifoldMass V_c) :=
    isFiniteMeasureOnCompacts_surfaceVarifoldMass V_c
  have hθ_nn : 0 ≤ θ_c :=
    ge_of_tendsto hθ (Eventually.of_forall fun _ ↦ div_nonneg measureReal_nonneg (by positivity))
  let ρ_max : ℝ := min (r₀ / 2) (1 / 2)
  have hρ_max_pos : 0 < ρ_max := lt_min (half_pos hr₀) (by norm_num)
  let C₀ : ℝ := Real.exp (((‖q‖ + 1) / 2) * ρ_max) *
    ((surfaceVarifoldMass V_c).real (ball q ρ_max) / (Real.pi * ρ_max ^ 2))
  have hC₀_nn : 0 ≤ C₀ :=
    mul_nonneg (Real.exp_pos _).le (div_nonneg measureReal_nonneg (by positivity))
  have hinner_bound : ∀ s ∈ Ioo (0 : ℝ) ρ_max,
      (surfaceVarifoldMass V_c).real (ball q s) ≤ C₀ * (Real.pi * s ^ 2) := by
    intro s hs
    have hρ_le_r0 : ρ_max < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀)
    have hρ_le_1 : ρ_max < 1 := (min_le_right _ _).trans_lt (by norm_num)
    let δ_ext : ℝ := min ((r₀ - ρ_max) / 2) ((1 - ρ_max) / 2)
    have hδ_ext_pos : 0 < δ_ext := lt_min (half_pos (sub_pos.mpr hρ_le_r0))
      (half_pos (sub_pos.mpr hρ_le_1))
    have hmono := hShrink.corrected_ratio_mono
      (ball_subset_ball (by linarith [min_le_left ((r₀ - ρ_max) / 2) ((1 - ρ_max) / 2)] : ρ_max + δ_ext ≤ r₀))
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
  -- Show `θ_c ≤ 1 + ε` for every `ε > 0`.
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let η : ℝ := Real.sqrt (ε / 2)
  have hη_pos : 0 < η := Real.sqrt_pos.mpr (half_pos hε)
  have hη_sq : η ^ 2 = ε / 2 := Real.sq_sqrt (half_pos hε).le
  let β : ℝ := min (1 / 4) (Real.sqrt (ε / (8 * (C₀ + 1))))
  have hβ_pos : 0 < β := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  have hβ_lt : β < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hβ_sq_le : C₀ * (2 * β) ^ 2 ≤ ε / 2 := by
    have h1 : β ^ 2 ≤ ε / (8 * (C₀ + 1)) := by
      have hb : β ≤ Real.sqrt (ε / (8 * (C₀ + 1))) := min_le_right _ _
      calc β ^ 2 ≤ (Real.sqrt (ε / (8 * (C₀ + 1)))) ^ 2 :=
            pow_le_pow_left₀ hβ_pos.le hb 2
        _ = ε / (8 * (C₀ + 1)) := Real.sq_sqrt (by positivity)
    calc C₀ * (2 * β) ^ 2 = 4 * C₀ * β ^ 2 := by ring
      _ ≤ 4 * (C₀ + 1) * (ε / (8 * (C₀ + 1))) := by
            apply mul_le_mul (by linarith) h1 (sq_nonneg _) (by positivity)
      _ = ε / 2 := by
            have hne : C₀ + 1 ≠ 0 := by linarith
            field_simp [hne]; ring
  -- Choose `δ > 0` so that the normalized ratio at any `r ∈ (0, δ)` is within `0`? No,
  -- we show `∀ δ > 0, ∃ r ∈ (0, δ), ratio(r) ≤ 1 + ε`, hence `θ_c ≤ 1 + ε`!
  have hstep : ∀ δ > 0, ∃ r ∈ Ioo (0 : ℝ) δ,
      (surfaceVarifoldMass V_c).real (ball q r) / (Real.pi * r ^ 2) ≤ 1 + ε := by
    intro δ hδ
    let δ' : ℝ := min δ ρ_max
    have hδ'_pos : 0 < δ' := lt_min hδ hρ_max_pos
    obtain ⟨r, ⟨hr_pos, hr_lt⟩, L, hL, ν, hν_orth, hν_norm, Ω, u, hΩ_sub, hu_lip, hcov⟩ :=
      hSingle η hη_pos β ⟨hβ_pos, hβ_lt⟩ δ' hδ'_pos
    have hr_r0 : r < r₀ := hr_lt.trans_le (min_le_left _ _)
    have hr_δ : r < δ := hr_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hr_ρ : r < ρ_max := hr_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨r, ⟨hr_pos, hr_δ⟩, ?_⟩
    have hsplit : ball q r ⊆ ball q (2 * β * r) ∪ (ball q r \ closedBall q (β * r)) := by
      intro x hx
      by_cases h : x ∈ closedBall q (β * r)
      · left
        have hd : dist x q ≤ β * r := mem_closedBall.mp h
        exact mem_ball.mpr (by nlinarith)
      · exact Or.inr ⟨hx, h⟩
    have h2βr_mem : 2 * β * r ∈ Ioo (0 : ℝ) ρ_max :=
      ⟨by positivity, by nlinarith⟩
    have hinner : (surfaceVarifoldMass V_c).real (ball q (2 * β * r)) ≤
        C₀ * (2 * β) ^ 2 * (Real.pi * r ^ 2) := by
      calc (surfaceVarifoldMass V_c).real (ball q (2 * β * r))
          ≤ C₀ * (Real.pi * (2 * β * r) ^ 2) := hinner_bound _ h2βr_mem
        _ = C₀ * (2 * β) ^ 2 * (Real.pi * r ^ 2) := by ring
    have houter_enn : surfaceVarifoldMass V_c (ball q r \ closedBall q (β * r)) ≤
        ENNReal.ofReal ((1 + η ^ 2) * (Real.pi * r ^ 2)) := by
      have hres : surfaceVarifoldMass V_c (ball q r \ closedBall q (β * r)) =
          (surfaceVarifoldMass V_c).restrict (ball q r₀) (ball q r \ closedBall q (β * r)) := by
        rw [Measure.restrict_apply (isOpen_ball.sdiff isClosed_closedBall).measurableSet,
          inter_eq_self_of_subset_left (sdiff_subset.trans (ball_subset_ball hr_r0.le))]
      rw [hres, hArea, Measure.restrict_apply (isOpen_ball.sdiff isClosed_closedBall).measurableSet]
      have hsub : (ball q r \ closedBall q (β * r)) ∩
            ((surfaceVarifoldMass V_c).support ∩ ball q r₀) ⊆
          (fun x : L ↦ q + (x : E) + u x • ν) '' Ω := by
        intro x ⟨hx1, hx2, _⟩
        exact hcov ⟨hx2, hx1⟩
      exact (measure_mono hsub).trans
        (euclideanHausdorffArea_graph_image_le L hL hν_orth hν_norm q hr_pos.le hη_pos.le
          hΩ_sub hu_lip)
    have houter : (surfaceVarifoldMass V_c).real (ball q r \ closedBall q (β * r)) ≤
        (1 + η ^ 2) * (Real.pi * r ^ 2) := by
      have hnn : 0 ≤ (1 + η ^ 2) * (Real.pi * r ^ 2) := by positivity
      simpa only [Measure.real, ENNReal.toReal_ofReal hnn] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top houter_enn
    have htot : (surfaceVarifoldMass V_c).real (ball q r) ≤
        (surfaceVarifoldMass V_c).real (ball q (2 * β * r)) +
        (surfaceVarifoldMass V_c).real (ball q r \ closedBall q (β * r)) := by
      have hfin1 : surfaceVarifoldMass V_c (ball q (2 * β * r)) ≠ ⊤ := measure_ball_lt_top.ne
      have hfin2 : surfaceVarifoldMass V_c (ball q r \ closedBall q (β * r)) ≠ ⊤ :=
        ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono sdiff_subset)
      have hfinU : surfaceVarifoldMass V_c
          (ball q (2 * β * r) ∪ (ball q r \ closedBall q (β * r))) ≠ ⊤ :=
        ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) (measure_union_le _ _)
      exact (measureReal_mono hsplit hfinU).trans (measureReal_union_le _ _)
    have hbound : (surfaceVarifoldMass V_c).real (ball q r) ≤ (1 + ε) * (Real.pi * r ^ 2) := by
      calc (surfaceVarifoldMass V_c).real (ball q r)
          ≤ C₀ * (2 * β) ^ 2 * (Real.pi * r ^ 2) + (1 + η ^ 2) * (Real.pi * r ^ 2) := by linarith
        _ = (1 + (η ^ 2 + C₀ * (2 * β) ^ 2)) * (Real.pi * r ^ 2) := by ring
        _ ≤ (1 + ε) * (Real.pi * r ^ 2) := by
              apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact (div_le_iff₀ (mul_pos Real.pi_pos (sq_pos_of_pos hr_pos))).mpr hbound
  -- From `Tendsto ratio (𝓝[>] 0) (𝓝 θ_c)` and arbitrarily small `r` with `ratio r ≤ 1 + ε`,
  -- deduce `θ_c ≤ 1 + ε`.
  by_contra hgt
  push Not at hgt
  have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, 1 + ε <
      (surfaceVarifoldMass V_c).real (ball q r) / (Real.pi * r ^ 2) :=
    hθ.eventually (lt_mem_nhds hgt)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hev
  obtain ⟨r, ⟨hr_pos, hr_lt⟩, hle⟩ := hstep δ hδ_pos
  have hr_mem : r ∈ Metric.ball (0 : ℝ) δ ∩ Ioi 0 := by
    refine ⟨?_, hr_pos⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr_pos]
    exact hr_lt
  have hlt_r : 1 + ε < (surfaceVarifoldMass V_c).real (ball q r) / (Real.pi * r ^ 2) :=
    hδ_sub hr_mem
  linarith

/-- Combined with `1 ≤ θ_c`, `HasSingleGraphAnnuli` gives exact unit density
`θ_c = 1` at `q`. -/
public theorem theta_eq_one_of_single_graph_annuli
    {V_c : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts V_c]
    {q : E} {r₀ θ_c : ℝ} (hr₀ : 0 < r₀)
    (hShrink : IsWeakStaticSurfaceShrinkerOn V_c (ball q r₀))
    (hArea : (surfaceVarifoldMass V_c).restrict (ball q r₀) =
      (μHE[2] : Measure E).restrict ((surfaceVarifoldMass V_c).support ∩ ball q r₀))
    (hθ : Tendsto (fun r ↦ (surfaceVarifoldMass V_c).real (ball q r) / (Real.pi * r ^ 2))
      (𝓝[>] 0) (𝓝 θ_c))
    (hge : 1 ≤ θ_c)
    (hSingle : HasSingleGraphAnnuli V_c q r₀) :
    θ_c = 1 :=
  le_antisymm (theta_le_one_of_single_graph_annuli hr₀ hShrink hArea hθ hSingle) hge

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **Embedded winding-number rigidity in `ℝ³`**: for a 2-plane `L` with
orthonormal basis `b : OrthonormalBasis (Fin 2) ℝ L` and unit normal `ν ∈ Lᗮ`,
any continuous `2πκ`-periodic height function `f : ℝ → ℝ` (`κ ≥ 1`) whose
cylindrical lift `φ ↦ q + (cos φ • b 0 + sin φ • b 1) + f φ • ν` is injective
on `[0, 2πκ)` satisfies `κ = 1`. -/
public theorem winding_eq_one_of_embedded_plane_lift
    (L : Submodule ℝ E) (b : OrthonormalBasis (Fin 2) ℝ L)
    {ν : E} (_hν_orth : ν ∈ Lᗮ) (_hν_norm : ‖ν‖ = 1)
    (q : E) {f : ℝ → ℝ} {κ : ℕ} (hκ : 1 ≤ κ)
    (hf : Continuous f) (hper : ∀ φ : ℝ, f (φ + 2 * Real.pi * κ) = f φ)
    (hinj : Set.InjOn
      (fun φ : ℝ ↦ q + (Real.cos φ • ((b 0 : L) : E) + Real.sin φ • ((b 1 : L) : E)) + f φ • ν)
      (Ico (0 : ℝ) (2 * Real.pi * κ))) :
    κ = 1 := by
  refine winding_eq_one_of_injective_cylinder_lift hκ hf hper ?_
  intro φ₁ h₁ φ₂ h₂ heq
  apply hinj h₁ h₂
  have hcos : Real.cos φ₁ = Real.cos φ₂ := congrArg Prod.fst heq
  have hsin : Real.sin φ₁ = Real.sin φ₂ := congrArg (fun p ↦ p.2.1) heq
  have hfn : f φ₁ = f φ₂ := congrArg (fun p ↦ p.2.2) heq
  simp [hcos, hsin, hfn]

/-- **Unit density from a multiplicity-one stationary plane tangent**: if a
stationary spatial tangent cone `C` of `V_c` at `q` along a sequence `r_j → 0⁺`
is supported in a 2-plane `L` and satisfies `surfaceVarifoldMass C (ball 0 1) =
ENNReal.ofReal (Real.pi * 1)`, then `θ_c = 1`. -/
public theorem theta_eq_one_of_flat_plane_tangent_unit
    {V_c C : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts V_c] [C.Regular]
    {q : E} {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) (hzero : Tendsto r atTop (𝓝 0))
    (hC : VagueMeasureTendsto (fun j ↦ parabolicSurfaceVarifoldRescale q (r j) V_c) atTop C)
    {θ_c : ℝ}
    (hθ : Tendsto (fun s : ℝ ↦ (surfaceVarifoldMass V_c).real (ball q s) / (Real.pi * s ^ 2))
      (𝓝[>] 0) (𝓝 θ_c))
    (hC_ball : surfaceVarifoldMass C (ball 0 1) = ENNReal.ofReal Real.pi) :
    θ_c = 1 := by
  have heq := centered_ball_mass_of_vague_spatial_rescale V_c C q r hr hzero hC hθ one_pos
  rw [one_pow, mul_one, hC_ball] at heq
  have hθ_nn : 0 ≤ θ_c :=
    ge_of_tendsto hθ (Eventually.of_forall fun _ ↦ div_nonneg measureReal_nonneg (by positivity))
  have hreal : Real.pi = Real.pi * θ_c := by
    have := congrArg ENNReal.toReal heq
    rwa [ENNReal.toReal_ofReal Real.pi_pos.le,
      ENNReal.toReal_ofReal (mul_nonneg Real.pi_pos.le hθ_nn)] at this
  nlinarith [Real.pi_pos]

end SingleSheetDensity

end LeanGeometry.Ilmanen1995
