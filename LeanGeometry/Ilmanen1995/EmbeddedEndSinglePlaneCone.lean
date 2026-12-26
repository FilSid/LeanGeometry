module

public import LeanGeometry.Ilmanen1995.EmbeddedEndAnnuliClosure10
public import LeanGeometry.Ilmanen1995.EmbeddedRegularLocusTheorem
import all LeanGeometry.Ilmanen1995.EmbeddedEndAnnuliClosure10
import all LeanGeometry.Ilmanen1995.EmbeddedEndAnnuliClosure9
import all LeanGeometry.Ilmanen1995.EmbeddedEndAnnuliClosure8
import all LeanGeometry.Ilmanen1995.EmbeddedEndAnnuliClosure7
import all LeanGeometry.Ilmanen1995.EmbeddedEndAnnuliClosure6
import all LeanGeometry.Ilmanen1995.EmbeddedEndAnnuliClosure5
import all LeanGeometry.Ilmanen1995.EmbeddedEndAnnuliClosure2
import all LeanGeometry.Ilmanen1995.LocalWeakShrinkerGraphs
import all LeanGeometry.Ilmanen1995.LocalNormalControl
import all LeanGeometry.Ilmanen1995.TangentPlaneLift
import all LeanGeometry.Ilmanen1995.OpenSurfaceProjection
import Mathlib.Analysis.Calculus.TangentCone.Seq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # 3D Single-Plane Spatial Tangent Cone Theorem (Ilmanen 1995, Theorem 2)

Proves `single_plane_spatial_tangent_of_embedded_3d`: for a 3-dimensional Gaussian
blow-up `W` of globally embedded mean curvature flow slices, every spatial tangent
cone `C_W` at any support point `q ∈ (ν (-1)).support` is a single plane with
positive integer multiplicity `C_W = N₀ • P₀.markedArea`.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set Topology ProperImmersedSurfaceSlice
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

section TangentAndIsolationHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- If `A` has centered smooth tangent graph bounds over `L` at `x`, then the
positive tangent cone `posTangentConeAt A x` is contained in `L`. -/
private theorem posTangentConeAt_subset_of_hasTangentGraphBounds
    {A U : Set E} {x : E} {L : Submodule ℝ E} {H : L → E}
    (hH : HasTangentGraphBounds A U x L H) :
    posTangentConeAt A x ⊆ (L : Set E) := by
  intro v hv
  obtain ⟨c, d, hd_zero, hd_mem, hcd⟩ := mem_tangentConeAt_iff_exists_seq.mp hv
  have hproj_zero : Lᗮ.starProjection v = 0 := by
    apply norm_le_zero_iff.mp
    apply le_of_forall_pos_le_add
    intro ε hε
    rw [zero_add]
    let η : ℝ := ε / (4 * (‖v‖ + 1))
    have hη_pos : 0 < η := by dsimp only [η]; positivity
    obtain ⟨r₀, hr₀_pos, hr₀⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hH.2.2.2 η hη_pos)
    have hsmall : ∀ᶠ n in atTop, 4 * ‖d n‖ < r₀ := by
      have ht : Tendsto (fun n ↦ 4 * ‖d n‖) atTop (𝓝 0) := by
        simpa using hd_zero.norm.const_mul 4
      exact ht.eventually (gt_mem_nhds hr₀_pos)
    have hlim_lhs : Tendsto (fun n ↦ ‖Lᗮ.starProjection (c n • d n)‖) atTop
        (𝓝 ‖Lᗮ.starProjection v‖) :=
      (Lᗮ.starProjection.continuous.tendsto v |>.comp hcd).norm
    have hlim_rhs : Tendsto (fun n ↦ 4 * η * ‖c n • d n‖) atTop (𝓝 (4 * η * ‖v‖)) :=
      hcd.norm.const_mul (4 * η)
    have hle_ev : ∀ᶠ n in atTop, ‖Lᗮ.starProjection (c n • d n)‖ ≤ 4 * η * ‖c n • d n‖ := by
      filter_upwards [hd_mem, hsmall] with n hmem hlt
      by_cases hdn : d n = 0
      · simp [hdn]
      · have hnorm_pos : 0 < ‖d n‖ := norm_pos_iff.mpr hdn
        let r : ℝ := 4 * ‖d n‖
        let s : ℝ := r / 2
        have hr_mem : r ∈ Ioo 0 r₀ := ⟨by dsimp only [r]; positivity, hlt⟩
        have hs_mem : s ∈ Icc (r / 4) (r / 2) := ⟨by dsimp only [s, r]; linarith, le_rfl⟩
        obtain ⟨Ω, _, _, _, hImg, _, _, hH_orth, hH_bd⟩ := hr₀ hr_mem s hs_mem
        have hxd_mem : x + d n ∈ A ∩ ball x s := by
          refine ⟨hmem, ?_⟩
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
          dsimp only [s, r]; linarith
        rw [← hImg] at hxd_mem
        obtain ⟨a, haΩ, ha_eq⟩ := hxd_mem
        have hdn_eq : d n = (a : E) + H a := by
          have := congrArg (fun w : E ↦ w - x) ha_eq
          simpa only [add_assoc, add_sub_cancel_left] using this.symm
        have hproj_dn : Lᗮ.starProjection (d n) = H a := by
          have ha0 : Lᗮ.starProjection (a : E) = 0 := by
            rw [Submodule.starProjection_orthogonal_val,
              Submodule.starProjection_eq_self_iff.mpr a.property, sub_self]
          rw [hdn_eq, map_add, ha0, zero_add,
            Submodule.starProjection_eq_self_iff.mpr (hH_orth a haΩ)]
        have hHa_le : ‖H a‖ ≤ η * r := by
          have h1 := (hH_bd a haΩ a haΩ a haΩ).1
          have h2 : 0 ≤ ‖fderiv ℝ H a‖ := by positivity
          have h3 : 0 ≤ r * ‖fderiv ℝ H a‖ ^ 2 := by positivity [hr_mem.1]
          have hdiv : ‖H a‖ / r ≤ η := by linarith
          exact (div_le_iff₀ hr_mem.1).mp hdiv
        rw [NNReal.smul_def, map_smul, norm_smul, norm_smul, Real.norm_of_nonneg (c n).coe_nonneg,
          hproj_dn]
        calc (c n : ℝ) * ‖H a‖ ≤ (c n : ℝ) * (η * r) :=
              mul_le_mul_of_nonneg_left hHa_le (c n).coe_nonneg
          _ = 4 * η * ((c n : ℝ) * ‖d n‖) := by dsimp only [r]; ring
    have hle_v : ‖Lᗮ.starProjection v‖ ≤ 4 * η * ‖v‖ :=
      le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hle_ev
    have hlt_eps : 4 * η * ‖v‖ ≤ ε := by
      dsimp only [η]
      have hpos : 0 < ‖v‖ + 1 := by positivity
      calc 4 * (ε / (4 * (‖v‖ + 1))) * ‖v‖
          = ε * (‖v‖ / (‖v‖ + 1)) := by field_simp [hpos.ne']
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one hpos).mpr (by linarith)) hε.le
        _ = ε := mul_one ε
    exact hle_v.trans hlt_eps
  have hsum := L.starProjection_add_starProjection_orthogonal v
  rw [hproj_zero, add_zero] at hsum
  exact Submodule.starProjection_eq_self_iff.mp hsum

omit [FiniteDimensional ℝ E] in
/-- Convert membership `u ∈ posTangentConeAt A z` (with `z ∈ A`) into a secant
sequence `(t n)⁻¹ • (x n - z) → u` with `x n ∈ A` and `0 < t n → 0`. -/
private theorem exists_secant_seq_of_mem_posTangentConeAt
    {A : Set E} {z u : E} (hz : z ∈ A) (hu : u ∈ posTangentConeAt A z) :
    ∃ (x : ℕ → E) (t : ℕ → ℝ),
      (∀ n, x n ∈ A) ∧ (∀ n, 0 < t n) ∧
      Tendsto t atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (t n)⁻¹ • (x n - z)) atTop (𝓝 u) := by
  by_cases hu0 : u = 0
  · refine ⟨fun _ ↦ z, fun n ↦ (n + 1 : ℝ)⁻¹, fun _ ↦ hz, fun n ↦ by positivity, ?_, ?_⟩
    · simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    · simp [hu0]
  · obtain ⟨c, d, hd_zero, hd_mem, hcd⟩ := mem_tangentConeAt_iff_exists_seq.mp hu
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    have hnorm_ev : ∀ᶠ n in atTop, ‖u‖ / 2 < ‖c n • d n‖ :=
      hcd.norm.eventually (lt_mem_nhds (half_lt_self hu_pos))
    obtain ⟨N, hN⟩ := (hd_mem.and hnorm_ev).exists_forall_of_atTop
    have hc_pos : ∀ k : ℕ, 0 < (c (k + N) : ℝ) := fun k ↦ by
      have hgt := (hN (k + N) (Nat.le_add_left N k)).2
      rw [NNReal.smul_def, norm_smul, Real.norm_of_nonneg (c (k + N)).coe_nonneg] at hgt
      by_contra hle
      push Not at hle
      have hc0 : (c (k + N) : ℝ) = 0 := le_antisymm hle (c (k + N)).coe_nonneg
      rw [hc0, zero_mul] at hgt
      linarith
    refine ⟨fun k ↦ z + d (k + N), fun k ↦ ((c (k + N) : ℝ))⁻¹,
      fun k ↦ (hN (k + N) (Nat.le_add_left N k)).1,
      fun k ↦ inv_pos.mpr (hc_pos k), ?_, ?_⟩
    · have hdiv : Tendsto (fun k ↦ ‖d (k + N)‖ / ‖c (k + N) • d (k + N)‖) atTop (𝓝 (0 / ‖u‖)) := by
        simpa [Pi.div_def] using
          (hd_zero.comp (tendsto_add_atTop_nat N)).norm.div
            (hcd.comp (tendsto_add_atTop_nat N)).norm hu_pos.ne'
      rw [zero_div] at hdiv
      refine hdiv.congr fun k ↦ ?_
      rw [NNReal.smul_def, norm_smul, Real.norm_of_nonneg (c (k + N)).coe_nonneg]
      have hd_ne : ‖d (k + N)‖ ≠ 0 := by
        intro h0
        have hgt := (hN (k + N) (Nat.le_add_left N k)).2
        rw [NNReal.smul_def, norm_smul, h0, mul_zero] at hgt
        linarith
      field_simp [(hc_pos k).ne', hd_ne]
    · refine (hcd.comp (tendsto_add_atTop_nat N)).congr fun k ↦ ?_
      simp [NNReal.smul_def]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- From local finiteness of `Q` on closed balls, extract an isolating radius
`r₁ > 0` such that `ball q (2 * r₁) \ {q}` is disjoint from `Q`. -/
private theorem exists_isolating_radius_of_locally_finite
    {Q : Set E} (q : E) (hQ_fin : ∀ R : ℝ, 0 ≤ R → (Q ∩ closedBall (0 : E) R).Finite) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ z ∈ ball q (2 * r₁) \ {q}, z ∉ Q := by
  classical
  have hfin : ((Q ∩ closedBall (0 : E) (‖q‖ + 1)) \ {q}).Finite :=
    (hQ_fin (‖q‖ + 1) (by positivity)).sdiff
  let S_fin : Finset E := hfin.toFinset
  by_cases hne : S_fin.Nonempty
  · let d_min : ℝ := S_fin.inf' hne (fun z ↦ dist z q)
    have hd_pos : 0 < d_min := (Finset.lt_inf'_iff hne).mpr fun z hz ↦ by
      have hz' := hfin.mem_toFinset.mp hz
      exact dist_pos.mpr hz'.2
    refine ⟨min (1 / 4) (d_min / 4), lt_min (by norm_num) (by positivity), fun z ⟨hzb, hzq⟩ hzQ ↦ ?_⟩
    have hz_d : dist z q < 2 * min (1 / 4) (d_min / 4) := mem_ball.mp hzb
    have hz_cb : z ∈ closedBall (0 : E) (‖q‖ + 1) := by
      rw [mem_closedBall, dist_zero_right]
      have h1 : ‖z - q‖ < 1 / 2 := by
        rw [← dist_eq_norm]
        exact hz_d.trans_le (by linarith [min_le_left (1 / 4 : ℝ) (d_min / 4)])
      have htri := norm_add_le (z - q) q
      rw [sub_add_cancel] at htri
      linarith
    have hzS : z ∈ S_fin := hfin.mem_toFinset.mpr ⟨⟨hzQ, hz_cb⟩, hzq⟩
    have hle : d_min ≤ dist z q := Finset.inf'_le (fun w ↦ dist w q) hzS
    have hlt : dist z q < d_min / 2 :=
      hz_d.trans_le (by linarith [min_le_right (1 / 4 : ℝ) (d_min / 4)])
    linarith
  · refine ⟨1 / 4, by norm_num, fun z ⟨hzb, hzq⟩ hzQ ↦ ?_⟩
    have hz_d : ‖z - q‖ < 1 / 2 := by
      have := mem_ball.mp hzb
      rw [dist_eq_norm] at this; linarith
    have hz_cb : z ∈ closedBall (0 : E) (‖q‖ + 1) := by
      rw [mem_closedBall, dist_zero_right]
      have htri := norm_add_le (z - q) q
      rw [sub_add_cancel] at htri
      linarith
    exact hne ⟨z, hfin.mem_toFinset.mpr ⟨⟨hzQ, hz_cb⟩, hzq⟩⟩

end TangentAndIsolationHelpers

section ScaleInvariantGraphExtraction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- **Scale-invariant continuous small-height graph extraction on a height-flat
unit-density weak static shrinker**:
Given `V` a weak static shrinker on `ball p R_U` with constant density `1`,
upper ball mass `≤ π * (1 + η_H) * t²`, a support point `y₀ ∈ ball p (ρ / 64)`,
and height flatness `‖Lᗮ.starProjection (z - p)‖ ≤ b_0 * ρ` on `ball p (2 * ρ)`
with `b_0` small enough that `(130 / s³) * (2 * b_0) ≤ 1 / 4` (`s = 1 / 8192`),
there exists a continuous graph function `u : L → ℝ` on `closedBall (0 : L) (ρ / 64)`
with `|u x| ≤ b_0 * ρ` and `p + (x : E) + u x • ν ∈ supp ‖V‖`. -/
private theorem exists_continuous_small_graph_of_height_flat
    (hdim : Module.finrank ℝ E = 3)
    {V : Measure (SurfaceVarifoldPoint E)} [V.Regular]
    {p : E} {R_U η_H H ρ b₀ : ℝ}
    (hweak : IsWeakStaticSurfaceShrinkerOn V (ball p R_U))
    (hden1 : ∀ z ∈ (surfaceVarifoldMass V).support, z ∈ ball p R_U →
      Tendsto (fun t : ℝ ↦ (surfaceVarifoldMass V).real (ball z t) / (Real.pi * t ^ 2))
        (𝓝[>] 0) (𝓝 1))
    (hub : ∀ z ∈ closedBall p R_U, ∀ t ∈ Ioc (0 : ℝ) R_U,
      (surfaceVarifoldMass V).real (ball z t) ≤ Real.pi * (1 + η_H) * t ^ 2)
    (hη_pos : 0 < η_H) (hη_small : 3 * η_H ≤ (1 / 8192 : ℝ) ^ 3 / 32)
    {L : Submodule ℝ E} (hL : Module.finrank ℝ L = 2)
    {ν : E} (hν_orth : ν ∈ Lᗮ) (hν_norm : ‖ν‖ = 1)
    (hρ_pos : 0 < ρ) (hρ_RU : 3 * ρ ≤ R_U) (hH_ge : ‖p‖ + 3 * ρ ≤ H)
    (hb₀_pos : 0 < b₀) (_hb₀_le : 2 * b₀ ≤ 1 / 256)
    (hb₀_C : (130 / (1 / 8192 : ℝ) ^ 3) * (2 * b₀) ≤ 1 / 4)
    (hdr : H * ρ ≤ (1 / 8192 : ℝ) ^ 3 * (2 * b₀) / 32)
    (hflat : ∀ z ∈ (surfaceVarifoldMass V).support, z ∈ ball p (2 * ρ) →
      ‖Lᗮ.starProjection (z - p)‖ ≤ b₀ * ρ)
    (hy₀ : ∃ y₀ ∈ (surfaceVarifoldMass V).support, y₀ ∈ ball p (ρ / 64)) :
    ∃ u : L → ℝ,
      ContinuousOn u (closedBall (0 : L) (ρ / 64)) ∧
      ∀ x ∈ closedBall (0 : L) (ρ / 64),
        |u x| ≤ b₀ * ρ ∧ p + (x : E) + u x • ν ∈ (surfaceVarifoldMass V).support := by
  let s : ℝ := 1 / 8192
  let b : ℝ := 2 * b₀
  let δ : ℝ := 3 * η_H
  let c : ℝ := Real.pi / 3
  let C : ℝ := 65 * b * (Real.sqrt (2 / ρ) / s) * (2 / s ^ 2)
  have hs_pos : 0 < s := by dsimp only [s]; norm_num
  have hb_pos : 0 < b := by dsimp only [b]; positivity
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  have hC_sqrt : C * Real.sqrt (ρ / 2) ≤ 1 / 4 := by
    have hmul : Real.sqrt (2 / ρ) * Real.sqrt (ρ / 2) = 1 := by
      rw [← Real.sqrt_mul (by positivity)]
      have : 2 / ρ * (ρ / 2) = 1 := by field_simp [hρ_pos.ne']
      rw [this, Real.sqrt_one]
    have heq : C * Real.sqrt (ρ / 2) = (130 / s ^ 3) * b := by
      dsimp only [C]
      calc 65 * b * (Real.sqrt (2 / ρ) / s) * (2 / s ^ 2) * Real.sqrt (ρ / 2)
          = (130 / s ^ 3) * b * (Real.sqrt (2 / ρ) * Real.sqrt (ρ / 2)) := by ring
        _ = (130 / s ^ 3) * b := by rw [hmul, mul_one]
    rw [heq]
    exact hb₀_C
  have hdisk : ∀ z ∈ (surfaceVarifoldMass V).support, z ∈ ball p (2 * ρ) →
      SurfaceHeight.Disk V c δ H z ρ := by
    intro z hz hzb
    have hzb_U : z ∈ ball p R_U := ball_subset_ball (by linarith) hzb
    have hden_z : Tendsto (fun t : ℝ ↦ (surfaceVarifoldMass V).real (ball z t) / t ^ 2)
        (𝓝[>] 0) (𝓝 Real.pi) := by
      have h1 := (hden1 z hz hzb_U).const_mul Real.pi
      rw [mul_one] at h1
      refine h1.congr fun t ↦ ?_
      field_simp [Real.pi_ne_zero]
    refine ⟨hz, hρ_pos, by dsimp only [c]; positivity, ⟨by dsimp only [δ]; positivity, by
      dsimp only [δ]; linarith [show (1 / 8192 : ℝ) ^ 3 / 32 ≤ 1 by norm_num]⟩, ?_,
      ⟨Real.pi, by dsimp only [c]; linarith, hden_z⟩, fun t ht ↦ ?_⟩
    · have hdz : ‖z - p‖ < 2 * ρ := by rwa [mem_ball, dist_eq_norm] at hzb
      have hnorm : ‖z‖ ≤ ‖p‖ + ‖z - p‖ := by simpa using norm_add_le p (z - p)
      linarith
    · have hup := hub z (ball_subset_closedBall hzb_U) t ⟨ht.1, ht.2.trans (by linarith)⟩
      calc (surfaceVarifoldMass V).real (ball z t)
          ≤ Real.pi * (1 + η_H) * t ^ 2 := hup
        _ = (3 + δ) * c * t ^ 2 := by dsimp only [δ, c]; ring
  let B : Set E := (surfaceVarifoldMass V).support ∩ ball p (ρ / 4)
  have hN : SurfaceHeight.NormalControl B L C := by
    refine ⟨hL, hC_nn, ?_, ?_⟩
    · intro y hy z hz
      have hd : ‖z - y‖ ≤ ρ / 2 := by
        have h1 : dist y p < ρ / 4 := mem_ball.mp hy.2
        have h2 : dist z p < ρ / 4 := mem_ball.mp hz.2
        rw [← dist_eq_norm]
        linarith [dist_triangle z p y, dist_comm p y]
      exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hd) hC_nn).trans hC_sqrt
    · intro y hy v hv hv_norm
      have hy_2 : y ∈ ball p (2 * ρ) := ball_subset_ball (by linarith) hy.2
      have hSub_y : closedBall y ρ ⊆ ball p R_U := fun z hz ↦ by
        rw [mem_closedBall] at hz
        rw [mem_ball]
        have := mem_ball.mp hy.2
        linarith [dist_triangle z y p]
      have hball_2 : ∀ z ∈ ball y ρ, z ∈ ball p (2 * ρ) := fun z hz ↦ by
        rw [mem_ball] at hz ⊢
        have := mem_ball.mp hy.2
        linarith [dist_triangle z y p]
      have ha_y : ∀ x ∈ (surfaceVarifoldMass V).support, x ∈ ball y ρ →
          |⟪v, x - y⟫_ℝ| ≤ b * ρ := by
        intro x hx hxb
        have hx2 := hball_2 x hxb
        have hproj_eq : ⟪v, x - y⟫_ℝ = ⟪v, Lᗮ.starProjection (x - y)⟫_ℝ := by
          have hsum := L.starProjection_add_starProjection_orthogonal (x - y)
          conv_lhs => rw [← hsum]
          rw [inner_add_right, real_inner_comm (L.starProjection (x - y)) v,
            (Submodule.mem_orthogonal L v).mp hv _ (L.starProjection_apply_mem _), zero_add]
        rw [hproj_eq]
        have htri : ‖Lᗮ.starProjection (x - y)‖ ≤ 2 * (b₀ * ρ) := by
          have heq : x - y = (x - p) - (y - p) := by abel
          rw [heq, map_sub]
          exact (norm_sub_le _ _).trans (by
            linarith [hflat x hx hx2, hflat y hy.1 hy_2])
        calc |⟪v, Lᗮ.starProjection (x - y)⟫_ℝ|
            ≤ ‖v‖ * ‖Lᗮ.starProjection (x - y)‖ := abs_real_inner_le_norm _ _
          _ ≤ 1 * (2 * (b₀ * ρ)) := mul_le_mul hv_norm htri (norm_nonneg _) zero_le_one
          _ = b * ρ := by dsimp only [b]; ring
      obtain ⟨w, hvw, hw'⟩ := SurfaceHeight.height_estimate_on hweak
        (hdisk y hy.1 hy_2) hSub_y (fun z hz hzb ↦ hdisk z hz (hball_2 z hzb))
        hs_pos le_rfl hη_small hb_pos (by linarith) hdr hv_norm ha_y
      refine ⟨w, hvw.trans (by linarith), fun z hz ↦ hw' z hz.1 ?_⟩
      rw [mem_ball]
      have h1 : dist y p < ρ / 4 := mem_ball.mp hy.2
      have h2 : dist z p < ρ / 4 := mem_ball.mp hz.2
      linarith [dist_triangle z p y, dist_comm p y]
  let π := L.orthogonalProjectionOnto
  obtain ⟨y₀, hy₀_supp, hy₀_ball⟩ := hy₀
  have hcov : closedBall (π p) (ρ / 64) ⊆ π '' B := by
    intro a ha
    let K : Set E := (surfaceVarifoldMass V).support ∩ closedBall y₀ (ρ / 8)
    have hK_comp : IsCompact K := (isCompact_closedBall y₀ (ρ / 8)).inter_left Measure.isClosed_support
    have hK_sub : K ⊆ B := fun z ⟨hzs, hzc⟩ ↦ by
      refine ⟨hzs, mem_ball.mpr ?_⟩
      have h1 := mem_closedBall.mp hzc
      have h2 := mem_ball.mp hy₀_ball
      linarith [dist_triangle z y₀ p]
    have hy₀_K : y₀ ∈ K := ⟨hy₀_supp, mem_closedBall_self (by positivity)⟩
    obtain ⟨y, hyK, hmin⟩ := hK_comp.exists_isMinOn ⟨y₀, hy₀_K⟩
      (((π.continuous.sub continuous_const).norm.pow 2).continuousOn)
    have hyB : y ∈ B := hK_sub hyK
    have hy₀B : y₀ ∈ B := hK_sub hy₀_K
    have hd_a : dist (π y) a ≤ dist (π y₀) a := by
      rw [dist_eq_norm, dist_eq_norm]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hmin hy₀_K)
    have hd_y₀_a : dist (π y₀) a < ρ / 32 := by
      have h1 : dist (π y₀) (π p) < ρ / 64 := by
        rw [dist_eq_norm, ← map_sub]
        exact (L.norm_orthogonalProjectionOnto_apply_le (y₀ - p)).trans_lt
          (by rwa [mem_ball, dist_eq_norm] at hy₀_ball)
      have h2 : dist (π p) a ≤ ρ / 64 := by rw [dist_comm]; exact mem_closedBall.mp ha
      linarith [dist_triangle (π y₀) (π p) a]
    have hy_in : y ∈ ball y₀ (ρ / 8) := by
      rw [mem_ball]
      have h1 := hN.dist_le hy₀B hyB
      linarith [dist_triangle (π y) a (π y₀), dist_comm a (π y₀)]
    have hcone_eq : posTangentConeAt K y = posTangentConeAt (surfaceVarifoldMass V).support y := by
      dsimp only [posTangentConeAt, K]
      exact tangentConeAt_inter_nhds (Metric.closedBall_mem_nhds_of_mem hy_in)
    have hcone_B : posTangentConeAt B y = posTangentConeAt (surfaceVarifoldMass V).support y := by
      dsimp only [posTangentConeAt, B]
      exact tangentConeAt_inter_nhds (isOpen_ball.mem_nhds hyB.2)
    have hT_ex : ∃ T : Submodule ℝ E, Module.finrank ℝ T = 2 ∧
        (T : Set E) ⊆ posTangentConeAt B y := by
      rw [hcone_B]
      have hUy : ball p R_U ∈ 𝓝 y :=
        isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hyB.2)
      exact hweak.exists_plane_le_posTangentConeAt hUy hyB.1 zero_lt_one
        (Filter.eventually_of_mem hUy fun z hz hzs ↦ hden1 z hzs hz)
    refine ⟨y, hyB, SurfaceHeight.min_projection hmin ?_⟩
    rw [hcone_eq, ← hcone_B]
    exact hN.lift hyB hT_ex
  let F : L → E := invFunOn π B
  have hF_mem : ∀ a ∈ closedBall (π p) (ρ / 64), F a ∈ B := fun a ha ↦
    (invFunOn_pos (hcov ha)).1
  have hF_proj : ∀ a ∈ closedBall (π p) (ρ / 64), π (F a) = a := fun a ha ↦
    (invFunOn_pos (hcov ha)).2
  have hF_lip : LipschitzOnWith 2 F (closedBall (π p) (ρ / 64)) := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
    have hd := hN.dist_le (hF_mem b hb) (hF_mem a ha)
    rw [hF_proj a ha, hF_proj b hb] at hd
    simpa using hd
  let u : L → ℝ := fun x ↦ ⟪F (π p + x) - p, ν⟫_ℝ
  have hshift_maps : MapsTo (fun x : L ↦ π p + x)
      (closedBall (0 : L) (ρ / 64)) (closedBall (π p) (ρ / 64)) := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    simpa [mem_closedBall, dist_zero_right] using hx
  refine ⟨u, ?_, ?_⟩
  · have hF_cont : ContinuousOn (fun x : L ↦ F (π p + x) - p) (closedBall (0 : L) (ρ / 64)) :=
      (hF_lip.continuousOn.comp (continuous_const.add continuous_id).continuousOn hshift_maps).sub
        continuousOn_const
    exact hF_cont.inner continuousOn_const
  · intro x hx
    have hmemB : F (π p + x) ∈ B := hF_mem (π p + x) (hshift_maps hx)
    have hproj_eq : π (F (π p + x)) = π p + x := hF_proj (π p + x) (hshift_maps hx)
    have hproj_sub : L.starProjection (F (π p + x) - p) = (x : E) := by
      have h1 : π (F (π p + x) - p) = x := by rw [map_sub, hproj_eq, add_sub_cancel_left]
      exact congrArg Subtype.val h1
    have hdecomp := orthogonal_decomp_of_surfacePlane_normal hdim hL hν_orth hν_norm
      (F (π p + x) - p)
    rw [hproj_sub] at hdecomp
    have hpt_eq : p + (x : E) + u x • ν = F (π p + x) := by
      dsimp only [u]
      rw [add_assoc, ← hdecomp, add_sub_cancel]
    refine ⟨?_, hpt_eq.symm ▸ hmemB.1⟩
    have hinner_orth : ⟪F (π p + x) - p, ν⟫_ℝ = ⟪Lᗮ.starProjection (F (π p + x) - p), ν⟫_ℝ := by
      have hsum := L.starProjection_add_starProjection_orthogonal (F (π p + x) - p)
      conv_lhs => rw [← hsum]
      rw [inner_add_left,
        (Submodule.mem_orthogonal L ν).mp hν_orth _ (L.starProjection_apply_mem _), zero_add]
    dsimp only [u]
    rw [hinner_orth]
    calc |⟪Lᗮ.starProjection (F (π p + x) - p), ν⟫_ℝ|
        ≤ ‖Lᗮ.starProjection (F (π p + x) - p)‖ * ‖ν‖ := abs_real_inner_le_norm _ _
      _ ≤ b₀ * ρ * 1 := mul_le_mul
          (hflat _ hmemB.1 (ball_subset_ball (by linarith) hmemB.2)) hν_norm.le
          (norm_nonneg _) (by positivity)
      _ = b₀ * ρ := mul_one _

end ScaleInvariantGraphExtraction

section FlatnessTransferHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- **Portmanteau flatness transfer `P_star → C_l`**:
if `parabolicSurfaceVarifoldRescale x₀ (s k) C_l → P_star.markedArea` vaguely with
`s k → 0⁺`, and `C_l` satisfies the lower ball mass bound `≥ π * t²` on `ball x₀ R_U`,
then for any `δ_f ∈ (0, 1]`, eventually `‖L_starᗮ.starProjection (w - x₀)‖ < 2 * δ_f * s k`
on `supp ‖C_l‖ ∩ closedBall x₀ (3 * s k)`. -/
private theorem eventually_flat_of_plane_blowup
    {C_l : Measure (SurfaceVarifoldPoint E)} [C_l.Regular]
    {x₀ : E} {R_U : ℝ} {s : ℕ → ℝ}
    {P_star : SurfacePlane E} {L_star : Submodule ℝ E}
    (hL_eq : L_star.starProjection = P_star.val)
    (hs_pos : ∀ k, 0 < s k) (hs_zero : Tendsto s atTop (𝓝 0))
    (hR_U : 0 < R_U)
    (hlow_supp : ∀ w ∈ (surfaceVarifoldMass C_l).support, w ∈ ball x₀ R_U →
      ∀ t : ℝ, 0 < t → ball w t ⊆ ball x₀ R_U →
        ENNReal.ofReal (Real.pi * t ^ 2) ≤ surfaceVarifoldMass C_l (ball w t))
    (hconv : VagueMeasureTendsto
      (fun k ↦ parabolicSurfaceVarifoldRescale x₀ (s k) C_l) atTop P_star.markedArea)
    {δ_f : ℝ} (hδ_f_pos : 0 < δ_f) (hδ_f_le : δ_f ≤ 1) :
    ∀ᶠ k in atTop,
      ∀ w ∈ (surfaceVarifoldMass C_l).support, w ∈ closedBall x₀ (3 * s k) →
        ‖L_starᗮ.starProjection (w - x₀)‖ < 2 * δ_f * s k := by
  let _ : IsFiniteMeasureOnCompacts (surfaceVarifoldMass P_star.markedArea) := by
    have hP : IsFiniteMeasureOnCompacts P_star.markedArea :=
      ⟨fun K hK ↦ by
        obtain ⟨R, hR⟩ := (hK.image continuous_fst).isBounded.subset_ball 0
        let R' : ℝ := max R 1
        calc P_star.markedArea K ≤ P_star.markedArea (Prod.fst ⁻¹' ball (0 : E) R') :=
              measure_mono (fun p hp ↦ ball_subset_ball (le_max_left _ _) (hR ⟨p, hp, rfl⟩))
          _ = P_star.area (ball (0 : E) R') := by
              have hf1 : Measurable (fun y : E ↦ (y, P_star)) := measurable_id.prodMk measurable_const
              rw [SurfacePlane.markedArea,
                Measure.map_apply hf1 (isOpen_ball.measurableSet.preimage measurable_fst)]
              rfl
          _ = ENNReal.ofReal (Real.pi * R' ^ 2) := P_star.area_ball (by positivity)
          _ < ⊤ := ENNReal.ofReal_lt_top⟩
    exact isFiniteMeasureOnCompacts_surfaceVarifoldMass P_star.markedArea
  let _ : ∀ k, IsFiniteMeasureOnCompacts (surfaceVarifoldMass (parabolicSurfaceVarifoldRescale x₀ (s k) C_l)) :=
    fun k ↦ let _ := isFiniteMeasureOnCompacts_parabolicSurfaceVarifoldRescale x₀ (hs_pos k) C_l
      isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  let K_flat : Set E := {w ∈ closedBall (0 : E) 4 | δ_f ≤ ‖L_starᗮ.starProjection w‖}
  have hK_comp : IsCompact K_flat :=
    (isCompact_closedBall (0 : E) 4).inter_right
      (isClosed_le continuous_const L_starᗮ.starProjection.continuous.norm)
  have hK_disj : Disjoint K_flat (surfaceVarifoldMass P_star.markedArea).support := by
    refine Set.disjoint_left.mpr fun w hw hsupp ↦ ?_
    have hm : surfaceVarifoldMass P_star.markedArea = P_star.area := by
      ext B hB
      have hf1 : Measurable (fun y : E ↦ (y, P_star)) := measurable_id.prodMk measurable_const
      rw [surfaceVarifoldMass, Measure.map_apply measurable_fst hB, SurfacePlane.markedArea,
        Measure.map_apply hf1 (measurable_fst hB)]
      rfl
    have hw_not_P : w ∉ {z : E | P_star.val z = z} := by
      intro hPw
      have hw_L : w ∈ L_star := Submodule.starProjection_eq_self_iff.mp (hL_eq ▸ hPw)
      have hproj0 : L_starᗮ.starProjection w = 0 := by
        rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_eq_self_iff.mpr hw_L, sub_self]
      have hw2 := hw.2
      rw [hproj0, norm_zero] at hw2
      linarith
    have hopen_c : IsOpen ({z : E | P_star.val z = z}ᶜ) :=
      (isClosed_eq P_star.val.continuous continuous_id).isOpen_compl
    have hpos : 0 < surfaceVarifoldMass P_star.markedArea ({z : E | P_star.val z = z}ᶜ) :=
      (Measure.mem_support_iff_forall w).mp hsupp _ (hopen_c.mem_nhds hw_not_P)
    have hzero_c : surfaceVarifoldMass P_star.markedArea ({z : E | P_star.val z = z}ᶜ) = 0 := by
      rw [hm, SurfacePlane.area, Measure.restrict_apply hopen_c.measurableSet,
        compl_inter_self, measure_empty]
    exact hpos.ne' hzero_c
  have hev_flat : ∀ᶠ k in atTop,
      surfaceVarifoldMass (parabolicSurfaceVarifoldRescale x₀ (s k) C_l) K_flat <
        ENNReal.ofReal (Real.pi * δ_f ^ 2) :=
    (vague_tendsto_zero_of_isCompact_disjoint_support hconv.surfaceVarifoldMass hK_comp hK_disj).eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity)))
  have hev_s : ∀ᶠ k in atTop, 4 * s k < R_U :=
    (by simpa using hs_zero.const_mul 4 : Tendsto (fun k ↦ 4 * s k) atTop (𝓝 0)).eventually
      (gt_mem_nhds hR_U)
  filter_upwards [hev_flat, hev_s] with k hk_flat hk_s w hw_supp hw_cb
  by_contra hbad
  push Not at hbad
  let w_res : E := (s k)⁻¹ • (w - x₀)
  have hw_res_n : ‖w_res‖ ≤ 3 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hs_pos k).le)]
    have h1 := mem_closedBall.mp hw_cb
    rw [dist_eq_norm] at h1
    calc (s k)⁻¹ * ‖w - x₀‖ ≤ (s k)⁻¹ * (3 * s k) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (hs_pos k).le)
      _ = 3 := by field_simp [(hs_pos k).ne']
  have hball_sub_K : ball w_res δ_f ⊆ K_flat := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall, dist_zero_right]
      have := norm_add_le (z - w_res) w_res
      rw [sub_add_cancel] at this
      linarith
    · have hproj_w : 2 * δ_f ≤ ‖L_starᗮ.starProjection w_res‖ := by
        rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hs_pos k).le)]
        calc 2 * δ_f = (s k)⁻¹ * (2 * δ_f * s k) := by field_simp [(hs_pos k).ne']
          _ ≤ (s k)⁻¹ * ‖L_starᗮ.starProjection (w - x₀)‖ :=
              mul_le_mul_of_nonneg_left hbad (inv_nonneg.mpr (hs_pos k).le)
      have hlip : ‖L_starᗮ.starProjection (z - w_res)‖ ≤ ‖z - w_res‖ :=
        L_starᗮ.norm_starProjection_apply_le _
      have htri := norm_sub_norm_le (L_starᗮ.starProjection w_res) (L_starᗮ.starProjection (w_res - z))
      have heq : L_starᗮ.starProjection w_res - L_starᗮ.starProjection (w_res - z) =
          L_starᗮ.starProjection z := by rw [← map_sub]; congr 1; abel
      rw [heq] at htri
      have hsym : ‖L_starᗮ.starProjection (w_res - z)‖ = ‖L_starᗮ.starProjection (z - w_res)‖ := by
        rw [show w_res - z = -(z - w_res) by abel, map_neg, norm_neg]
      linarith
  have hw_sub_U : ball w (s k * δ_f) ⊆ ball x₀ R_U := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz ⊢
    have h1 := mem_closedBall.mp hw_cb
    rw [dist_eq_norm] at h1
    have := norm_add_le (z - w) (w - x₀)
    rw [show z - w + (w - x₀) = z - x₀ by abel] at this
    nlinarith [hs_pos k]
  have hlow_C := hlow_supp w hw_supp (hw_sub_U (mem_ball_self (mul_pos (hs_pos k) hδ_f_pos)))
    (s k * δ_f) (mul_pos (hs_pos k) hδ_f_pos) hw_sub_U
  have hlow_D : ENNReal.ofReal (Real.pi * δ_f ^ 2) ≤
      surfaceVarifoldMass (parabolicSurfaceVarifoldRescale x₀ (s k) C_l) (ball w_res δ_f) := by
    rw [surfaceVarifoldMass_parabolicSurfaceVarifoldRescale_ball x₀ w_res (hs_pos k),
      show x₀ + s k • w_res = w by dsimp only [w_res]; rw [smul_inv_smul₀ (hs_pos k).ne', add_sub_cancel]]
    calc ENNReal.ofReal (Real.pi * δ_f ^ 2)
        = ENNReal.ofReal ((s k)⁻¹ ^ 2) * ENNReal.ofReal (Real.pi * (s k * δ_f) ^ 2) := by
          rw [← ENNReal.ofReal_mul (sq_nonneg _)]; congr 1; field_simp [(hs_pos k).ne']
      _ ≤ ENNReal.ofReal ((s k)⁻¹ ^ 2) * surfaceVarifoldMass C_l (ball w (s k * δ_f)) :=
          mul_le_mul_of_nonneg_left hlow_C bot_le
  exact not_lt.mpr (hlow_D.trans (measure_mono hball_sub_K)) hk_flat

/-- **Portmanteau flatness & center-hit back-transfer `C_l → V n`**:
given `parabolicSurfaceVarifoldRescale q (r n) (V n) → C_l` vaguely with `r n → 0⁺`,
`V n` weak static shrinkers on `ball (q + r n • x₀) (r n * R_U)` with unit density
at support points, `x₀ ∈ supp ‖C_l‖`, and flatness `‖L_starᗮ.starProjection (w - x₀)‖ < δ_g`
on `supp ‖C_l‖ ∩ closedBall x₀ (3 * s₀)`, eventually for all large `n`:
1. `‖L_starᗮ.starProjection (z - (q + r n • x₀))‖ ≤ 2 * δ_g * r n` on
   `supp ‖V n‖ ∩ ball (q + r n • x₀) (2 * (s₀ * r n))`, and
2. `∃ y₀ ∈ supp ‖V n‖, y₀ ∈ ball (q + r n • x₀) ((s₀ * r n) / 64)`. -/
private theorem eventually_flat_and_center_hit_of_vague_limit
    {V : ℕ → Measure (SurfaceVarifoldPoint E)} [∀ n, (V n).Regular]
    {C_l : Measure (SurfaceVarifoldPoint E)} [C_l.Regular]
    {q x₀ : E} {r : ℕ → ℝ} {R_U s₀ δ_g : ℝ}
    {L_star : Submodule ℝ E}
    (hr_pos : ∀ n, 0 < r n) (hr_zero : Tendsto r atTop (𝓝 0))
    (hs₀_pos : 0 < s₀) (hs₀_lt : 4 * s₀ < R_U)
    (hδ_g_pos : 0 < δ_g) (hδ_g_le : δ_g ≤ s₀ / 4)
    (hweak : ∀ n, IsWeakStaticSurfaceShrinkerOn (V n) (ball (q + r n • x₀) (r n * R_U)))
    (hden1 : ∀ n, ∀ z ∈ (surfaceVarifoldMass (V n)).support,
      z ∈ ball (q + r n • x₀) (r n * R_U) →
        Tendsto (fun t : ℝ ↦ (surfaceVarifoldMass (V n)).real (ball z t) / (Real.pi * t ^ 2))
          (𝓝[>] 0) (𝓝 1))
    (hconv : VagueMeasureTendsto (fun n ↦ parabolicSurfaceVarifoldRescale q (r n) (V n)) atTop C_l)
    (hx₀_supp : x₀ ∈ (surfaceVarifoldMass C_l).support)
    (hflat_C : ∀ w ∈ (surfaceVarifoldMass C_l).support, w ∈ closedBall x₀ (3 * s₀) →
      ‖L_starᗮ.starProjection (w - x₀)‖ < δ_g) :
    ∀ᶠ n in atTop,
      (∀ z ∈ (surfaceVarifoldMass (V n)).support, z ∈ ball (q + r n • x₀) (2 * (s₀ * r n)) →
        ‖L_starᗮ.starProjection (z - (q + r n • x₀))‖ ≤ 2 * δ_g * r n) ∧
      ∃ y₀ ∈ (surfaceVarifoldMass (V n)).support, y₀ ∈ ball (q + r n • x₀) ((s₀ * r n) / 64) := by
  let _ : IsFiniteMeasureOnCompacts (surfaceVarifoldMass C_l) :=
    isFiniteMeasureOnCompacts_surfaceVarifoldMass C_l
  let _ : ∀ n, IsFiniteMeasureOnCompacts
      (surfaceVarifoldMass (parabolicSurfaceVarifoldRescale q (r n) (V n))) :=
    fun n ↦ let _ := isFiniteMeasureOnCompacts_parabolicSurfaceVarifoldRescale q (hr_pos n) (V n)
      isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  let K₁ : Set E := {w ∈ closedBall x₀ (3 * s₀) | δ_g ≤ ‖L_starᗮ.starProjection (w - x₀)‖}
  have hK₁_comp : IsCompact K₁ :=
    (isCompact_closedBall x₀ (3 * s₀)).inter_right
      (isClosed_le continuous_const ((L_starᗮ.starProjection.continuous.comp
        (continuous_id.sub continuous_const)).norm))
  have hK₁_disj : Disjoint K₁ (surfaceVarifoldMass C_l).support :=
    Set.disjoint_left.mpr fun w hw hsupp ↦ not_lt.mpr hw.2 (hflat_C w hsupp hw.1)
  have hev_K₁ : ∀ᶠ n in atTop,
      surfaceVarifoldMass (parabolicSurfaceVarifoldRescale q (r n) (V n)) K₁ <
        ENNReal.ofReal ((Real.pi / 2) * δ_g ^ 2) :=
    (vague_tendsto_zero_of_isCompact_disjoint_support hconv.surfaceVarifoldMass
      hK₁_comp hK₁_disj).eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity)))
  have hev_exp : ∀ᶠ n in atTop,
      (1 / 2 : ℝ) < 1 / Real.exp (((‖q + r n • x₀‖ + 1) / 2) * (r n * (2 * s₀))) := by
    have h1 : Tendsto (fun n ↦ ‖q + r n • x₀‖) atTop (𝓝 ‖q‖) := by
      have := ((tendsto_const_nhds (x := q)).add (hr_zero.smul (tendsto_const_nhds (x := x₀)))).norm
      simpa using this
    have h2 : Tendsto (fun n ↦ 1 / Real.exp (((‖q + r n • x₀‖ + 1) / 2) * (r n * (2 * s₀))))
        atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).div (((h1.add_const 1).div_const 2).mul
        (hr_zero.mul_const (2 * s₀))).rexp (Real.exp_pos _).ne'
      simpa [Pi.div_def] using h
    exact h2.eventually (lt_mem_nhds (by norm_num))
  have hev_r : ∀ᶠ n in atTop, r n * R_U < 1 :=
    (by simpa using hr_zero.mul_const R_U : Tendsto (fun n ↦ r n * R_U) atTop (𝓝 0)).eventually
      (gt_mem_nhds (by norm_num))
  have hcenter_pos : 0 < surfaceVarifoldMass C_l (ball x₀ (s₀ / 64)) :=
    Metric.nhds_basis_ball.mem_measureSupport.mp hx₀_supp (s₀ / 64) (by positivity)
  have hev_center : ∀ᶠ n in atTop,
      0 < surfaceVarifoldMass (parabolicSurfaceVarifoldRescale q (r n) (V n)) (ball x₀ (s₀ / 64)) :=
    eventually_measure_open_gt_of_vague_tendsto' hconv.surfaceVarifoldMass isOpen_ball hcenter_pos
  filter_upwards [hev_K₁, hev_exp, hev_r, hev_center] with n hn_K₁ hn_exp hn_r hn_center
  constructor
  · intro z hz_supp hz_ball
    by_contra hbad
    push Not at hbad
    let z_res : E := (r n)⁻¹ • (z - q)
    have hz_x₀ : ‖z_res - x₀‖ < 2 * s₀ := by
      have heq : z_res - x₀ = (r n)⁻¹ • (z - (q + r n • x₀)) := by
        dsimp only [z_res]
        rw [smul_sub, smul_sub, smul_add, inv_smul_smul₀ (hr_pos n).ne']; abel
      rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hr_pos n).le)]
      have h1 := mem_ball.mp hz_ball
      rw [dist_eq_norm] at h1
      calc (r n)⁻¹ * ‖z - (q + r n • x₀)‖ < (r n)⁻¹ * (2 * (s₀ * r n)) :=
            mul_lt_mul_of_pos_left h1 (inv_pos.mpr (hr_pos n))
        _ = 2 * s₀ := by field_simp [(hr_pos n).ne']
    have hball_sub_K₁ : ball z_res δ_g ⊆ K₁ := by
      intro w hw
      rw [mem_ball, dist_eq_norm] at hw
      refine ⟨?_, ?_⟩
      · rw [mem_closedBall, dist_eq_norm]
        have heq : w - x₀ = (w - z_res) + (z_res - x₀) := by abel
        rw [heq]
        calc ‖(w - z_res) + (z_res - x₀)‖ ≤ ‖w - z_res‖ + ‖z_res - x₀‖ := norm_add_le _ _
          _ ≤ δ_g + 2 * s₀ := by linarith
          _ ≤ 3 * s₀ := by linarith
      · have hproj_z : 2 * δ_g < ‖L_starᗮ.starProjection (z_res - x₀)‖ := by
          have heq : z_res - x₀ = (r n)⁻¹ • (z - (q + r n • x₀)) := by
            dsimp only [z_res]
            rw [smul_sub, smul_sub, smul_add, inv_smul_smul₀ (hr_pos n).ne']; abel
          rw [heq, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hr_pos n).le)]
          calc 2 * δ_g = (r n)⁻¹ * (2 * δ_g * r n) := by field_simp [(hr_pos n).ne']
            _ < (r n)⁻¹ * ‖L_starᗮ.starProjection (z - (q + r n • x₀))‖ :=
                mul_lt_mul_of_pos_left hbad (inv_pos.mpr (hr_pos n))
        have hproj_wz : ‖L_starᗮ.starProjection (w - z_res)‖ ≤ δ_g :=
          (L_starᗮ.norm_starProjection_apply_le _).trans hw.le
        have heq : z_res - x₀ = (w - x₀) - (w - z_res) := by abel
        have htri : ‖L_starᗮ.starProjection (z_res - x₀)‖ ≤
            ‖L_starᗮ.starProjection (w - x₀)‖ + ‖L_starᗮ.starProjection (w - z_res)‖ := by
          rw [heq, map_sub]; exact norm_sub_le _ _
        linarith
    have hball_sub_2 : ball z (r n * (2 * δ_g)) ⊆ ball (q + r n • x₀) (r n * R_U) := by
      intro w hw
      rw [mem_ball, dist_eq_norm] at hw ⊢
      have h1 := mem_ball.mp hz_ball
      rw [dist_eq_norm] at h1
      have heq : w - (q + r n • x₀) = (w - z) + (z - (q + r n • x₀)) := by abel
      rw [heq]
      calc ‖(w - z) + (z - (q + r n • x₀))‖ ≤ ‖w - z‖ + ‖z - (q + r n • x₀)‖ := norm_add_le _ _
        _ < r n * (2 * δ_g) + 2 * (s₀ * r n) := add_lt_add hw h1
        _ ≤ r n * R_U := by nlinarith [hr_pos n]
    have hz_in_U : z ∈ ball (q + r n • x₀) (r n * R_U) :=
      hball_sub_2 (mem_ball_self (mul_pos (hr_pos n) (by positivity)))
    have hcorr := (hweak n).density_le_corrected_ratio hball_sub_2
      (by exact (mul_le_mul_of_nonneg_left (by linarith : 2 * δ_g ≤ R_U) (hr_pos n).le).trans hn_r.le)
      (hden1 n z hz_supp hz_in_U)
      ⟨mul_pos (hr_pos n) hδ_g_pos,
        mul_lt_mul_of_pos_left (by linarith [hδ_g_pos] : δ_g < 2 * δ_g) (hr_pos n)⟩
    have hball_eq : (surfaceVarifoldMass (V n)).real (ball z (r n * δ_g)) /
        (Real.pi * (r n * δ_g) ^ 2) =
        (surfaceVarifoldMass (parabolicSurfaceVarifoldRescale q (r n) (V n))).real (ball z_res δ_g) /
          (Real.pi * δ_g ^ 2) := by
      rw [Measure.real, Measure.real,
        surfaceVarifoldMass_parabolicRescale_apply q (hr_pos n) isOpen_ball.measurableSet,
        preimage_ball_parabolicRescale q z_res (hr_pos n),
        show q + r n • z_res = z by dsimp only [z_res]; rw [smul_inv_smul₀ (hr_pos n).ne', add_sub_cancel],
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)]
      field_simp [(hr_pos n).ne', Real.pi_ne_zero]
    rw [hball_eq] at hcorr
    have hnorm_z_le : ‖z‖ ≤ ‖q + r n • x₀‖ + 1 := by
      have h1 := mem_ball.mp hz_in_U
      rw [dist_eq_norm] at h1
      have htri := norm_add_le (z - (q + r n • x₀)) (q + r n • x₀)
      rw [sub_add_cancel] at htri
      linarith
    have hexp_le : Real.exp (((‖z‖ + 1) / 2) * (r n * δ_g)) ≤
        Real.exp (((‖q + r n • x₀‖ + 1) / 2) * (r n * (2 * s₀))) := by
      refine Real.exp_le_exp.mpr ?_
      have hz1 : (‖z‖ + 1) / 2 ≤ ‖q + r n • x₀‖ + 1 := by linarith [norm_nonneg (q + r n • x₀)]
      have hδ1 : δ_g ≤ s₀ := by linarith
      calc ((‖z‖ + 1) / 2) * (r n * δ_g)
          ≤ (‖q + r n • x₀‖ + 1) * (r n * s₀) :=
            mul_le_mul hz1 (mul_le_mul_of_nonneg_left hδ1 (hr_pos n).le)
              (mul_nonneg (hr_pos n).le hδ_g_pos.le) (by positivity)
        _ = ((‖q + r n • x₀‖ + 1) / 2) * (r n * (2 * s₀)) := by ring
    have hhalf_le : (1 / 2 : ℝ) <
        (surfaceVarifoldMass (parabolicSurfaceVarifoldRescale q (r n) (V n))).real (ball z_res δ_g) /
          (Real.pi * δ_g ^ 2) := by
      have hexp_pos : 0 < Real.exp (((‖q + r n • x₀‖ + 1) / 2) * (r n * (2 * s₀))) := Real.exp_pos _
      refine hn_exp.trans_le ?_
      rw [div_le_iff₀ hexp_pos]
      rw [mul_comm] at hcorr
      exact hcorr.trans (mul_le_mul_of_nonneg_left hexp_le
        (div_nonneg ENNReal.toReal_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg δ_g))))
    have hlow_K₁ : ENNReal.ofReal ((Real.pi / 2) * δ_g ^ 2) ≤
        surfaceVarifoldMass (parabolicSurfaceVarifoldRescale q (r n) (V n)) K₁ := by
      have hfin_b : surfaceVarifoldMass (parabolicSurfaceVarifoldRescale q (r n) (V n)) (ball z_res δ_g) ≠ ⊤ :=
        ((measure_mono hball_sub_K₁).trans_lt (hn_K₁.trans ENNReal.ofReal_lt_top)).ne
      refine le_trans ?_ (measure_mono hball_sub_K₁)
      rw [← ENNReal.ofReal_toReal hfin_b]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [lt_div_iff₀ (by positivity [hδ_g_pos]), Measure.real] at hhalf_le
      exact (show (Real.pi / 2) * δ_g ^ 2 = (1 / 2) * (Real.pi * δ_g ^ 2) by ring).symm ▸ hhalf_le.le
    exact not_lt.mpr hlow_K₁ hn_K₁
  · have hmass_V : 0 < surfaceVarifoldMass (V n) (ball (q + r n • x₀) ((s₀ * r n) / 64)) := by
      rw [surfaceVarifoldMass_parabolicRescale_apply q (hr_pos n) isOpen_ball.measurableSet,
        preimage_ball_parabolicRescale q x₀ (hr_pos n),
        show r n * (s₀ / 64) = (s₀ * r n) / 64 by ring] at hn_center
      exact pos_of_mul_pos_right hn_center (by positivity)
    by_contra hnone
    push Not at hnone
    have hzero : surfaceVarifoldMass (V n) (ball (q + r n • x₀) ((s₀ * r n) / 64)) = 0 :=
      measure_mono_null (t := ((surfaceVarifoldMass (V n)).support)ᶜ)
        (fun z hz hzs ↦ hnone z hzs hz) Measure.measure_compl_support
    exact hmass_V.ne' hzero

end FlatnessTransferHelpers

section SinglePlaneSpatialTangent

set_option maxHeartbeats 800000 in
/-- **3D Single-Plane Spatial Tangent Cone Theorem** (Ilmanen 1995, Theorem 2):
For any Gaussian blow-up `W` of globally embedded mean curvature flow slices in
`dim E = 3`, every spatial tangent cone `C_W` at any support point
`q ∈ (ν (-1)).support` is a single 2-plane `P₀` with positive integer
multiplicity `N₀`: `C_W = (N₀ : ℝ≥0∞) • P₀.markedArea` and `θ₀ = N₀`. -/
public theorem single_plane_spatial_tangent_of_embedded_3d
    {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : ℝ × M → E} {σ : ℝ → Measure M} {μ : ℝ → Measure E} {y : E} {T : ℝ}
    {k t : ℕ → ℝ} {S : ℕ → ProperImmersedSurfaceSlice M E} {ν : ℝ → Measure E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E} {P : ℝ → E → SurfacePlane E}
    {d C : ℝ} {B : ℝ → ℝ}
    (hdim : Module.finrank ℝ E = 3)
    (h : HasIntegralGaussianBlowup μ y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F σ y T k t S W (ν (-1)) Λ C B)
    (hInj : ∀ j, Injective (S j).position)
    {q : E} (hq : q ∈ (ν (-1)).support)
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hzero : Tendsto r atTop (𝓝 0))
    {C_W : Measure (SurfaceVarifoldPoint E)} [C_W.Regular]
    (hconv : VagueMeasureTendsto (fun n ↦ parabolicSurfaceVarifoldRescale q (r n) W) atTop C_W)
    {θ₀ : ℝ} (hsum : IsIntegralPlaneSum C_W θ₀) (hCW_ne : C_W ≠ 0) :
    ∃ (P₀ : SurfacePlane E) (N₀ : ℕ),
      0 < N₀ ∧ C_W = (N₀ : ℝ≥0∞) • P₀.markedArea ∧ θ₀ = (N₀ : ℝ) := by
  classical
  let _ : W.Regular := h.2.1
  have _ : q ∈ (surfaceVarifoldMass W).support := by rwa [h.2.2.2.1]
  -- Extract the smooth embedded regular locus outside a discrete concentration set `Q`.
  obtain ⟨ε_reg, ⟨Q, hQ, hreg_all⟩, _⟩ :=
    ((h.embedded_regular_locus_smooth hdim hsel hInj).and self_mem_nhdsWithin).exists
  obtain ⟨r₁, hr₁_pos, hr₁_disj⟩ :=
    exists_isolating_radius_of_locally_finite q (fun R hR ↦ (hQ.2.2.2.2.2.1 R hR).1)
  have hΛ_fin : Λ (ball q r₁) ≠ ⊤ := by
    have hsub : ball q r₁ ⊆ closedBall (0 : E) (‖q‖ + r₁) := fun z hz ↦ by
      rw [mem_closedBall, dist_zero_right]
      have h1 : ‖z - q‖ < r₁ := by rwa [mem_ball, dist_eq_norm] at hz
      have htri := norm_add_le (z - q) q
      rw [sub_add_cancel] at htri
      linarith
    exact ((measure_mono hsub).trans (hsel.2.2.2.1 (‖q‖ + r₁) (by positivity)) |>.trans_lt
      ENNReal.ofReal_lt_top).ne
  have hSmooth : ∀ i, ContMDiff IP 𝓘(ℝ, E) ∞ (S i).position :=
    fun i ↦ (hsel.1.2.2.2.1 i).2.2.2.2.1
  have hV : VagueMeasureTendsto (fun i ↦ (S i).varifold) atTop W := hsel.1.2.2.2.2.1
  have hDef : ∀ R, 0 < R → Tendsto (fun i ↦ (S i).defectEnergy 1 R) atTop (𝓝 0) :=
    hsel.1.unit_defect
  have hΛ : VagueMeasureTendsto (fun i ↦ (S i).curvatureEnergyMeasure) atTop Λ :=
    hsel.1.2.2.2.2.2.2.1
  have hW_int : ∀ z ∈ (surfaceVarifoldMass W).support, z ∈ ball q (2 * r₁) \ {q} →
      ∃ n : ℕ, Tendsto (fun s : ℝ ↦ (surfaceVarifoldMass W).real (ball z s) / (Real.pi * s ^ 2))
        (𝓝[>] 0) (𝓝 (n : ℝ)) := by
    intro z hz _
    obtain ⟨⟨n, _, hn_eq⟩, hlim, _⟩ := h.2.2.2.2.2.2.1 z hz
    exact ⟨n, hn_eq ▸ hlim⟩
  -- Reduce to ruling out two distinct intersecting planes `P₁ ≠ P₂` in `C_W`.
  refine exists_single_plane_of_no_macro_intersection_3d hdim hsum hCW_ne ?_
  intro P₁ P₂ L₁ L₂ x₀ hPne hL₁ hL₂ hP₁ hP₂ hx₀₁ hx₀₂ hx₀_norm hsupp₁ hsupp₂
  rintro ⟨F_pl, n_Q, m₀, a₀, hCW_eq, hP₁F, hP₂F, hm₀_ge, ha₀, hMass⟩
  have hm₀_pos : 0 < m₀ := by omega
  have hLne : L₁ ≠ L₂ := fun hEq ↦ hPne (Subtype.ext (hP₁.symm.trans (hEq ▸ hP₂)))
  have hfix₁ : P₁.val x₀ = x₀ := by rw [← hP₁]; exact Submodule.starProjection_eq_self_iff.mpr hx₀₁
  have hfix₂ : P₂.val x₀ = x₀ := by rw [← hP₂]; exact Submodule.starProjection_eq_self_iff.mpr hx₀₂
  have hn_pos_of_supp : ∀ P_0 ∈ F_pl, (∃ x, (x, P_0) ∈ C_W.support) → 1 ≤ n_Q P_0 := by
    intro P_0 hPF ⟨x, hx⟩
    by_contra hnot
    have h0 : n_Q P_0 = 0 := by omega
    let F' : Finset (SurfacePlane E) := F_pl.erase P_0
    have hopen : IsOpen ((Set.univ : Set E) ×ˢ (F'ᶜ : Set (SurfacePlane E))) :=
      isOpen_univ.prod F'.finite_toSet.isClosed.isOpen_compl
    have hx_in : (x, P_0) ∈ (Set.univ : Set E) ×ˢ (F'ᶜ : Set (SurfacePlane E)) :=
      ⟨trivial, by simp [F']⟩
    have hpos : 0 < C_W ((Set.univ : Set E) ×ˢ (F'ᶜ : Set (SurfacePlane E))) :=
      (Measure.mem_support_iff_forall (x, P_0)).mp hx _ (hopen.mem_nhds hx_in)
    have hzero_m : C_W ((Set.univ : Set E) ×ˢ (F'ᶜ : Set (SurfacePlane E))) = 0 := by
      rw [hCW_eq, sum_apply]
      refine Finset.sum_eq_zero fun Q hQ ↦ ?_
      by_cases hQP : Q = P_0
      · subst hQP; simp [h0]
      · have hf1 : Measurable (fun z : E ↦ (z, Q)) := measurable_id.prodMk measurable_const
        rw [smul_apply, smul_eq_mul, SurfacePlane.markedArea,
          Measure.map_apply hf1 hopen.measurableSet]
        have hemp : (fun z : E ↦ (z, Q)) ⁻¹' ((Set.univ : Set E) ×ˢ (F'ᶜ : Set (SurfacePlane E))) = ∅ := by
          ext z; simp [F', hQ, hQP]
        rw [hemp, measure_empty, mul_zero]
    exact hpos.ne' hzero_m
  have hn₁ : 1 ≤ n_Q P₁ := hn_pos_of_supp P₁ hP₁F hsupp₁
  have hn₂ : 1 ≤ n_Q P₂ := hn_pos_of_supp P₂ hP₂F hsupp₂
  -- Choose `η_H` small enough for both `m₀ * η_H < 1` and `SurfaceHeight.Disk` (`3 * η_H ≤ s³ / 32`).
  let s_ht : ℝ := 1 / 8192
  let η_H : ℝ := min (1 / (2 * (m₀ : ℝ))) (s_ht ^ 3 / 96)
  have hη_pos : 0 < η_H := lt_min (by positivity) (by dsimp only [s_ht]; positivity)
  have hη_le : η_H ≤ 1 := (min_le_right _ _).trans (by dsimp only [s_ht]; norm_num)
  have hη_small : (m₀ : ℝ) * η_H < 1 := by
    have h1 : η_H ≤ 1 / (2 * (m₀ : ℝ)) := min_le_left _ _
    have hm_pos_r : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast hm₀_pos
    calc (m₀ : ℝ) * η_H ≤ (m₀ : ℝ) * (1 / (2 * (m₀ : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 hm_pos_r.le
      _ = 1 / 2 := by field_simp [hm_pos_r.ne']
      _ < 1 := by norm_num
  have h3η_le : 3 * η_H ≤ s_ht ^ 3 / 32 := by
    have h1 : η_H ≤ s_ht ^ 3 / 96 := min_le_right _ _
    linarith
  -- Extract macroscopic weak unit-density components `V n` and their subsequential limits `C l`.
  obtain ⟨δ_in, hδ_in, hev_V⟩ := macro_unit_components_weak_with_unit_density_along_seq
    hr₁_pos hΛ_fin hr hzero hx₀_norm ha₀ hm₀_pos hη_pos hη_le hη_small
    hSmooth hV hDef hΛ hconv hMass hW_int
  obtain ⟨N₀, hN₀⟩ := hev_V.exists_forall_of_atTop
  let r' : ℕ → ℝ := fun n ↦ r (n + N₀)
  have hr' : ∀ n, 0 < r' n := fun n ↦ hr (n + N₀)
  have ht' : VagueMeasureTendsto (fun n ↦ parabolicSurfaceVarifoldRescale q (r' n) W) atTop C_W :=
    hconv.comp (tendsto_add_atTop_nat N₀)
  choose V₀ hV₀_sum hV₀_weak hV₀_ub hV₀_den1 _ using fun n ↦ hN₀ (n + N₀) (Nat.le_add_left N₀ n)
  obtain ⟨C_lim, ψ, hψ, hCr, hConv_C, hCub⟩ :=
    rescaled_macro_components_subseq_limit hr' ha₀.1 hδ_in.1 hη_pos ht' hV₀_sum hV₀_ub
  let φ : ℕ → ℕ := fun n ↦ ψ n + N₀
  have hφ : StrictMono φ := fun _ _ hab ↦ Nat.add_lt_add_right (hψ hab) N₀
  let R_U : ℝ := a₀ * δ_in
  have hR_U_pos : 0 < R_U := mul_pos ha₀.1 hδ_in.1
  let V : ℕ → Fin m₀ → Measure (SurfaceVarifoldPoint E) := fun n ↦ V₀ (ψ n)
  let _ : ∀ l, (C_lim l).Regular := hCr
  have hrad_eq : ∀ n, a₀ * r' (ψ n) * δ_in = r (φ n) * R_U := fun n ↦ by
    dsimp only [r', φ, R_U]; ring
  have hsum_V : ∀ n, IsLocalComponentSum W (V n) (ball (q + r (φ n) • x₀) (r (φ n) * R_U)) :=
    fun n ↦ by rw [← hrad_eq n]; exact hV₀_sum (ψ n)
  have hweak_V : ∀ n l, IsWeakStaticSurfaceShrinkerOn (V n l)
      (ball (q + r (φ n) • x₀) (r (φ n) * R_U)) :=
    fun n l ↦ by rw [← hrad_eq n]; exact hV₀_weak (ψ n) l
  have hub_V : ∀ n l, ∀ z ∈ closedBall (q + r (φ n) • x₀) (r (φ n) * R_U),
      ∀ s ∈ Ioc (0 : ℝ) (r (φ n) * R_U),
        (surfaceVarifoldMass (V n l)).real (ball z s) ≤ Real.pi * (1 + η_H) * s ^ 2 :=
    fun n l ↦ by rw [← hrad_eq n]; exact hV₀_ub (ψ n) l
  have hden1_V : ∀ n l, ∀ z ∈ (surfaceVarifoldMass (V n l)).support,
      z ∈ ball (q + r (φ n) • x₀) (r (φ n) * R_U) →
        Tendsto (fun s : ℝ ↦ (surfaceVarifoldMass (V n l)).real (ball z s) / (Real.pi * s ^ 2))
          (𝓝[>] 0) (𝓝 1) :=
    fun n l ↦ by rw [← hrad_eq n]; exact hV₀_den1 (ψ n) l
  have hrφ_pos : ∀ n, 0 < r (φ n) := fun n ↦ hr (φ n)
  have hrφ_zero : Tendsto (fun n ↦ r (φ n)) atTop (𝓝 0) := hzero.comp hφ.tendsto_atTop
  have hsum_eq : C_W.restrict (Prod.fst ⁻¹' ball x₀ R_U) =
      ∑ l, (C_lim l).restrict (Prod.fst ⁻¹' ball x₀ R_U) :=
    rescaled_component_sum_eq_restrict hrφ_pos (hconv.comp hφ.tendsto_atTop) hConv_C hsum_V
  have hη_small' : ((m₀ : ℝ) - 1) * η_H < 1 := by linarith
  have hClow_pigeon := macro_components_sum_ball_mass_bounds hη_pos hη_small' hsum_eq
    (fun s hs ↦ hMass s ⟨hs.1, by nlinarith [hs.2, hδ_in.2, ha₀.1]⟩)
    (fun l s hs ↦ hCub l x₀ (mem_closedBall_self hR_U_pos.le) s hs)
  have hC_stat : ∀ l, ∀ Y : E → E, ContDiff ℝ 1 Y → HasCompactSupport Y →
      tsupport Y ⊆ ball x₀ R_U → surfaceVarifoldFirstVariation (C_lim l) Y = 0 := by
    intro l Y hY hYc hYS
    let _ : ∀ n, (V n l).Regular := fun n ↦ (hsum_V n).1 l
    exact firstVariation_eq_zero_of_rescaled_weak_limits hrφ_pos hrφ_zero (fun n ↦ hweak_V n l)
      (hConv_C l) hY hYc hYS
  have hC_mono : ∀ l, ∀ w ∈ ball x₀ R_U, ∀ R : ℝ, ball w R ⊆ ball x₀ R_U →
      ∀ s₁ s₂ : ℝ, 0 < s₁ → s₁ < s₂ → s₂ ≤ R →
        (surfaceVarifoldMass (C_lim l)).real (ball w s₁) / (Real.pi * s₁ ^ 2) ≤
          (surfaceVarifoldMass (C_lim l)).real (ball w s₂) / (Real.pi * s₂ ^ 2) := by
    intro l w _hw R hSub s₁ s₂ hs₁ hs₁₂ hs₂
    let _ : ∀ n, (V n l).Regular := fun n ↦ (hsum_V n).1 l
    exact limit_ball_ratio_mono_on hrφ_pos hrφ_zero (fun n ↦ hweak_V n l) (hConv_C l)
      hSub hs₁ hs₁₂ hs₂
  have hC_low_supp : ∀ l, ∀ w ∈ (surfaceVarifoldMass (C_lim l)).support, w ∈ ball x₀ R_U →
      ∀ s : ℝ, 0 < s → ball w s ⊆ ball x₀ R_U →
        ENNReal.ofReal (Real.pi * s ^ 2) ≤ surfaceVarifoldMass (C_lim l) (ball w s) := by
    intro l w hw hw_in s hs hSub
    let _ : ∀ n, (V n l).Regular := fun n ↦ (hsum_V n).1 l
    obtain ⟨χ_w, w_seq, hχ_w, hw_tend, hw_supp⟩ :=
      exists_moving_support_subseq_of_vague_tendsto hrφ_pos (hConv_C l) hw
    let _ : ∀ k, (V (χ_w k) l).Regular := fun k ↦ (hsum_V (χ_w k)).1 l
    have hlow_k : ∀ k, ∀ z ∈ (surfaceVarifoldMass (V (χ_w k) l)).support,
        z ∈ ball (q + r (φ (χ_w k)) • x₀) (r (φ (χ_w k)) * R_U) →
          ∃ d_z : ℝ, Real.pi ≤ d_z ∧
            Tendsto (fun t ↦ (surfaceVarifoldMass (V (χ_w k) l)).real (ball z t) / t ^ 2)
              (𝓝[>] 0) (𝓝 d_z) := by
      intro k z hzs hzb
      have hden := hden1_V (χ_w k) l z hzs hzb
      refine ⟨Real.pi, le_rfl, ?_⟩
      have := hden.const_mul Real.pi
      rw [mul_one] at this
      refine this.congr fun t ↦ ?_
      field_simp [Real.pi_ne_zero]
    exact (limit_lower_ball_mass_of_moving_support
      (fun k ↦ hrφ_pos (χ_w k)) (hrφ_zero.comp hχ_w.tendsto_atTop)
      (fun k ↦ hweak_V (χ_w k) l) hlow_k
      ((hConv_C l).comp hχ_w.tendsto_atTop) hw_tend hw_supp hw_in).2 s hs hSub
  have hC_x₀_den : ∀ l, x₀ ∈ (surfaceVarifoldMass (C_lim l)).support ∧
      Tendsto (fun s : ℝ ↦ (surfaceVarifoldMass (C_lim l)).real (ball x₀ s) / (Real.pi * s ^ 2))
        (𝓝[>] 0) (𝓝 1) := by
    have hx₀_supp : ∀ l, x₀ ∈ (surfaceVarifoldMass (C_lim l)).support := by
      intro l
      rw [Metric.nhds_basis_ball.mem_measureSupport]
      intro s hs
      let s' := min s (R_U / 2)
      have hs'_pos : 0 < s' := lt_min hs (half_pos hR_U_pos)
      have hs'_mem : s' ∈ Ioo (0 : ℝ) R_U :=
        ⟨hs'_pos, (min_le_right _ _).trans_lt (half_lt_self hR_U_pos)⟩
      have hlow := hClow_pigeon l s' hs'_mem
      exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by
        have : 0 < 1 - ((m₀ : ℝ) - 1) * η_H := by linarith
        positivity)) (hlow.trans (measure_mono (ball_subset_ball (min_le_left _ _))))
    have hθ_ex : ∀ l, ∃ θ_l : ℝ, 1 ≤ θ_l ∧
        Tendsto (fun s : ℝ ↦ (surfaceVarifoldMass (C_lim l)).real (ball x₀ s) / (Real.pi * s ^ 2))
          (𝓝[>] 0) (𝓝 θ_l) := by
      intro l
      let g : ℝ → ℝ := fun s ↦ (surfaceVarifoldMass (C_lim l)).real (ball x₀ s) / (Real.pi * s ^ 2)
      let S_g : Set ℝ := g '' Ioo (0 : ℝ) R_U
      have hne : S_g.Nonempty := ⟨g (R_U / 2), R_U / 2, ⟨half_pos hR_U_pos, half_lt_self hR_U_pos⟩, rfl⟩
      have hbdd_lb : ∀ y ∈ S_g, 1 ≤ y := by
        rintro _ ⟨s, hs, rfl⟩
        have hlow := hC_low_supp l x₀ (hx₀_supp l) (mem_ball_self hR_U_pos) s hs.1 (ball_subset_ball hs.2.le)
        have hfin : surfaceVarifoldMass (C_lim l) (ball x₀ s) ≠ ⊤ :=
          ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hCub l x₀ (mem_closedBall_self hR_U_pos.le) s hs)
        have hreal : Real.pi * s ^ 2 ≤ (surfaceVarifoldMass (C_lim l)).real (ball x₀ s) := by
          rw [Measure.real]; exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hlow
        exact (one_le_div (by positivity [hs.1])).mpr hreal
      refine ⟨sInf S_g, le_csInf hne hbdd_lb, ?_⟩
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨_, ⟨s_a, hs_a, rfl⟩, hs_a_lt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (sInf S_g) hε)
      refine ⟨s_a, hs_a.1, fun s hs_pos hs_dist ↦ ?_⟩
      have hs_lt : s < s_a := by
        have := abs_lt.mp (by simpa [Real.dist_eq] using hs_dist); linarith
      have hge : sInf S_g ≤ g s := csInf_le ⟨1, hbdd_lb⟩ ⟨s, ⟨hs_pos, hs_lt.trans hs_a.2⟩, rfl⟩
      have hle : g s ≤ g s_a :=
        hC_mono l x₀ (mem_ball_self hR_U_pos) R_U (Subset.refl _) s s_a hs_pos hs_lt hs_a.2.le
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    choose θ_l hθ_ge hθ_lim using hθ_ex
    have hsum_θ : ∑ l : Fin m₀, θ_l l = (m₀ : ℝ) := by
      have hlim_sum : Tendsto (fun s : ℝ ↦
          ∑ l : Fin m₀, (surfaceVarifoldMass (C_lim l)).real (ball x₀ s) / (Real.pi * s ^ 2))
          (𝓝[>] 0) (𝓝 (∑ l : Fin m₀, θ_l l)) :=
        tendsto_finsetSum Finset.univ fun l _ ↦ hθ_lim l
      have hcongr : (fun s : ℝ ↦
          ∑ l : Fin m₀, (surfaceVarifoldMass (C_lim l)).real (ball x₀ s) / (Real.pi * s ^ 2)) =ᶠ[𝓝[>] 0]
          (fun _ : ℝ ↦ (m₀ : ℝ)) := by
        filter_upwards [Ioo_mem_nhdsGT hR_U_pos] with s hs
        rw [← Finset.sum_div]
        have hsum_m : ∑ l : Fin m₀, (surfaceVarifoldMass (C_lim l)).real (ball x₀ s) =
            (m₀ : ℝ) * Real.pi * s ^ 2 := by
          have hsub : Prod.fst ⁻¹' ball x₀ s ⊆ (Prod.fst ⁻¹' ball x₀ R_U : Set (SurfaceVarifoldPoint E)) :=
            preimage_mono (ball_subset_ball hs.2.le)
          have hBm : MeasurableSet (Prod.fst ⁻¹' ball x₀ s : Set (SurfaceVarifoldPoint E)) :=
            isOpen_ball.measurableSet.preimage measurable_fst
          have heq_m : ∑ l : Fin m₀, surfaceVarifoldMass (C_lim l) (ball x₀ s) =
              ENNReal.ofReal ((m₀ : ℝ) * Real.pi * s ^ 2) := by
            rw [← hMass s ⟨hs.1, by nlinarith [hs.2, hδ_in.2, ha₀.1]⟩]
            have hres_eq : ∀ (μ_v : Measure (SurfaceVarifoldPoint E)),
                μ_v (Prod.fst ⁻¹' ball x₀ s) =
                  μ_v.restrict (Prod.fst ⁻¹' ball x₀ R_U) (Prod.fst ⁻¹' ball x₀ s) := fun μ_v ↦ by
              rw [Measure.restrict_apply hBm, inter_eq_left.mpr hsub]
            rw [surfaceVarifoldMass, Measure.map_apply measurable_fst isOpen_ball.measurableSet,
              hres_eq C_W, hsum_eq, sum_apply]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← hres_eq (C_lim j), surfaceVarifoldMass,
              Measure.map_apply measurable_fst isOpen_ball.measurableSet]
          have hfin_l : ∀ l : Fin m₀, surfaceVarifoldMass (C_lim l) (ball x₀ s) ≠ ⊤ := fun l ↦
            ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hCub l x₀ (mem_closedBall_self hR_U_pos.le) s hs)
          have := congrArg ENNReal.toReal heq_m
          rw [ENNReal.toReal_sum (fun l _ ↦ hfin_l l), ENNReal.toReal_ofReal (by positivity)] at this
          simpa [Measure.real] using this
        rw [hsum_m]
        field_simp [Real.pi_ne_zero, hs.1.ne']
      exact tendsto_nhds_unique hlim_sum ((tendsto_const_nhds (x := (m₀ : ℝ))).congr' hcongr.symm)
    have hθ_eq_one : ∀ l : Fin m₀, θ_l l = 1 := by
      intro l
      have hcard : ∑ _j : Fin m₀, (1 : ℝ) = (m₀ : ℝ) := by simp
      have hdiff_nn : ∑ j : Fin m₀, (θ_l j - 1) = 0 := by
        rw [Finset.sum_sub_distrib, hsum_θ, hcard, sub_self]
      have hzero_s := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr (hθ_ge j)).mp hdiff_nn
      linarith [hzero_s l (Finset.mem_univ l)]
    exact fun l ↦ ⟨hx₀_supp l, hθ_eq_one l ▸ hθ_lim l⟩
  -- Identify distinct component indices `l₁ ≠ l₂` blowing up to `P₁` and `P₂` at `x₀`.
  obtain ⟨χ, P_of, l₁, l₂, hχ, _, hl₁_eq, hl₂_eq, hblow⟩ :=
    exists_distinct_plane_components_of_macro_limit hR_U_pos hη_pos hCW_eq hsum_eq
      hC_stat hC_mono hCub hC_low_supp (fun l ↦ (hC_x₀_den l).1) (fun l ↦ (hC_x₀_den l).2)
      hPne hP₁F hP₂F hfix₁ hfix₂ hn₁ hn₂
  -- Geometry of the two distinct 2-planes `L₁ ≠ L₂` in `ℝ³`.
  obtain ⟨ν₁, hν₁_orth, hν₁_norm⟩ := exists_unit_normal_of_plane_3d hdim hL₁
  obtain ⟨ν₂, hν₂_orth, hν₂_norm⟩ := exists_unit_normal_of_plane_3d hdim hL₂
  obtain ⟨e₁, he₁_mem, he₁_norm, hα_pos⟩ :=
    exists_unit_mem_plane_pos_inner_normal hdim hL₁ hL₂ hLne hν₁_orth hν₁_norm hν₂_orth hν₂_norm
  let α : ℝ := ⟪e₁, ν₂⟫_ℝ
  -- Choose the scale-invariant flatness parameter `b₀ > 0`.
  let b₀ : ℝ := min (α / 2048) (s_ht ^ 3 / 1040)
  have hb₀_pos : 0 < b₀ := lt_min (by dsimp only [α]; positivity) (by dsimp only [s_ht]; positivity)
  have hb₀_le : 2 * b₀ ≤ 1 / 256 := by
    have h1 : b₀ ≤ s_ht ^ 3 / 1040 := min_le_right _ _
    dsimp only [s_ht] at h1; linarith
  have hb₀_C : (130 / s_ht ^ 3) * (2 * b₀) ≤ 1 / 4 := by
    have h1 : b₀ ≤ s_ht ^ 3 / 1040 := min_le_right _ _
    have hs3 : 0 < s_ht ^ 3 := by dsimp only [s_ht]; positivity
    calc (130 / s_ht ^ 3) * (2 * b₀) ≤ (130 / s_ht ^ 3) * (2 * (s_ht ^ 3 / 1040)) := by gcongr
      _ = 1 / 4 := by field_simp [hs3.ne']; ring
  have hb₀_α : b₀ ≤ α / 2048 := min_le_left _ _
  -- Portmanteau flatness transfer `P₁, P₂ → C_lim l₁, C_lim l₂` at a common small scale `s₀`.
  let s_seq : ℕ → ℝ := fun k ↦ (χ k + 1 : ℝ)⁻¹
  have hs_seq_pos : ∀ k, 0 < s_seq k := fun k ↦ by dsimp only [s_seq]; positivity
  have hs_seq_zero : Tendsto s_seq atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hχ.tendsto_atTop
    simpa [s_seq, one_div, Function.comp_def] using h1
  let δ_f : ℝ := b₀ / 8
  have hδ_f_pos : 0 < δ_f := by dsimp only [δ_f]; positivity
  have hδ_f_le : δ_f ≤ 1 := by dsimp only [δ_f]; linarith
  have hflat_C₁_ev := eventually_flat_of_plane_blowup hP₁ hs_seq_pos hs_seq_zero hR_U_pos
    (hC_low_supp l₁) (hl₁_eq ▸ hblow l₁) hδ_f_pos hδ_f_le
  have hflat_C₂_ev := eventually_flat_of_plane_blowup hP₂ hs_seq_pos hs_seq_zero hR_U_pos
    (hC_low_supp l₂) (hl₂_eq ▸ hblow l₂) hδ_f_pos hδ_f_le
  have hs_small_ev : ∀ᶠ k in atTop, 4 * s_seq k < R_U :=
    (by simpa using hs_seq_zero.const_mul 4 : Tendsto (fun k ↦ 4 * s_seq k) atTop (𝓝 0)).eventually
      (gt_mem_nhds hR_U_pos)
  obtain ⟨k₀, hflat_C₁, hflat_C₂, hs₀_lt⟩ := (hflat_C₁_ev.and (hflat_C₂_ev.and hs_small_ev)).exists
  let s₀ : ℝ := s_seq k₀
  have hs₀_pos : 0 < s₀ := hs_seq_pos k₀
  let δ_g : ℝ := (b₀ / 2) * s₀
  have hδ_g_pos : 0 < δ_g := by dsimp only [δ_g]; positivity
  have hδ_g_le : δ_g ≤ s₀ / 4 := by dsimp only [δ_g]; nlinarith [hb₀_le]
  have h2δf_lt : 2 * δ_f * s₀ ≤ δ_g := by dsimp only [δ_f, δ_g]; nlinarith [hs₀_pos, hb₀_pos]
  -- Portmanteau back-transfer `C_lim l₁, C_lim l₂ → V n l₁, V n l₂`.
  let _ : ∀ n, (V n l₁).Regular := fun n ↦ (hsum_V n).1 l₁
  let _ : ∀ n, (V n l₂).Regular := fun n ↦ (hsum_V n).1 l₂
  have hev_V₁ := eventually_flat_and_center_hit_of_vague_limit hrφ_pos hrφ_zero hs₀_pos hs₀_lt
    hδ_g_pos hδ_g_le (fun n ↦ hweak_V n l₁) (fun n ↦ hden1_V n l₁) (hConv_C l₁)
    (hC_x₀_den l₁).1 (fun w hw hcb ↦ (hflat_C₁ w hw hcb).trans_le h2δf_lt)
  have hev_V₂ := eventually_flat_and_center_hit_of_vague_limit hrφ_pos hrφ_zero hs₀_pos hs₀_lt
    hδ_g_pos hδ_g_le (fun n ↦ hweak_V n l₂) (fun n ↦ hden1_V n l₂) (hConv_C l₂)
    (hC_x₀_den l₂).1 (fun w hw hcb ↦ (hflat_C₂ w hw hcb).trans_le h2δf_lt)
  let H_bd : ℝ := ‖q‖ + 2
  have hev_dr : ∀ᶠ n in atTop, H_bd * (s₀ * r (φ n)) ≤ s_ht ^ 3 * (2 * b₀) / 32 := by
    have ht : Tendsto (fun n ↦ H_bd * (s₀ * r (φ n))) atTop (𝓝 0) := by
      simpa using (hrφ_zero.const_mul s₀).const_mul H_bd
    exact (ht.eventually (gt_mem_nhds (by dsimp only [s_ht]; positivity))).mono fun _ h ↦ h.le
  have hev_norm : ∀ᶠ n in atTop, ‖q + r (φ n) • x₀‖ + 3 * (s₀ * r (φ n)) ≤ H_bd := by
    have ht : Tendsto (fun n ↦ ‖q + r (φ n) • x₀‖ + 3 * (s₀ * r (φ n))) atTop (𝓝 ‖q‖) := by
      have h1 : Tendsto (fun n ↦ ‖q + r (φ n) • x₀‖) atTop (𝓝 ‖q‖) := by
        simpa using ((tendsto_const_nhds (x := q)).add (hrφ_zero.smul (tendsto_const_nhds (x := x₀)))).norm
      simpa using h1.add ((hrφ_zero.const_mul s₀).const_mul 3)
    exact (ht.eventually (gt_mem_nhds (show ‖q‖ < H_bd by dsimp only [H_bd]; linarith))).mono fun _ h ↦ h.le
  have hev_r₁ : ∀ᶠ n in atTop, r (φ n) < r₁ := hrφ_zero.eventually (gt_mem_nhds hr₁_pos)
  obtain ⟨n, ⟨hflat₁, hy₁⟩, ⟨hflat₂, hy₂⟩, hdr_n, hnorm_n, hr₁_n⟩ :=
    (hev_V₁.and (hev_V₂.and (hev_dr.and (hev_norm.and hev_r₁)))).exists
  let p_n : E := q + r (φ n) • x₀
  let ρ_n : ℝ := s₀ * r (φ n)
  let R_n : ℝ := r (φ n) * R_U
  have hρ_n_pos : 0 < ρ_n := mul_pos hs₀_pos (hrφ_pos n)
  have h3ρ_le : 3 * ρ_n ≤ R_n := by
    dsimp only [ρ_n, R_n]; nlinarith only [hs₀_lt, hs₀_pos, hrφ_pos n]
  have h2δg_eq : 2 * δ_g * r (φ n) = b₀ * ρ_n := by dsimp only [δ_g, ρ_n]; ring
  rw [h2δg_eq] at hflat₁ hflat₂
  -- Extract continuous small-height graphs `u₁, u₂` on `closedBall 0 (ρ_n / 64)` over `L₁, L₂`.
  obtain ⟨u₁, hu₁_cont, hu₁_prop⟩ := exists_continuous_small_graph_of_height_flat hdim
    (hweak_V n l₁) (hden1_V n l₁) (hub_V n l₁) hη_pos h3η_le
    hL₁ hν₁_orth hν₁_norm hρ_n_pos h3ρ_le hnorm_n hb₀_pos hb₀_le hb₀_C hdr_n hflat₁ hy₁
  obtain ⟨u₂, hu₂_cont, hu₂_prop⟩ := exists_continuous_small_graph_of_height_flat hdim
    (hweak_V n l₂) (hden1_V n l₂) (hub_V n l₂) hη_pos h3η_le
    hL₂ hν₂_orth hν₂_norm hρ_n_pos h3ρ_le hnorm_n hb₀_pos hb₀_le hb₀_C hdr_n hflat₂ hy₂
  -- Intersect the two transverse graphs via `exists_transverse_graph_intersection_3d`.
  let R_g : ℝ := ρ_n / 64
  have hR_g_pos : 0 < R_g := by dsimp only [R_g]; positivity
  have hb₀_Rg : b₀ * ρ_n ≤ (α / 8) * R_g := by
    dsimp only [R_g]
    have : b₀ * ρ_n ≤ (α / 2048) * ρ_n := mul_le_mul_of_nonneg_right hb₀_α hρ_n_pos.le
    linarith [mul_pos hα_pos hρ_n_pos]
  obtain ⟨x₁, x₂, hx₁_cb, hx₂_ball, hz_ball, hz_eq⟩ :=
    exists_transverse_graph_intersection_3d hdim hL₂ hν₂_orth hν₁_norm hν₂_norm
      he₁_mem he₁_norm hα_pos hR_g_pos hu₁_cont hu₂_cont
      (fun x hx ↦ (hu₁_prop x hx).1.trans hb₀_Rg)
      (fun y hy ↦ (hu₂_prop y hy).1.trans hb₀_Rg)
  let z_star : E := p_n + (x₁ : E) + u₁ x₁ • ν₁
  have hz_supp₁ : z_star ∈ (surfaceVarifoldMass (V n l₁)).support :=
    (hu₁_prop x₁ (closedBall_subset_closedBall (half_le_self hR_g_pos.le) hx₁_cb)).2
  have hz_supp₂ : z_star ∈ (surfaceVarifoldMass (V n l₂)).support := by
    dsimp only [z_star]
    rw [hz_eq]
    exact (hu₂_prop x₂ (ball_subset_closedBall hx₂_ball)).2
  -- Show `z_star ∈ supp ‖W‖ \ Q`, so `W` is a smooth embedded shrinker with unique tangent plane `L_z`.
  have hz_in_Rn : z_star ∈ ball p_n R_n := ball_subset_ball (by dsimp only [R_g]; linarith) hz_ball
  have hz_W : z_star ∈ (surfaceVarifoldMass W).support := (hsum_V n).support_subset l₁ hz_supp₁
  have hz_punct : z_star ∈ ball q (2 * r₁) \ {q} := by
    have hsub : ball p_n R_n ⊆ closedBall p_n (2 * (a₀ * r (φ n))) :=
      ball_subset_closedBall.trans (closedBall_subset_closedBall (by
        dsimp only [R_n, R_U]; nlinarith [hδ_in.2, mul_pos ha₀.1 (hrφ_pos n)]))
    have hzp := closedBall_macro_subset_punctured_ball q x₀ (hrφ_pos n) hx₀_norm ha₀ (hsub hz_in_Rn)
    exact ⟨ball_subset_ball (by linarith) hzp.1, hzp.2⟩
  have hz_notQ : z_star ∉ Q := hr₁_disj z_star hz_punct
  obtain ⟨_, U_z, V_z, _, hUz_open, hz_Uz, hsupp_Wz, _, _, hgr_z⟩ := (hreg_all z_star ⟨hz_W, hz_notQ⟩).1
  obtain ⟨_, p_tg, _, G_tg, _, _, _, _, _, _, _, _, ⟨_, hH_tg⟩⟩ :=
    hgr_z.tangent_graph
  let L_z : Submodule ℝ E := LinearMap.range (fderiv ℝ G_tg (p_tg z_star)).toLinearMap
  have hL_z_dim : Module.finrank ℝ L_z = 2 := hH_tg.1
  let Q_z : SurfacePlane E := ⟨L_z.starProjection, L_z, hL_z_dim, rfl⟩
  have hcone_sub_Lz : posTangentConeAt (surfaceVarifoldMass W).support z_star ⊆ (L_z : Set E) := by
    have h1 : posTangentConeAt (surfaceVarifoldMass W).support z_star =
        posTangentConeAt (surfaceVarifoldMass V_z).support z_star := by
      have heq_inter : (surfaceVarifoldMass W).support ∩ U_z = (surfaceVarifoldMass V_z).support ∩ U_z :=
        hsupp_Wz
      dsimp only [posTangentConeAt]
      rw [← tangentConeAt_inter_nhds (hUz_open.mem_nhds hz_Uz), heq_inter,
        tangentConeAt_inter_nhds (hUz_open.mem_nhds hz_Uz)]
    rw [h1]
    exact posTangentConeAt_subset_of_hasTangentGraphBounds hH_tg
  have hcone_of_l : ∀ l : Fin m₀, z_star ∈ (surfaceVarifoldMass (V n l)).support →
      ∀ u ∈ L_z, ∃ (x : ℕ → E) (t : ℕ → ℝ),
        (∀ m, x m ∈ (surfaceVarifoldMass (V n l)).support) ∧ (∀ m, 0 < t m) ∧
        Tendsto t atTop (𝓝 0) ∧
        Tendsto (fun m ↦ (t m)⁻¹ • (x m - z_star)) atTop (𝓝 u) := by
    intro l hz_l u hu
    have hU_z_nhds : ball p_n R_n ∈ 𝓝 z_star := isOpen_ball.mem_nhds hz_in_Rn
    obtain ⟨T_l, hT_dim, hT_sub⟩ := (hweak_V n l).exists_plane_le_posTangentConeAt hU_z_nhds hz_l
      zero_lt_one (Filter.eventually_of_mem hU_z_nhds fun z hz hzs ↦ hden1_V n l z hzs hz)
    have hT_le_Lz : T_l ≤ L_z := by
      intro w hw
      have hw_W : w ∈ posTangentConeAt (surfaceVarifoldMass W).support z_star :=
        tangentConeAt_mono (fun z hz ↦ (hsum_V n).support_subset l hz) (hT_sub hw)
      exact hcone_sub_Lz hw_W
    have hT_eq_Lz : T_l = L_z := Submodule.eq_of_le_of_finrank_eq hT_le_Lz (hT_dim.trans hL_z_dim.symm)
    exact exists_secant_seq_of_mem_posTangentConeAt hz_l (hT_sub (hT_eq_Lz.symm ▸ hu))
  -- Build `SurfaceHeight.Disk` hypotheses on `V n l₁, V n l₂` at `z_star` and radius `ρ_n`.
  have hdisk_at : ∀ l : Fin m₀, ∀ w ∈ (surfaceVarifoldMass (V n l)).support,
      w ∈ ball p_n (2 * ρ_n) → SurfaceHeight.Disk (V n l) (Real.pi / 3) (3 * η_H) H_bd w ρ_n := by
    intro l w hw hwb
    have hwb_U : w ∈ ball p_n R_n := ball_subset_ball (by linarith) hwb
    have hden_w : Tendsto (fun t : ℝ ↦ (surfaceVarifoldMass (V n l)).real (ball w t) / t ^ 2)
        (𝓝[>] 0) (𝓝 Real.pi) := by
      have h1 := (hden1_V n l w hw hwb_U).const_mul Real.pi
      rw [mul_one] at h1
      refine h1.congr fun t ↦ ?_
      field_simp [Real.pi_ne_zero]
    refine ⟨hw, hρ_n_pos, by positivity, ⟨by positivity, by
      linarith [show s_ht ^ 3 / 32 ≤ 1 by dsimp only [s_ht]; norm_num]⟩, ?_,
      ⟨Real.pi, by linarith, hden_w⟩, fun t ht ↦ ?_⟩
    · have hdw : ‖w - p_n‖ < 2 * ρ_n := by rwa [mem_ball, dist_eq_norm] at hwb
      have hnorm : ‖w‖ ≤ ‖p_n‖ + ‖w - p_n‖ := by simpa using norm_add_le p_n (w - p_n)
      linarith
    · have hup := hub_V n l w (ball_subset_closedBall hwb_U) t ⟨ht.1, ht.2.trans (by linarith)⟩
      calc (surfaceVarifoldMass (V n l)).real (ball w t)
          ≤ Real.pi * (1 + η_H) * t ^ 2 := hup
        _ = (3 + 3 * η_H) * (Real.pi / 3) * t ^ 2 := by ring
  have hSub_z : closedBall z_star ρ_n ⊆ ball p_n R_n := fun w hw ↦ by
    rw [mem_closedBall] at hw
    rw [mem_ball]
    have h1 := mem_ball.mp hz_ball
    dsimp only [R_g] at h1
    linarith [dist_triangle w z_star p_n]
  have hball_z_2 : ∀ w ∈ ball z_star ρ_n, w ∈ ball p_n (2 * ρ_n) := fun w hw ↦ by
    rw [mem_ball] at hw ⊢
    have h1 := mem_ball.mp hz_ball
    dsimp only [R_g] at h1
    linarith [dist_triangle w z_star p_n]
  have hz_in_2 : z_star ∈ ball p_n (2 * ρ_n) := ball_subset_ball (by dsimp only [R_g]; linarith) hz_ball
  have ha_of : ∀ {l : Fin m₀} {L_i : Submodule ℝ E} {ν_i : E},
      ν_i ∈ L_iᗮ → ‖ν_i‖ = 1 →
      (∀ w ∈ (surfaceVarifoldMass (V n l)).support, w ∈ ball p_n (2 * ρ_n) →
        ‖L_iᗮ.starProjection (w - p_n)‖ ≤ b₀ * ρ_n) →
      z_star ∈ (surfaceVarifoldMass (V n l)).support →
      ∀ x ∈ (surfaceVarifoldMass (V n l)).support, x ∈ ball z_star ρ_n →
        |⟪ν_i, x - z_star⟫_ℝ| ≤ (2 * b₀) * ρ_n := by
    intro l L_i ν_i hν_orth hν_norm hfl hz_l x hx hxb
    have hproj_eq : ⟪ν_i, x - z_star⟫_ℝ = ⟪ν_i, L_iᗮ.starProjection (x - z_star)⟫_ℝ := by
      have hsum := L_i.starProjection_add_starProjection_orthogonal (x - z_star)
      conv_lhs => rw [← hsum]
      rw [inner_add_right, real_inner_comm (L_i.starProjection (x - z_star)) ν_i,
        (Submodule.mem_orthogonal L_i ν_i).mp hν_orth _ (L_i.starProjection_apply_mem _), zero_add]
    rw [hproj_eq]
    have htri : ‖L_iᗮ.starProjection (x - z_star)‖ ≤ 2 * (b₀ * ρ_n) := by
      have heq : x - z_star = (x - p_n) - (z_star - p_n) := by abel
      rw [heq, map_sub]
      exact (norm_sub_le _ _).trans (by
        linarith [hfl x hx (hball_z_2 x hxb), hfl z_star hz_l hz_in_2])
    calc |⟪ν_i, L_iᗮ.starProjection (x - z_star)⟫_ℝ|
        ≤ ‖ν_i‖ * ‖L_iᗮ.starProjection (x - z_star)‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * (2 * (b₀ * ρ_n)) := mul_le_mul hν_norm.le htri (norm_nonneg _) zero_le_one
      _ = (2 * b₀) * ρ_n := by ring
  -- Contradiction from `false_of_two_height_estimates_at_regular_point`!
  exact false_of_two_height_estimates_at_regular_point hdim
    hL_z_dim (Q_z := Q_z) rfl hL₁ hL₂ hP₁ hP₂ hLne
    hν₁_orth hν₁_norm hν₂_orth hν₂_norm he₁_mem he₁_norm hα_pos
    (by dsimp only [α] at hb₀_α ⊢; linarith)
    (hcone_of_l l₁ hz_supp₁) (hcone_of_l l₂ hz_supp₂)
    (hweak_V n l₁) (hweak_V n l₂)
    (hdisk_at l₁ z_star hz_supp₁ hz_in_2) (hdisk_at l₂ z_star hz_supp₂ hz_in_2)
    hSub_z
    (fun w hw hwb ↦ hdisk_at l₁ w hw (hball_z_2 w hwb))
    (fun w hw hwb ↦ hdisk_at l₂ w hw (hball_z_2 w hwb))
    (s := s_ht) (by dsimp only [s_ht]; norm_num) le_rfl h3η_le
    (by positivity) hb₀_le hdr_n
    (ha_of hν₁_orth hν₁_norm hflat₁ hz_supp₁)
    (ha_of hν₂_orth hν₂_norm hflat₂ hz_supp₂)

end SinglePlaneSpatialTangent

end LeanGeometry.Ilmanen1995
