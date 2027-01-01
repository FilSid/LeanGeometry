module

public import LeanGeometry.Ilmanen1995.EmbeddedEndMacroMassBalance
public import LeanGeometry.Ilmanen1995.BlowupAtlasWeakMacroComponents
import all LeanGeometry.Ilmanen1995.EmbeddedEndMacroMassBalance
import all LeanGeometry.Ilmanen1995.EmbeddedEndMacroSubsequence
import all LeanGeometry.Ilmanen1995.EmbeddedEndOperatorTilt
import all LeanGeometry.Ilmanen1995.EmbeddedEndTransverseGraphs
import all LeanGeometry.Ilmanen1995.BlowupAtlasWeakMacroComponents
import all LeanGeometry.Ilmanen1995.BlowupAtlasMacroComponents
import all LeanGeometry.Ilmanen1995.BlowupAtlasRadialPunctureFilling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Unconditional Theorem 2 Assembly (Ilmanen 1995, Part 9)

Upgrades the macroscopic unit-component extraction along spatial blowup
sequences from `EmbeddedEndMacroSubsequence`/`8` using
`BlowupAtlasWeakMacroComponents.exists_macro_unit_components_weak` to obtain:
1. `unit_density_of_macro_components_weak`: exact sheet count
   `n = Nat.card {l // z ∈ supp ‖V l‖}` and exact unit density `1` at every
   support point of each component `V l` via
   `IsLocalComponentSum.count_of_integer_density`.
2. `eq_of_mem_two_macro_components_theta_one`: immediate contradiction if
   `θ z = 1` and two distinct labels `l₁ ≠ l₂` contain `z`.
3. `eventually_macro_unit_components_weak_along_seq`: weak-shrinker upgrade of
   `eventually_macro_unit_components_along_seq` along any spatial blowup
   sequence `r n → 0⁺`.
4. `macro_unit_components_weak_with_unit_density_along_seq`: combined package
   with exact constant unit density `1` on every component `V n l` and exact
   sheet counting on `ball (q + r n • x₀) (a₀ * r n * δ_in)`.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set Topology ProperImmersedSurfaceSlice
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

section WeakMacroUnitDensity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- **Exact unit density and sheet counting for weak macroscopic components**:
given an `m`-component local sum `IsLocalComponentSum W V (ball p R)` with
cumulative slack `m * η_H < 1`, uniform upper ball mass `≤ π * (1 + η_H) * s²`,
and lower density `≥ π` (i.e. `≥ 1` after dividing by `π`) at every support
point of each `V l` inside `ball p R`, at every point `z ∈ ball p R` where `W`
has integer density `n : ℕ`:
- `n = Nat.card {l : Fin m // z ∈ (surfaceVarifoldMass (V l)).support}`
- every `V l` containing `z` has exact 2D ball density `1` at `z`. -/
public theorem unit_density_of_macro_components_weak
    {W : Measure (SurfaceVarifoldPoint E)} {m : ℕ}
    {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    {p z : E} {R η_H : ℝ} {n : ℕ}
    (hsum : IsLocalComponentSum W V (ball p R))
    (hz : z ∈ ball p R)
    (hη_pos : 0 < η_H) (hη_small : (m : ℝ) * η_H < 1)
    (ht : Tendsto (fun s : ℝ ↦ (surfaceVarifoldMass W).real (ball z s) / (Real.pi * s ^ 2))
      (𝓝[>] 0) (𝓝 (n : ℝ)))
    (hub : ∀ l : Fin m, ∀ w ∈ closedBall p R, ∀ s ∈ Ioc (0 : ℝ) R,
      (surfaceVarifoldMass (V l)).real (ball w s) ≤ Real.pi * (1 + η_H) * s ^ 2)
    (hlow : ∀ l : Fin m, ∀ w ∈ (surfaceVarifoldMass (V l)).support, w ∈ ball p R →
      ∃ d : ℝ, Real.pi ≤ d ∧
        Tendsto (fun s : ℝ ↦ (surfaceVarifoldMass (V l)).real (ball w s) / s ^ 2)
          (𝓝[>] 0) (𝓝 d)) :
    n = Nat.card {l : Fin m // z ∈ (surfaceVarifoldMass (V l)).support} ∧
      ∀ l : Fin m, z ∈ (surfaceVarifoldMass (V l)).support →
        Tendsto (fun s : ℝ ↦ (surfaceVarifoldMass (V l)).real (ball z s) / (Real.pi * s ^ 2))
          (𝓝[>] 0) (𝓝 1) := by
  have hR_pos : 0 < R := (dist_nonneg).trans_lt (mem_ball.mp hz)
  refine hsum.count_of_integer_density (isOpen_ball.mem_nhds hz) ht ?_ hη_pos.le hη_small ?_
  · intro l hzl u hu
    obtain ⟨d, hd_ge, hd_lim⟩ := hlow l z hzl hz
    have hdiv_lim : Tendsto
        (fun s : ℝ ↦ (surfaceVarifoldMass (V l)).real (ball z s) / (Real.pi * s ^ 2))
        (𝓝[>] 0) (𝓝 (d / Real.pi)) := by
      have h1 := hd_lim.div_const Real.pi
      refine h1.congr fun s ↦ ?_
      rw [div_div, mul_comm]
    have hge1 : 1 ≤ d / Real.pi := by
      rw [le_div_iff₀ Real.pi_pos, one_mul]
      exact hd_ge
    exact hdiv_lim.eventually (lt_mem_nhds (hu.trans_le hge1))
  · intro l
    filter_upwards [Ioc_mem_nhdsGT hR_pos] with s hs
    exact hub l z (ball_subset_closedBall hz) s hs

/-- **Multiplicity-one disjointness for weak macroscopic components**:
if `θ z = 1` at `z ∈ ball p R`, no two distinct component indices `l₁ ≠ l₂` can
both contain `z` in their support. -/
public theorem eq_of_mem_two_macro_components_theta_one
    {W : Measure (SurfaceVarifoldPoint E)} {m : ℕ}
    {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    {p z : E} {R η_H : ℝ}
    (hsum : IsLocalComponentSum W V (ball p R))
    (hz : z ∈ ball p R)
    (hη_pos : 0 < η_H) (hη_small : (m : ℝ) * η_H < 1)
    (ht : Tendsto (fun s : ℝ ↦ (surfaceVarifoldMass W).real (ball z s) / (Real.pi * s ^ 2))
      (𝓝[>] 0) (𝓝 (1 : ℝ)))
    (hub : ∀ l : Fin m, ∀ w ∈ closedBall p R, ∀ s ∈ Ioc (0 : ℝ) R,
      (surfaceVarifoldMass (V l)).real (ball w s) ≤ Real.pi * (1 + η_H) * s ^ 2)
    (hlow : ∀ l : Fin m, ∀ w ∈ (surfaceVarifoldMass (V l)).support, w ∈ ball p R →
      ∃ d : ℝ, Real.pi ≤ d ∧
        Tendsto (fun s : ℝ ↦ (surfaceVarifoldMass (V l)).real (ball w s) / s ^ 2)
          (𝓝[>] 0) (𝓝 d))
    {l₁ l₂ : Fin m}
    (h1 : z ∈ (surfaceVarifoldMass (V l₁)).support)
    (h2 : z ∈ (surfaceVarifoldMass (V l₂)).support) :
    l₁ = l₂ := by
  have hcount := (unit_density_of_macro_components_weak (n := 1) hsum hz hη_pos hη_small
    (by simpa using ht) hub hlow).1
  obtain ⟨x, hx⟩ := Nat.card_eq_one_iff_exists.mp hcount.symm
  have heq : (⟨l₁, h1⟩ : {l : Fin m // z ∈ (surfaceVarifoldMass (V l)).support}) = ⟨l₂, h2⟩ :=
    (hx ⟨l₁, h1⟩).trans (hx ⟨l₂, h2⟩).symm
  exact congrArg Subtype.val heq

/-- **Weak-shrinker macroscopic unit-component extraction along a spatial blowup sequence**:
upgrades `EmbeddedEndMacroSubsequence.eventually_macro_unit_components_along_seq` using
`BlowupAtlasWeakMacroComponents.exists_macro_unit_components_weak` so that every component
`V n l` is additionally a weak static self-shrinker on `ball p_n R_in` with lower
density `≥ π` at every support point inside `ball p_n R_in`. -/
public theorem eventually_macro_unit_components_weak_along_seq
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W C_W : Measure (SurfaceVarifoldPoint E)} [W.Regular] [C_W.Regular]
    {Λ : Measure E} [Λ.Regular]
    {q x₀ : E} {r₁ a₀ η_H : ℝ} {r : ℕ → ℝ} {m₀ : ℕ}
    (hr₁ : 0 < r₁) (hΛ_fin : Λ (ball q r₁) ≠ ⊤)
    (hr : ∀ n, 0 < r n) (hzero : Tendsto r atTop (𝓝 0))
    (hx₀ : ‖x₀‖ = 1) (ha₀ : a₀ ∈ Ioo (0 : ℝ) (1 / 16))
    (hm₀ : 0 < m₀) (hη_pos : 0 < η_H) (hη_le : η_H ≤ 1)
    (hSmooth : ∀ i, ContMDiff IP 𝓘(ℝ, E) ∞ (S i).position)
    (hV : VagueMeasureTendsto (fun i ↦ (S i).varifold) atTop W)
    (hDef : ∀ R, 0 < R → Tendsto (fun i ↦ (S i).defectEnergy 1 R) atTop (𝓝 0))
    (hΛ : VagueMeasureTendsto (fun i ↦ (S i).curvatureEnergyMeasure) atTop Λ)
    (ht : VagueMeasureTendsto (fun n ↦ parabolicSurfaceVarifoldRescale q (r n) W) atTop C_W)
    (hMass : ∀ s ∈ Ioo (0 : ℝ) (4 * a₀),
      surfaceVarifoldMass C_W (ball x₀ s) = ENNReal.ofReal ((m₀ : ℝ) * Real.pi * s ^ 2))
    (hW_den : ∀ z ∈ (surfaceVarifoldMass W).support, z ∈ ball q (2 * r₁) \ {q} →
      ∃ d : ℝ, Tendsto (fun s : ℝ ↦ (surfaceVarifoldMass W).real (ball z s) / (Real.pi * s ^ 2))
        (𝓝[>] 0) (𝓝 d)) :
    ∃ δ_in ∈ Ioo (0 : ℝ) (1 / 2),
      ∀ᶠ n in atTop,
        let p_n := q + r n • x₀
        let R_in := a₀ * r n * δ_in
        ∃ V : Fin m₀ → Measure (SurfaceVarifoldPoint E),
          IsLocalComponentSum W V (ball p_n R_in) ∧
          (∀ l : Fin m₀, IsWeakStaticSurfaceShrinkerOn (V l) (ball p_n R_in)) ∧
          (∀ l : Fin m₀, ∀ z ∈ closedBall p_n R_in, ∀ s ∈ Ioc (0 : ℝ) R_in,
            (surfaceVarifoldMass (V l)).real (ball z s) ≤ Real.pi * (1 + η_H) * s ^ 2) ∧
          ∀ l : Fin m₀, ∀ z ∈ (surfaceVarifoldMass (V l)).support, z ∈ ball p_n R_in →
            ∃ d : ℝ, Real.pi ≤ d ∧
              Tendsto (fun s : ℝ ↦ (surfaceVarifoldMass (V l)).real (ball z s) / s ^ 2)
                (𝓝[>] 0) (𝓝 d) := by
  obtain ⟨δ_sl, δ_in, ε_thr, hδ_sl, hδ_in, hε_pos, hε_cut, hε_sl, hε_in, hlo, hhi, hinner⟩ :=
    exists_macro_thresholds m₀ hη_pos
  have hΛ_zero := tendsto_measure_punctured_ball_zero hr₁ hΛ_fin hr hzero
  have hev_Λ := hΛ_zero.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε_pos))
  have hev_m := eventually_macro_mass_bounds_of_vague_tendsto hr ht hm₀ ha₀.1 hδ_sl hMass
  have hev_r : ∀ᶠ n in atTop, r n < r₁ := hzero.eventually (gt_mem_nhds hr₁)
  refine ⟨δ_in, hδ_in, ?_⟩
  filter_upwards [hev_Λ, hev_m, hev_r] with n hΛ_n ⟨hU, ha, hsl, hpt⟩ hr_lt
  let _ (i : ℕ) : IsFiniteMeasureOnCompacts (S i).curvatureEnergyMeasure :=
    (S i).isFiniteMeasureOnCompacts_curvatureEnergyMeasure
  have hΛ_cb : Λ (closedBall (q + r n • x₀) (2 * (a₀ * r n))) < ENNReal.ofReal ε_thr :=
    (measure_mono (closedBall_macro_subset_punctured_ball q x₀ (hr n) hx₀ ha₀)).trans_lt hΛ_n
  have hcurv_ev := eventually_measure_compact_lt_of_vague_tendsto hΛ
    (isCompact_closedBall (q + r n • x₀) (2 * (a₀ * r n))) hΛ_cb
  have hW_den_n : ∀ z ∈ (surfaceVarifoldMass W).support,
      z ∈ ball (q + r n • x₀) (a₀ * r n * δ_in) →
      ∃ d : ℝ, Tendsto (fun s : ℝ ↦ (surfaceVarifoldMass W).real (ball z s) / (Real.pi * s ^ 2))
        (𝓝[>] 0) (𝓝 d) := by
    intro z hz hzb
    have hsub : ball (q + r n • x₀) (a₀ * r n * δ_in) ⊆
        closedBall (q + r n • x₀) (2 * (a₀ * r n)) :=
      ball_subset_closedBall.trans (closedBall_subset_closedBall (by nlinarith [hδ_in.2, mul_pos ha₀.1 (hr n)]))
    have hzp := closedBall_macro_subset_punctured_ball q x₀ (hr n) hx₀ ha₀ (hsub hzb)
    exact hW_den z hz ⟨ball_subset_ball (by linarith) hzp.1, hzp.2⟩
  exact exists_macro_unit_components_weak (mul_pos ha₀.1 (hr n)) hm₀ hη_pos hη_le
    hδ_sl hδ_in hε_cut hε_sl hε_in hlo hhi hinner hSmooth hV hDef hcurv_ev hU ha hsl hpt hW_den_n

/-- **Combined weak-shrinker + exact unit density macroscopic decomposition along a
spatial blowup sequence**: when `W` has positive integer density `θ z = (n z : ℝ)` on
the punctured ball `ball q (2 * r₁) \ {q}` and `m₀ * η_H < 1`, eventually every
extracted component `V n l` is a weak static shrinker on `ball p_n R_in` with
exact constant density `1` at every point of `supp ‖V n l‖ ∩ ball p_n R_in`
and exact sheet count `n z = Nat.card {l // z ∈ supp ‖V n l‖}`. -/
public theorem macro_unit_components_weak_with_unit_density_along_seq
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W C_W : Measure (SurfaceVarifoldPoint E)} [W.Regular] [C_W.Regular]
    {Λ : Measure E} [Λ.Regular]
    {q x₀ : E} {r₁ a₀ η_H : ℝ} {r : ℕ → ℝ} {m₀ : ℕ}
    (hr₁ : 0 < r₁) (hΛ_fin : Λ (ball q r₁) ≠ ⊤)
    (hr : ∀ n, 0 < r n) (hzero : Tendsto r atTop (𝓝 0))
    (hx₀ : ‖x₀‖ = 1) (ha₀ : a₀ ∈ Ioo (0 : ℝ) (1 / 16))
    (hm₀ : 0 < m₀) (hη_pos : 0 < η_H) (hη_le : η_H ≤ 1)
    (hη_small : (m₀ : ℝ) * η_H < 1)
    (hSmooth : ∀ i, ContMDiff IP 𝓘(ℝ, E) ∞ (S i).position)
    (hV : VagueMeasureTendsto (fun i ↦ (S i).varifold) atTop W)
    (hDef : ∀ R, 0 < R → Tendsto (fun i ↦ (S i).defectEnergy 1 R) atTop (𝓝 0))
    (hΛ : VagueMeasureTendsto (fun i ↦ (S i).curvatureEnergyMeasure) atTop Λ)
    (ht : VagueMeasureTendsto (fun n ↦ parabolicSurfaceVarifoldRescale q (r n) W) atTop C_W)
    (hMass : ∀ s ∈ Ioo (0 : ℝ) (4 * a₀),
      surfaceVarifoldMass C_W (ball x₀ s) = ENNReal.ofReal ((m₀ : ℝ) * Real.pi * s ^ 2))
    (hW_int : ∀ z ∈ (surfaceVarifoldMass W).support, z ∈ ball q (2 * r₁) \ {q} →
      ∃ n : ℕ, Tendsto (fun s : ℝ ↦ (surfaceVarifoldMass W).real (ball z s) / (Real.pi * s ^ 2))
        (𝓝[>] 0) (𝓝 (n : ℝ))) :
    ∃ δ_in ∈ Ioo (0 : ℝ) (1 / 2),
      ∀ᶠ n in atTop,
        let p_n := q + r n • x₀
        let R_in := a₀ * r n * δ_in
        ∃ V : Fin m₀ → Measure (SurfaceVarifoldPoint E),
          IsLocalComponentSum W V (ball p_n R_in) ∧
          (∀ l : Fin m₀, IsWeakStaticSurfaceShrinkerOn (V l) (ball p_n R_in)) ∧
          (∀ l : Fin m₀, ∀ z ∈ closedBall p_n R_in, ∀ s ∈ Ioc (0 : ℝ) R_in,
            (surfaceVarifoldMass (V l)).real (ball z s) ≤ Real.pi * (1 + η_H) * s ^ 2) ∧
          (∀ l : Fin m₀, ∀ z ∈ (surfaceVarifoldMass (V l)).support, z ∈ ball p_n R_in →
            Tendsto (fun s : ℝ ↦ (surfaceVarifoldMass (V l)).real (ball z s) / (Real.pi * s ^ 2))
              (𝓝[>] 0) (𝓝 1)) ∧
          ∀ z ∈ (surfaceVarifoldMass W).support, z ∈ ball p_n R_in →
            ∀ k : ℕ,
              Tendsto (fun s : ℝ ↦ (surfaceVarifoldMass W).real (ball z s) / (Real.pi * s ^ 2))
                (𝓝[>] 0) (𝓝 (k : ℝ)) →
              k = Nat.card {l : Fin m₀ // z ∈ (surfaceVarifoldMass (V l)).support} := by
  have hW_den : ∀ z ∈ (surfaceVarifoldMass W).support, z ∈ ball q (2 * r₁) \ {q} →
      ∃ d : ℝ, Tendsto (fun s : ℝ ↦ (surfaceVarifoldMass W).real (ball z s) / (Real.pi * s ^ 2))
        (𝓝[>] 0) (𝓝 d) := fun z hz hzp ↦
    let ⟨n, hn⟩ := hW_int z hz hzp; ⟨(n : ℝ), hn⟩
  obtain ⟨δ_in, hδ_in, hev⟩ := eventually_macro_unit_components_weak_along_seq hr₁ hΛ_fin hr hzero
    hx₀ ha₀ hm₀ hη_pos hη_le hSmooth hV hDef hΛ ht hMass hW_den
  have hev_r : ∀ᶠ n in atTop, r n < r₁ := hzero.eventually (gt_mem_nhds hr₁)
  refine ⟨δ_in, hδ_in, ?_⟩
  filter_upwards [hev, hev_r] with n hVn hr_lt
  dsimp only at hVn ⊢
  obtain ⟨V, hsum, hweak, hub, hlow⟩ := hVn
  refine ⟨V, hsum, hweak, hub, ?_, ?_⟩
  · intro l z hzl hzb
    have hsub : ball (q + r n • x₀) (a₀ * r n * δ_in) ⊆
        closedBall (q + r n • x₀) (2 * (a₀ * r n)) :=
      ball_subset_closedBall.trans (closedBall_subset_closedBall (by nlinarith [hδ_in.2, mul_pos ha₀.1 (hr n)]))
    have hzp := closedBall_macro_subset_punctured_ball q x₀ (hr n) hx₀ ha₀ (hsub hzb)
    obtain ⟨k, hk⟩ := hW_int z (hsum.support_subset l hzl) ⟨ball_subset_ball (by linarith) hzp.1, hzp.2⟩
    exact (unit_density_of_macro_components_weak hsum hzb hη_pos hη_small hk hub hlow).2 l hzl
  · intro z _ hzb k hk
    exact (unit_density_of_macro_components_weak hsum hzb hη_pos hη_small hk hub hlow).1

end WeakMacroUnitDensity

end LeanGeometry.Ilmanen1995
