module

public import LeanGeometry.Ilmanen1995.UnitComponentSmoothGraphs
public import LeanGeometry.Ilmanen1995.WeakShrinkerPointRemoval
public import LeanGeometry.Ilmanen1995.ShrinkerGraphMaximum
public import LeanGeometry.Ilmanen1995.EmbeddedSheetContact
public import LeanGeometry.Ilmanen1995.AnnularEndDecomposition
public import LeanGeometry.Ilmanen1995.EmbeddedRegularLocus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Point removal at isolated singularities for embedded tangent self-shrinkers

Formalizes **Ilmanen (1995), Theorem 2, Step 2** (pp. 27–28) in ambient
dimension `Module.finrank ℝ E = 3`:

1. **Topological winding-number rigidity on `S¹ × ℝ`**: Any continuous closed
   curve lifting `φ ↦ (cos φ, sin φ, f φ)` with period `2πκ` (`κ ≥ 2`) has a
   self-intersection by the intermediate value theorem applied to the shift
   difference `d(φ) = f(φ + 2π) - f(φ)`. Thus an embedded annular end around
   an isolated point `q ∈ Q` in `ℝ³` has branch index `κ = 1`.
2. **Weak shrinker extension across `q`**: Combines
   `surfaceVarifoldFirstVariation_eq_half_drift_of_dominated_sheet` and
   `surfaceVarifoldFirstVariation_eq_half_drift_of_punctured` to extend the
   local weak static shrinker equation from `B_{r₀}(q) \ {q}` to `B_{r₀}(q)`.
3. **Smoothness across `q` and negative-time evolution**: Applies
   `IsWeakStaticSurfaceShrinkerOn.exists_smooth_chart_of_submeasure` to a
   unit-density embedded annular end at `q` to obtain a full `C^∞` projected
   self-shrinker graph patch centered at `q` together with its self-similar
   negative-time mean curvature flow evolution.
4. **Strong maximum principle uniqueness of ends through `q`**: Two ordered
   classical self-shrinker graphs on a connected open domain containing `0`
   that both pass through `q` coincide everywhere by
   `eqOn_of_ordered_classicalShrinkerGraphs`, hence cannot be disjoint on the
   punctured domain.
5. **Global smoothness assembly**: Combines Worker 4's
   `HasIntegralGaussianBlowup.embedded_regular_locus_smooth` on `N \ Q` with
   isolated-point removal on `Q` (via Lemma 12 annular ends from
   `AnnularEndDecomposition.lean`) to conclude that `N = spt ‖ν_{-1}‖` is
   everywhere a smooth (`C^∞`) embedded 2-dimensional self-shrinker submanifold.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Metric
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

/-! ## Part 1: Embedded winding-number rigidity on `S¹ × ℝ` -/

section CylinderRigidity

/-- Any continuous function `f : ℝ → ℝ` of period `2πκ` with `κ ≥ 2` admits a
point `φ ∈ [0, 2π(κ - 1)]` where `f (φ + 2π) = f φ`. -/
public theorem exists_period_two_pi_collision {f : ℝ → ℝ} {κ : ℕ} (hκ : 2 ≤ κ)
    (hf : Continuous f) (hper : ∀ φ : ℝ, f (φ + 2 * Real.pi * κ) = f φ) :
    ∃ φ ∈ Icc (0 : ℝ) (2 * Real.pi * ((κ : ℝ) - 1)), f (φ + 2 * Real.pi) = f φ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi : 0 < 2 * Real.pi := by positivity
  let d : ℝ → ℝ := fun φ ↦ f (φ + 2 * Real.pi) - f φ
  have hd_cont : Continuous d := (hf.comp (continuous_id.add continuous_const)).sub hf
  have hsum : ∑ j ∈ Finset.range κ, d (2 * Real.pi * (j : ℝ)) = 0 := by
    have htele : ∀ n : ℕ, ∑ j ∈ Finset.range n, d (2 * Real.pi * (j : ℝ)) =
        f (2 * Real.pi * (n : ℝ)) - f 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        simp only [d, Nat.cast_succ]
        have harg : 2 * Real.pi * (n : ℝ) + 2 * Real.pi = 2 * Real.pi * ((n : ℝ) + 1) := by ring
        rw [harg]
        ring
    rw [htele κ]
    have h0 := hper 0
    rw [zero_add] at h0
    linarith
  have hκ_ge : (2 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
  by_cases h0 : d 0 = 0
  · exact ⟨0, ⟨le_rfl, by nlinarith⟩, sub_eq_zero.mp h0⟩
  · have hpair : ∃ a ∈ Icc (0 : ℝ) (2 * Real.pi * ((κ : ℝ) - 1)),
        ∃ b ∈ Icc (0 : ℝ) (2 * Real.pi * ((κ : ℝ) - 1)), d a ≤ 0 ∧ 0 ≤ d b := by
      by_cases hpos : 0 < d 0
      · have hneg : ∃ j ∈ Finset.range κ, d (2 * Real.pi * (j : ℝ)) < 0 := by
          by_contra! hall
          have hmem0 : (0 : ℕ) ∈ Finset.range κ := Finset.mem_range.mpr (by omega)
          have hgt : 0 < ∑ j ∈ Finset.range κ, d (2 * Real.pi * (j : ℝ)) := by
            refine Finset.sum_pos' (fun j hj ↦ hall j hj) ⟨0, hmem0, ?_⟩
            simpa using hpos
          linarith
        obtain ⟨j, hj, hdj⟩ := hneg
        have hj_le : (j : ℝ) ≤ (κ : ℝ) - 1 := by
          have hlt : j < κ := Finset.mem_range.mp hj
          have : (j : ℝ) + 1 ≤ (κ : ℝ) := by exact_mod_cast hlt
          linarith
        exact ⟨2 * Real.pi * (j : ℝ), ⟨by positivity, by nlinarith⟩,
          0, ⟨le_rfl, by nlinarith⟩, hdj.le, hpos.le⟩
      · have hneg0 : d 0 < 0 := lt_of_le_of_ne (le_of_not_gt hpos) h0
        have hpos_j : ∃ j ∈ Finset.range κ, 0 < d (2 * Real.pi * (j : ℝ)) := by
          by_contra! hall
          have hmem0 : (0 : ℕ) ∈ Finset.range κ := Finset.mem_range.mpr (by omega)
          have hlt : 0 < ∑ j ∈ Finset.range κ, (-d (2 * Real.pi * (j : ℝ))) :=
            Finset.sum_pos' (fun j hj ↦ neg_nonneg.mpr (hall j hj))
              ⟨0, hmem0, by simpa using neg_pos.mpr hneg0⟩
          rw [Finset.sum_neg_distrib] at hlt
          linarith
        obtain ⟨j, hj, hdj⟩ := hpos_j
        have hj_le : (j : ℝ) ≤ (κ : ℝ) - 1 := by
          have hlt : j < κ := Finset.mem_range.mp hj
          have : (j : ℝ) + 1 ≤ (κ : ℝ) := by exact_mod_cast hlt
          linarith
        exact ⟨0, ⟨le_rfl, by nlinarith⟩,
          2 * Real.pi * (j : ℝ), ⟨by positivity, by nlinarith⟩, hneg0.le, hdj.le⟩
    obtain ⟨a, ha, b, hb, hda, hdb⟩ := hpair
    have hmem : (0 : ℝ) ∈ Icc (d a) (d b) := ⟨hda, hdb⟩
    rcases le_total a b with hab | hba
    · obtain ⟨φ, hφab, hφ0⟩ := intermediate_value_Icc hab hd_cont.continuousOn hmem
      exact ⟨φ, ⟨ha.1.trans hφab.1, hφab.2.trans hb.2⟩, sub_eq_zero.mp hφ0⟩
    · obtain ⟨φ, hφba, hφ0⟩ := intermediate_value_Icc' hba hd_cont.continuousOn hmem
      exact ⟨φ, ⟨hb.1.trans hφba.1, hφba.2.trans ha.2⟩, sub_eq_zero.mp hφ0⟩

/-- On the cylinder `S¹ × ℝ`, a continuous closed curve lifting
`φ ↦ (cos φ, sin φ, f φ)` with period `2πκ` (`κ ≥ 2`) cannot be injective on
`[0, 2πκ)`: there exist distinct `φ₁, φ₂ ∈ [0, 2πκ)` with identical image. -/
public theorem exists_self_intersection_of_winding_ge_two {f : ℝ → ℝ} {κ : ℕ} (hκ : 2 ≤ κ)
    (hf : Continuous f) (hper : ∀ φ : ℝ, f (φ + 2 * Real.pi * κ) = f φ) :
    ∃ φ₁ φ₂ : ℝ, φ₁ ∈ Ico (0 : ℝ) (2 * Real.pi * κ) ∧ φ₂ ∈ Ico (0 : ℝ) (2 * Real.pi * κ) ∧
      φ₁ ≠ φ₂ ∧
      (Real.cos φ₁, Real.sin φ₁, f φ₁) = (Real.cos φ₂, Real.sin φ₂, f φ₂) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hκ_ge : (2 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
  obtain ⟨φ, ⟨hφ0, hφhi⟩, heq⟩ := exists_period_two_pi_collision hκ hf hper
  by_cases htop : φ = 2 * Real.pi * ((κ : ℝ) - 1)
  · have harg : φ + 2 * Real.pi = 2 * Real.pi * (κ : ℝ) := by rw [htop]; ring
    have hper0 : f (2 * Real.pi * (κ : ℝ)) = f 0 := by simpa using hper 0
    have hf0 : f 0 = f φ := by rw [← hper0, ← harg, heq]
    have hcos : Real.cos φ = Real.cos 0 := by
      have := Real.cos_add_two_pi φ
      rw [harg] at this
      have hκ_cos : Real.cos (2 * Real.pi * (κ : ℝ)) = 1 := by
        simpa [mul_comm, mul_assoc] using Real.cos_nat_mul_two_pi κ
      rw [Real.cos_zero, ← this, hκ_cos]
    have hsin : Real.sin φ = Real.sin 0 := by
      have := Real.sin_add_two_pi φ
      rw [harg] at this
      have hκ_sin : Real.sin (2 * Real.pi * (κ : ℝ)) = 0 := by
        have h := Real.sin_nat_mul_pi (2 * κ)
        convert h using 2
        push_cast; ring
      rw [Real.sin_zero, ← this, hκ_sin]
    refine ⟨0, φ, ⟨le_rfl, by nlinarith⟩, ⟨hφ0, by nlinarith⟩, by rw [htop]; nlinarith, ?_⟩
    simp [hcos, hsin, hf0]
  · have hlt : φ < 2 * Real.pi * ((κ : ℝ) - 1) := lt_of_le_of_ne hφhi htop
    refine ⟨φ, φ + 2 * Real.pi, ⟨hφ0, by nlinarith⟩, ⟨by linarith, by nlinarith⟩, by linarith, ?_⟩
    simp [Real.cos_add_two_pi, Real.sin_add_two_pi, heq]

/-- **Embedded winding-number rigidity (`κ = 1`)**: If a continuous `2πκ`-periodic
height function `f` (`κ ≥ 1`) defines an injective (embedded) closed curve
`φ ↦ (cos φ, sin φ, f φ)` on `[0, 2πκ)`, then `κ = 1`. -/
public theorem winding_eq_one_of_injective_cylinder_lift {f : ℝ → ℝ} {κ : ℕ} (hκ : 1 ≤ κ)
    (hf : Continuous f) (hper : ∀ φ : ℝ, f (φ + 2 * Real.pi * κ) = f φ)
    (hinj : Set.InjOn (fun φ : ℝ ↦ (Real.cos φ, Real.sin φ, f φ))
      (Ico (0 : ℝ) (2 * Real.pi * κ))) :
    κ = 1 := by
  by_contra hne
  have hge : 2 ≤ κ := by omega
  obtain ⟨φ₁, φ₂, h₁, h₂, hne', heq⟩ := exists_self_intersection_of_winding_ge_two hge hf hper
  exact hne' (hinj h₁ h₂ heq)

end CylinderRigidity

/-! ## Part 2: Weak shrinker extension & smoothness across an isolated point -/

section PointRemoval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- Extend the local weak static shrinker equation from the punctured ball
`B_{r₀}(q) \ {q}` across the isolated point `q` using a dominated submeasure
bound against a global weak static shrinker `W`. -/
public theorem isWeakStaticSurfaceShrinkerOn_ball_of_dominated
    {W V_end : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
    [IsFiniteMeasureOnCompacts V_end]
    (hW : IsWeakStaticSurfaceShrinker W) (q : E) {r₀ : ℝ}
    (hDom : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      surfaceVarifoldMass V_end (ball q r) ≤ surfaceVarifoldMass W (ball q r))
    (hPunct : IsWeakStaticSurfaceShrinkerOn V_end (ball q r₀ \ {q})) :
    IsWeakStaticSurfaceShrinkerOn V_end (ball q r₀) := by
  refine ⟨inferInstance, fun Y hY hK hU ↦ ?_⟩
  exact surfaceVarifoldFirstVariation_eq_half_drift_of_dominated_sheet V_end q hW hDom
    hPunct.2 hY hK hU

/-- Extend the local weak static shrinker equation from `B_{r₀}(q) \ {q}` across
`q` when `V_end` is restricted-dominated by a global weak static shrinker `W` on
`B_{r₀}(q)`. -/
public theorem isWeakStaticSurfaceShrinkerOn_ball_of_le_shrinker
    {W V_end : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
    [IsFiniteMeasureOnCompacts V_end]
    (hW : IsWeakStaticSurfaceShrinker W) (q : E) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hLe : V_end.restrict (Prod.fst ⁻¹' ball q r₀) ≤ W)
    (hPunct : IsWeakStaticSurfaceShrinkerOn V_end (ball q r₀ \ {q})) :
    IsWeakStaticSurfaceShrinkerOn V_end (ball q r₀) := by
  apply isWeakStaticSurfaceShrinkerOn_ball_of_dominated hW q _ hPunct
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
  have hsub : ball q r ⊆ ball q r₀ := ball_subset_ball hr.2.le
  calc
    surfaceVarifoldMass V_end (ball q r)
      = (surfaceVarifoldMass V_end).restrict (ball q r₀) (ball q r) := by
        rw [Measure.restrict_apply measurableSet_ball, inter_eq_self_of_subset_left hsub]
    _ = surfaceVarifoldMass (V_end.restrict (Prod.fst ⁻¹' ball q r₀)) (ball q r) := by
        rw [surfaceVarifoldMass, surfaceVarifoldMass,
          Measure.restrict_map measurable_fst measurableSet_ball]
    _ ≤ surfaceVarifoldMass W (ball q r) := Measure.map_mono hLe measurable_fst _

/-- Extend the local weak static shrinker equation from `B_{r₀}(q) \ {q}` across
`q` directly from a quadratic area bound `‖V_end‖(B_r(q)) ≤ D r²` (as provided
by Ilmanen's Lemma 12 with `κ = 1`). -/
public theorem isWeakStaticSurfaceShrinkerOn_ball_of_quadratic_area_bound
    {V_end : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts V_end]
    (q : E) {r₀ D : ℝ}
    (hMass : ∀ᶠ r in 𝓝[>] (0 : ℝ), (surfaceVarifoldMass V_end).real (ball q r) ≤ D * r ^ 2)
    (hPunct : IsWeakStaticSurfaceShrinkerOn V_end (ball q r₀ \ {q})) :
    IsWeakStaticSurfaceShrinkerOn V_end (ball q r₀) := by
  refine ⟨inferInstance, fun Y hY hK hU ↦ ?_⟩
  exact surfaceVarifoldFirstVariation_eq_half_drift_of_punctured V_end q hMass hPunct.2 hY hK hU

/-- An isolated embedded unit-density annular end approaching `q` inside
`B_{r₀}(q)` (Ilmanen 1995, Lemma 12 with `κ = 1`). -/
@[expose] public def HasEmbeddedAnnularEndAt
    (W : Measure (SurfaceVarifoldPoint E))
    (V_end : Measure (SurfaceVarifoldPoint E)) (q : E) (r₀ : ℝ) : Prop :=
  0 < r₀ ∧ IsFiniteMeasureOnCompacts V_end ∧
  V_end.restrict (Prod.fst ⁻¹' ball q r₀) ≤ W ∧
  q ∈ (surfaceVarifoldMass V_end).support ∧
  IsWeakStaticSurfaceShrinkerOn V_end (ball q r₀ \ {q}) ∧
  (surfaceVarifoldMass V_end).restrict (ball q r₀) =
    (μHE[2] : Measure E).restrict ((surfaceVarifoldMass V_end).support ∩ ball q r₀) ∧
  ∀ y ∈ ball q r₀, y ∈ (surfaceVarifoldMass V_end).support →
    Tendsto (fun r ↦ (surfaceVarifoldMass V_end).real (ball y r) / (Real.pi * r ^ 2))
      (𝓝[>] 0) (𝓝 1)

/-- **Ilmanen (1995), Theorem 2, Step 2 (core regularity)**: Every embedded
unit-density annular end approaching an isolated point `q` extends to a weak
static shrinker on all of `B_{r₀}(q)` and admits a smooth `C^∞` embedded
projected self-shrinker graph patch centered at `q`. -/
public theorem HasEmbeddedAnnularEndAt.smooth_at_center
    {W V_end : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
    {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E} {q : E} {r₀ : ℝ}
    (hW : IsWeakStaticSurfaceShrinker W)
    (hg : HasSurfaceTangentGraph W A θ τ)
    (hend : HasEmbeddedAnnularEndAt W V_end q r₀) :
    IsWeakStaticSurfaceShrinkerOn V_end (ball q r₀) ∧
    HasUnitSmoothShrinkerGraphAt V_end (ball q r₀) q := by
  obtain ⟨hr₀, hfin, hle, hqsupp, hPunct, harea, hden⟩ := hend
  let := hfin
  have hExt : IsWeakStaticSurfaceShrinkerOn V_end (ball q r₀) :=
    isWeakStaticSurfaceShrinkerOn_ball_of_le_shrinker hW q hr₀ hle hPunct
  have harea1 : (surfaceVarifoldMass V_end).restrict (ball q r₀) =
      ENNReal.ofReal 1 •
        (μHE[2] : Measure E).restrict ((surfaceVarifoldMass V_end).support ∩ ball q r₀) := by
    rw [ENNReal.ofReal_one, one_smul]
    exact harea
  obtain ⟨U, p, V, G, K, hj, hqU, hUU₀, hK, hjK, hw, hsm, hs, htan, hMass, hMark, _⟩ :=
    hExt.exists_smooth_chart_of_submeasure isOpen_ball hg hle ⟨hqsupp, mem_ball_self hr₀⟩
      zero_lt_one hden harea1
  rw [ENNReal.ofReal_one, one_smul] at hMass hMark
  exact ⟨hExt, U, p, V, G, K, hj, hqU, hUU₀, hK, hjK, hw, hsm, hs, htan, hMass, hMark⟩

/-- **Negative-time self-similar smooth evolution at the removed point `q`**. -/
public theorem HasEmbeddedAnnularEndAt.smooth_evolution_at_center
    {W V_end : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
    {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E} {q : E} {r₀ : ℝ}
    (hW : IsWeakStaticSurfaceShrinker W)
    (hg : HasSurfaceTangentGraph W A θ τ)
    (hend : HasEmbeddedAnnularEndAt W V_end q r₀) :
    ∃ (U : Set E) (p : E →L[ℝ] ℝ × ℝ) (V : Set (ℝ × ℝ)) (G : ℝ × ℝ → E),
      q ∈ U ∧ U ⊆ ball q r₀ ∧ p q ∈ V ∧ G (p q) = q ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × (ℝ × ℝ) ↦ Real.sqrt (-z.1) • G z.2) (Iio 0 ×ˢ V) ∧
      ∀ t < 0,
        let a := Real.sqrt (-t)
        let B := (fun z ↦ a⁻¹ • z) ⁻¹' U
        let B₀ := (fun z ↦ a⁻¹ • z) ⁻¹' ball q r₀
        let F := a • G
        let μₜ := dilateAreaMeasure a (surfaceVarifoldMass V_end)
        a • q ∈ μₜ.support ∩ B ∧ B ⊆ B₀ ∧
        IsProjectedSurfaceChart μₜ.support B (a⁻¹ • p) V F ∧
        μₜ.restrict B = dilateAreaMeasure a
          (((volume.withDensity (coareaAreaDensity G V)).restrict V).map G) ∧
        ∀ z ∈ V, chartShrinkerResidual (-t) F (![(1, 0), (0, 1)] : Fin 2 → ℝ × ℝ) 0 z = 0 ∧
          (Submodule.span ℝ (range (fun i ↦
            fderiv ℝ F z ((![(1, 0), (0, 1)] : Fin 2 → ℝ × ℝ) i))))ᗮ.starProjection
            (deriv (fun s ↦ Real.sqrt (-s) • G z) t) =
              chartMeanCurvatureVector F (![(1, 0), (0, 1)] : Fin 2 → ℝ × ℝ) z :=
  (hend.smooth_at_center hW hg).2.smooth_evolution

end PointRemoval

/-! ## Part 3: Strong maximum principle uniqueness of embedded ends through `q` -/

section EndUniqueness

/-- Two ordered classical self-shrinker graphs over a connected open domain `Ω`
containing `0` that both touch at `0` cannot be disjoint on `Ω \ {0}`. Thus at
most one embedded annular end can touch `q` from a given side. -/
public theorem not_disjoint_punctured_of_ordered_shrinker_graphs
    {Ω : Set (ℝ × ℝ)} {u v : ℝ × ℝ → ℝ}
    (ho : IsOpen Ω) (hc : IsPreconnected Ω)
    (hu : IsClassicalShrinkerGraphOn u Ω) (hv : IsClassicalShrinkerGraphOn v Ω)
    (hord : ∀ x ∈ Ω, v x ≤ u x) (h0 : (0 : ℝ × ℝ) ∈ Ω) (he0 : u 0 = v 0)
    (hne_pt : ∃ x ∈ Ω, x ≠ 0) :
    ¬ ∀ x ∈ Ω, x ≠ 0 → u x ≠ v x := by
  intro hdisj
  have heq : EqOn u v Ω :=
    eqOn_of_ordered_classicalShrinkerGraphs ho hc hu hv hord h0 he0
  obtain ⟨x, hxΩ, hxne⟩ := hne_pt
  exact hdisj x hxΩ hxne (heq hxΩ)

/-- **Maximum-principle uniqueness for two `HasUnitSmoothShrinkerGraphAt` ends
sharing a contact point `p` and tangent plane in `ℝ³`**: two distinct smooth
embedded shrinker ends passing through `p` with the same tangent plane cannot
be locally ordered and disjoint on the punctured neighborhood of `p`. -/
public theorem not_disjoint_punctured_of_ordered_unitSmoothShrinkerGraphs
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (e : OrthonormalBasis (Fin 3) ℝ E)
    {Z₁ Z₂ : Measure (SurfaceVarifoldPoint E)} {U₀₁ U₀₂ : Set E} {p : E}
    (h₁ : HasUnitSmoothShrinkerGraphAt Z₁ U₀₁ p)
    (h₂ : HasUnitSmoothShrinkerGraphAt Z₂ U₀₂ p)
    (hTan₁ : ∀ Q : SurfacePlane E,
      HasStrongSurfaceTangent (surfaceVarifoldMass Z₁).support p Q →
        ∀ v : E, Q.val v = v → ⟪v, e 2⟫_ℝ = 0)
    (hTan₂ : ∀ Q : SurfacePlane E,
      HasStrongSurfaceTangent (surfaceVarifoldMass Z₂).support p Q →
        ∀ v : E, Q.val v = v → ⟪v, e 2⟫_ℝ = 0) :
    ∃ (δ₀ : ℝ) (u₁ u₂ : ℝ × ℝ → ℝ),
      let y₀ := frameCoord e p
      let Ω := Metric.ball y₀ δ₀
      0 < δ₀ ∧
      (∀ y ∈ Ω, frameGraphParam e u₁ y ∈ (surfaceVarifoldMass Z₁).support) ∧
      (∀ y ∈ Ω, frameGraphParam e u₂ y ∈ (surfaceVarifoldMass Z₂).support) ∧
      (((∀ y ∈ Ω, u₁ y ≤ u₂ y) ∨ (∀ y ∈ Ω, u₂ y ≤ u₁ y)) →
        EqOn u₁ u₂ Ω ∧
        ∀ y ∈ Ω \ {y₀}, frameGraphParam e u₁ y = frameGraphParam e u₂ y) := by
  obtain ⟨δ₀, u₁, u₂, hδ₀, _, _, hmem₁, hmem₂, _, _, _, _, _, _, hcoinc⟩ :=
    exists_common_frame_coincidence_of_unitSmoothShrinkerGraphs e h₁ h₂ hTan₁ hTan₂
  refine ⟨δ₀, u₁, u₂, hδ₀, hmem₁, hmem₂, fun hord ↦ ?_⟩
  obtain ⟨heq, _⟩ := hcoinc hord
  exact ⟨heq, fun y hy ↦ by simp [frameGraphParam, heq hy.1]⟩

end EndUniqueness

/-! ## Part 4: Global smoothness assembly for embedded punctured decompositions -/

section GlobalAssembly

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- Clean integration structure connecting Worker 4's embedded regular locus
(`N \ Q`) with Track 3's isolated-point removal on `Q`. -/
@[expose] public def HasEmbeddedPuncturedDecomposition
    (W : Measure (SurfaceVarifoldPoint E)) (Q : Set E) : Prop :=
  IsWeakStaticSurfaceShrinker W ∧
  (∀ p ∈ (surfaceVarifoldMass W).support \ Q, IsSmoothEmbeddedShrinkerAt W p) ∧
  (∀ q ∈ Q, ∃ (r₀ : ℝ) (V_q : Measure (SurfaceVarifoldPoint E)),
    ball q r₀ ∩ Q ⊆ {q} ∧
    (surfaceVarifoldMass W).support ∩ ball q r₀ =
      (surfaceVarifoldMass V_q).support ∩ ball q r₀ ∧
    HasEmbeddedAnnularEndAt W V_q q r₀)

/-- **Global embedded smoothness from punctured decomposition**: Combining
embedded smoothness away from `Q` (Worker 4) with isolated-point removal on `Q`
yields that `spt ‖W‖` is everywhere a smooth (`C^∞`) embedded 2-dimensional
self-shrinker. -/
public theorem HasEmbeddedPuncturedDecomposition.smooth_everywhere
    {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
    {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E} {Q : Set E}
    (hg : HasSurfaceTangentGraph W A θ τ)
    (hdec : HasEmbeddedPuncturedDecomposition W Q) :
    ∀ p ∈ (surfaceVarifoldMass W).support, IsSmoothEmbeddedShrinkerAt W p := by
  intro p hp
  by_cases hQ : p ∈ Q
  · obtain ⟨r₀, V_p, _, hsupp, hend⟩ := hdec.2.2 p hQ
    exact ⟨ball p r₀, V_p, isOpen_ball, mem_ball_self hend.1, hsupp,
      (hend.smooth_at_center hdec.1 hg).2⟩
  · exact hdec.2.1 p ⟨hp, hQ⟩

end GlobalAssembly

end LeanGeometry.Ilmanen1995
