module

public import LeanGeometry.Ilmanen1995.BlowupChartAtlasInstance
public import LeanGeometry.Ilmanen1995.NestedUnitLimits
import all LeanGeometry.Ilmanen1995.MaterialComponents
import all LeanGeometry.Ilmanen1995.LabeledMaterialCuts
import all LeanGeometry.Ilmanen1995.NestedUnitLimits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Unconditional compatible shrinker chart atlas over `(ν (-1)).support \ Q`
(Ilmanen 1995, Theorem 1, Step 3)

This module constructs an unconditional `EmbeddedShrinkerChartAtlas E` over the regular locus
`(ν (-1)).support \ Q` directly from `HasIntegralGaussianBlowup` and `HasGaussianBlowupSelection`,
discharging the overlap compatibility conditions (`O_refl`, `O_symm`, `O_trans`, `O_sub`,
`isOpen_preimage_O`, `isClosed_O_in_inter`), exact range, fiber finiteness, exact multiplicity
count `Nat.card (Quotient (A.fiberSetoid z)) = θ z`, properness of `A.immersion` over `E \ Q`,
and exporting the material-component realization along the common diagonal subsequence
`diag : ℕ → ℕ`.

The proof avoids any PDE unique continuation by defining `z ∈ O i j` via eventual local
material-component coincidence
`compSet i k ∩ (S (diag k)).position ⁻¹' ball z r = compSet j k ∩ (S (diag k)).position ⁻¹' ball z r`
along a single Cantor-diagonalized subsequence `S' k = S (diag k)` (further stabilized on a
countable basis of balls via `exists_eventually_constant_bool_subseq`).
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology
open ProperImmersedSurfaceSlice

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

section Helpers

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- Any connected component of `A ⊆ B` is either contained in a given connected component
of `B` or disjoint from it. -/
private theorem materialComponent_subset_or_disjoint {X : Type*} [TopologicalSpace X]
    {A B : Set X} (hAB : A ⊆ B)
    (cA : ConnectedComponents ↥A) (cB : ConnectedComponents ↥B) :
    materialComponent cA ⊆ materialComponent cB ∨
      Disjoint (materialComponent cA) (materialComponent cB) := by
  let f := (continuous_inclusion hAB).connectedComponentsMap
  have hsub : materialComponent cA ⊆ materialComponent (f cA) := component_mono hAB cA
  by_cases h : f cA = cB
  · exact Or.inl (h ▸ hsub)
  · exact Or.inr ((component_disjoint B h).mono_left hsub)

/-- Every `materialComponent c` is nonempty. -/
private theorem materialComponent_nonempty {X : Type*} [TopologicalSpace X]
    {A : Set X} (c : ConnectedComponents ↥A) : (materialComponent c).Nonempty := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  exact ⟨x.val, x, rfl, rfl⟩

/-- Extract a strictly monotone subsequence from a frequently holding predicate. -/
private theorem exists_strictMono_of_frequently {p : ℕ → Prop} (hfreq : ∃ᶠ i in atTop, p i) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ i : ℕ, p (τ i) := by
  classical
  have hnext : ∀ N : ℕ, ∃ m : ℕ, N < m ∧ p m := fun N ↦ by
    obtain ⟨m, hm, hpm⟩ := (frequently_atTop.mp hfreq) (N + 1)
    exact ⟨m, by omega, hpm⟩
  let τ : ℕ → ℕ := Nat.rec (Classical.choose (hnext 0)) (fun _ prev ↦ Classical.choose (hnext prev))
  refine ⟨τ, strictMono_nat_of_lt_succ fun n ↦ (Classical.choose_spec (hnext (τ n))).1, fun n ↦ ?_⟩
  cases n with
  | zero => exact (Classical.choose_spec (hnext 0)).2
  | succ n => exact (Classical.choose_spec (hnext (τ n))).2

/-- Contrapositive of `measure_open_le_of_vague_tendsto`: if an open set `U` has limit
measure strictly larger than `C`, then eventually `μ i U > C`. -/
private theorem eventually_measure_open_gt_of_vague_tendsto
    {X ι : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : ι → Measure X} {l : Filter ι}
    {ν : Measure X} [ν.Regular]
    (hconv : ∀ f : X → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun i ↦ ∫ x, f x ∂μ i) l (𝓝 (∫ x, f x ∂ν)))
    {U : Set X} (hU : IsOpen U) {C : ℝ≥0∞} (hgt : C < ν U) :
    ∀ᶠ i in l, C < μ i U := by
  by_contra hnot
  have hfreq : ∃ᶠ i in l, μ i U ≤ C := by
    simpa only [not_eventually, not_lt] using hnot
  have : (l ⊓ 𝓟 {i | μ i U ≤ C}).NeBot := Filter.frequently_iff_neBot.mp hfreq
  have hle : ν U ≤ C :=
    measure_open_le_of_vague_tendsto (l := l ⊓ 𝓟 {i | μ i U ≤ C})
      (fun f hfc hfk ↦ (hconv f hfc hfk).mono_left inf_le_left)
      hU (eventually_inf_principal.mpr (Eventually.of_forall fun _ hi ↦ hi))
  exact hgt.not_ge hle

/-- If `μ₁ i + μ₂ i ≤ ν i` holds eventually, and the three sequences converge vaguely to
regular measures `L₁, L₂, V`, then `L₁ U + L₂ U ≤ V U` for every open set `U`. -/
private theorem measure_add_open_le_of_vague_tendsto
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {μ₁ μ₂ ν : ℕ → Measure X} [∀ i, IsFiniteMeasureOnCompacts (μ₁ i)]
    [∀ i, IsFiniteMeasureOnCompacts (μ₂ i)] [∀ i, IsFiniteMeasureOnCompacts (ν i)]
    {L₁ L₂ V : Measure X} [L₁.Regular] [L₂.Regular] [V.Regular]
    (h₁ : VagueMeasureTendsto μ₁ atTop L₁)
    (h₂ : VagueMeasureTendsto μ₂ atTop L₂)
    (hν : VagueMeasureTendsto ν atTop V)
    (hle : ∀ᶠ i in atTop, μ₁ i + μ₂ i ≤ ν i)
    {U : Set X} (hU : IsOpen U) :
    L₁ U + L₂ U ≤ V U := by
  have hcomp : ∀ {K₁ K₂ : Set X}, IsCompact K₁ → K₁ ⊆ U → IsCompact K₂ → K₂ ⊆ U →
      L₁ K₁ + L₂ K₂ ≤ V U := by
    intro K₁ K₂ hK₁ hK₁U hK₂ hK₂U
    let K := K₁ ∪ K₂
    have hK : IsCompact K := hK₁.union hK₂
    have hKU : K ⊆ U := union_subset hK₁U hK₂U
    obtain ⟨f, hfK, hf0, hfC, hf01⟩ := exists_continuous_one_zero_of_isCompact
      hK hU.isClosed_compl (disjoint_compl_right_iff_subset.mpr hKU)
    have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ (hf01 x).1
    have hf_le1 : ∀ x, f x ≤ 1 := fun x ↦ (hf01 x).2
    have hL₁K : L₁ K₁ ≤ ENNReal.ofReal (∫ x, f x ∂L₁) :=
      (f.continuous.integrable_of_hasCompactSupport hfC).measure_le_integral
        (.of_forall hf_nn) (fun x hx ↦ (hfK (Or.inl hx)).ge)
    have hL₂K : L₂ K₂ ≤ ENNReal.ofReal (∫ x, f x ∂L₂) :=
      (f.continuous.integrable_of_hasCompactSupport hfC).measure_le_integral
        (.of_forall hf_nn) (fun x hx ↦ (hfK (Or.inr hx)).ge)
    have hsum_lim : Tendsto (fun i ↦ (∫ x, f x ∂μ₁ i) + (∫ x, f x ∂μ₂ i)) atTop
        (𝓝 ((∫ x, f x ∂L₁) + (∫ x, f x ∂L₂))) :=
      (h₁ f f.continuous hfC).add (h₂ f f.continuous hfC)
    have hV_lim : Tendsto (fun i ↦ ∫ x, f x ∂ν i) atTop (𝓝 (∫ x, f x ∂V)) :=
      hν f f.continuous hfC
    have hint_le : (∫ x, f x ∂L₁) + (∫ x, f x ∂L₂) ≤ ∫ x, f x ∂V := by
      refine le_of_tendsto_of_tendsto hsum_lim hV_lim ?_
      filter_upwards [hle] with i hi
      have h1i : Integrable f (μ₁ i) := f.continuous.integrable_of_hasCompactSupport hfC
      have h2i : Integrable f (μ₂ i) := f.continuous.integrable_of_hasCompactSupport hfC
      rw [← integral_add_measure h1i h2i]
      exact integral_mono_measure hi (.of_forall hf_nn)
        (f.continuous.integrable_of_hasCompactSupport hfC)
    have hi1_nn : 0 ≤ ∫ x, f x ∂L₁ := integral_nonneg hf_nn
    have hi2_nn : 0 ≤ ∫ x, f x ∂L₂ := integral_nonneg hf_nn
    calc L₁ K₁ + L₂ K₂
        ≤ ENNReal.ofReal (∫ x, f x ∂L₁) + ENNReal.ofReal (∫ x, f x ∂L₂) := add_le_add hL₁K hL₂K
      _ = ENNReal.ofReal ((∫ x, f x ∂L₁) + (∫ x, f x ∂L₂)) :=
          (ENNReal.ofReal_add hi1_nn hi2_nn).symm
      _ ≤ ENNReal.ofReal (∫ x, f x ∂V) := ENNReal.ofReal_le_ofReal hint_le
      _ ≤ V U := integral_le_measure (fun x _ ↦ hf_le1 x) (fun x hx ↦ (hf0 hx).le)
  by_cases hVtop : V U = ⊤
  · rw [hVtop]; exact le_top
  have hK1_le : ∀ K₁ : Set X, IsCompact K₁ → K₁ ⊆ U → L₁ K₁ + L₂ U ≤ V U := by
    intro K₁ hK₁ hK₁U
    have hK1_fin : L₁ K₁ ≠ ⊤ :=
      ne_top_of_le_ne_top hVtop ((le_add_right le_rfl).trans
        (hcomp hK₁ hK₁U isCompact_empty (empty_subset U)))
    have hL2_le : L₂ U ≤ V U - L₁ K₁ := by
      rw [hU.measure_eq_iSup_isCompact (μ := L₂)]
      refine iSup_le fun K₂ ↦ iSup_le fun hK₂U ↦ iSup_le fun hK₂ ↦ ?_
      rw [ENNReal.le_sub_iff_add_le_left hK1_fin (hcomp hK₁ hK₁U isCompact_empty (empty_subset U) |>.trans' (le_add_right le_rfl))]
      exact hcomp hK₁ hK₁U hK₂ hK₂U
    calc L₁ K₁ + L₂ U
        ≤ L₁ K₁ + (V U - L₁ K₁) := add_le_add_right hL2_le _
      _ = V U := add_tsub_cancel_of_le ((le_add_right le_rfl).trans
          (hcomp hK₁ hK₁U isCompact_empty (empty_subset U)))
  have hL2_le_V : L₂ U ≤ V U := by
    simpa only [measure_empty, zero_add] using hK1_le ∅ isCompact_empty (empty_subset U)
  have hL2_fin : L₂ U ≠ ⊤ := ne_top_of_le_ne_top hVtop hL2_le_V
  have hL1_le : L₁ U ≤ V U - L₂ U := by
    rw [hU.measure_eq_iSup_isCompact (μ := L₁)]
    refine iSup_le fun K₁ ↦ iSup_le fun hK₁U ↦ iSup_le fun hK₁ ↦ ?_
    rw [ENNReal.le_sub_iff_add_le_right hL2_fin hL2_le_V]
    exact hK1_le K₁ hK₁ hK₁U
  calc L₁ U + L₂ U
      ≤ (V U - L₂ U) + L₂ U := add_le_add_left hL1_le _
    _ = V U := tsub_add_cancel_of_le hL2_le_V

/-- If `μ i` and `ν i` agree when restricted to an open set `U` along a sequence, and converge
vaguely to regular measures `L₁, L₂`, then `x ∈ L₁.support ↔ x ∈ L₂.support` for all `x ∈ U`. -/
private theorem support_mem_iff_of_eventually_restrict_eq
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {μ ν : ℕ → Measure X} {L₁ L₂ : Measure X} [L₁.Regular] [L₂.Regular]
    (h₁ : VagueMeasureTendsto μ atTop L₁)
    (h₂ : VagueMeasureTendsto ν atTop L₂)
    {U : Set X} (hU : IsOpen U)
    (heq : ∀ᶠ i in atTop, (μ i).restrict U = (ν i).restrict U)
    {x : X} (hxU : x ∈ U) :
    x ∈ L₁.support ↔ x ∈ L₂.support := by
  have hdir : ∀ {α β : ℕ → Measure X} {A B : Measure X} [A.Regular] [B.Regular],
      VagueMeasureTendsto α atTop A → VagueMeasureTendsto β atTop B →
      (∀ᶠ i in atTop, (α i).restrict U = (β i).restrict U) →
      x ∈ A.support → x ∈ B.support := by
    intro α β A B _ _ hα hβ he hxs
    rw [Measure.mem_support_iff_forall]
    intro O hxO
    obtain ⟨O', hO'_sub, hO'_open, hxO'⟩ := mem_nhds_iff.mp hxO
    by_contra hzero
    have hB0 : B (O' ∩ U) = 0 :=
      nonpos_iff_eq_zero.mp ((measure_mono (inter_subset_left.trans hO'_sub)).trans
        (le_of_eq (nonpos_iff_eq_zero.mp (not_lt.mp hzero))))
    have hA_gt : 0 < A (O' ∩ U) :=
      ((Measure.mem_support_iff_forall x).mp hxs (O' ∩ U) ((hO'_open.inter hU).mem_nhds ⟨hxO', hxU⟩))
        |>.bot_lt
    have hOU : IsOpen (O' ∩ U) := hO'_open.inter hU
    have hle : A (O' ∩ U) ≤ B (O' ∩ U) := by
      rw [hOU.measure_eq_iSup_isCompact (μ := A)]
      refine iSup_le fun K ↦ iSup_le fun hKOU ↦ iSup_le fun hK ↦ ?_
      obtain ⟨f, hfK, hf0, hfC, hf01⟩ := exists_continuous_one_zero_of_isCompact
        hK hOU.isClosed_compl (disjoint_compl_right_iff_subset.mpr hKOU)
      have hAK : A K ≤ ENNReal.ofReal (∫ y, f y ∂A) :=
        (f.continuous.integrable_of_hasCompactSupport hfC).measure_le_integral
          (.of_forall fun y ↦ (hf01 y).1) (fun y hy ↦ (hfK hy).ge)
      have hB_int : ENNReal.ofReal (∫ y, f y ∂B) ≤ B (O' ∩ U) :=
        integral_le_measure (fun y _ ↦ (hf01 y).2) (fun y hy ↦ (hf0 hy).le)
      refine hAK.trans ((le_of_tendsto_of_tendsto
        ((ENNReal.continuous_ofReal.tendsto _).comp (hα f f.continuous hfC))
        ((ENNReal.continuous_ofReal.tendsto _).comp (hβ f f.continuous hfC)) ?_).trans hB_int)
      filter_upwards [he] with i hi
      apply ENNReal.ofReal_le_ofReal
      have hsupp : ∀ y, y ∉ U → f y = 0 := fun y hy ↦ hf0 (fun h ↦ hy h.2)
      have hi1 : ∫ y, f y ∂α i = ∫ y, f y ∂(α i).restrict U :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero hsupp).symm
      have hi2 : ∫ y, f y ∂β i = ∫ y, f y ∂(β i).restrict U :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero hsupp).symm
      dsimp only
      rw [hi1, hi2, hi]
    exact (hA_gt.trans_le hle).not_ge hB0.le
  exact ⟨hdir h₁ h₂ heq, hdir h₂ h₁ (heq.mono fun _ h ↦ h.symm)⟩

/-- `surfaceVarifoldMass (Y.partVarifold A)` restricted to `U` depends only on `A ∩ position ⁻¹' U`. -/
private theorem mass_partVarifold_restrict_eq_of_inter_eq
    (Y : ProperImmersedSurfaceSlice M E) {A B : Set M} {U : Set E}
    (hU : MeasurableSet U) (hinter : A ∩ Y.position ⁻¹' U = B ∩ Y.position ⁻¹' U) :
    (surfaceVarifoldMass (Y.partVarifold A)).restrict U =
      (surfaceVarifoldMass (Y.partVarifold B)).restrict U := by
  ext S hS
  rw [Measure.restrict_apply hS, Measure.restrict_apply hS,
    mass_part _ _ (hS.inter hU), mass_part _ _ (hS.inter hU)]
  congr 1
  ext x
  simp only [mem_inter_iff, mem_preimage]
  constructor
  · rintro ⟨hxA, hxS, hxU⟩
    have hxB : x ∈ B ∩ Y.position ⁻¹' U := hinter ▸ ⟨hxA, hxU⟩
    exact ⟨hxB.1, hxS, hxU⟩
  · rintro ⟨hxB, hxS, hxU⟩
    have hxA : x ∈ A ∩ Y.position ⁻¹' U := hinter.symm ▸ ⟨hxB, hxU⟩
    exact ⟨hxA.1, hxS, hxU⟩

omit [BorelSpace M] [BorelSpace E] in
/-- Subsequence stability of `HasNestedMaterialCuts`. -/
public theorem HasNestedMaterialCuts.comp_strictMono
    {S : ℕ → ProperImmersedSurfaceSlice M E} {p : E} {m : ℕ}
    (h : HasNestedMaterialCuts S p m) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    HasNestedMaterialCuts (S ∘ σ) p m := by
  filter_upwards [h] with a ha
  exact ⟨hσ.tendsto_atTop.eventually ha.1,
    fun s hs ↦ hσ.tendsto_atTop.eventually (ha.2.1 s hs),
    fun b hb ↦ hσ.tendsto_atTop.eventually (ha.2.2 b hb)⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- A compact ball inside an open ball lies inside a strictly smaller open ball. -/
private theorem closedBall_subset_ball_lt {p z : E} {ρ s : ℝ}
    (hsub : Metric.closedBall z ρ ⊆ Metric.ball p s) :
    ∃ u < s, Metric.closedBall z ρ ⊆ Metric.ball p u := by
  have hK : IsCompact (Metric.closedBall z ρ) := isCompact_closedBall z ρ
  rcases (Metric.closedBall z ρ).eq_empty_or_nonempty with hempty | hne
  · exact ⟨s - 1, sub_lt_self s zero_lt_one, hempty ▸ empty_subset _⟩
  obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hne
    (continuous_id.dist continuous_const : Continuous (fun w ↦ dist w p)).continuousOn
  obtain ⟨u, hu, hus⟩ := exists_between (Metric.mem_ball.mp (hsub hx))
  exact ⟨u, hus, fun w hw ↦ Metric.mem_ball.mpr ((hmax hw).trans_lt hu)⟩

end Helpers

section SeedCover

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- Pre-diagonalization seed: a center `p ∈ (ν (-1)).support \ Q`, multiplicity `m > 0`,
and scale `a > 0` carrying `HasNestedMaterialCuts S p m` with `closedBall p (a * 2) ⊆ Qᶜ`. -/
private structure CutSeed (M E : Type*)
    [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (S : ℕ → ProperImmersedSurfaceSlice M E) (W : Measure (SurfaceVarifoldPoint E))
    (ν : ℝ → Measure E) (θ : E → ℝ) (Q : Set E) where
  center : E
  aScale : ℝ
  aScale_pos : 0 < aScale
  mult : ℕ
  mult_pos : 0 < mult
  density_center : θ center = (mult : ℝ)
  mem_support : center ∈ (ν (-1)).support \ Q
  closedBall_subset_compl : Metric.closedBall center (aScale * 2) ⊆ Qᶜ
  nested : HasNestedMaterialCuts S center mult
  good_scale : ∀ (prev : ℕ → ℕ), StrictMono prev →
    ∃ (τ : ℕ → ℕ) (s : ℝ) (V : Fin mult → Measure (SurfaceVarifoldPoint E)),
      StrictMono τ ∧ s ∈ Icc aScale (aScale * 2) ∧
      HasEmbeddedComponentSequenceId (S ∘ (prev ∘ τ)) center aScale s (1 / 8) V ∧
      HasLocalUnitComponents W θ center s V ∧
      (ν (-1)).support ∩ Metric.ball center s =
        ⋃ j, (surfaceVarifoldMass (V j)).support ∩ Metric.ball center s ∧
      (∀ z ∈ Metric.ball center s, θ z =
        (Nat.card {j // z ∈ (surfaceVarifoldMass (V j)).support} : ℝ)) ∧
      (∀ j, (∀ z ∈ Metric.ball center s, ∀ r ∈ Ioc (0 : ℝ) s,
        (surfaceVarifoldMass (V j)).real (Metric.ball z r) ≤ Real.pi * (1 + 1 / 8) * r ^ 2) ∧
        ∀ z ∈ (surfaceVarifoldMass (V j)).support ∩ Metric.ball center s,
          HasUnitSmoothShrinkerGraphAt (V j) (Metric.ball center s) z)

omit [Nonempty M] in
private theorem exists_cutSeed_at
    {ν : ℝ → Measure E} {W : Measure (SurfaceVarifoldPoint E)} {A : Set E} {θ : E → ℝ}
    {τ_tan : A → SurfacePlane E} {S : ℕ → ProperImmersedSurfaceSlice M E} {Q : Set E}
    [W.Regular]
    (hQ_closed : IsClosed Q)
    (hW : surfaceVarifoldMass W = ν (-1))
    (hg : HasSurfaceTangentGraph W A θ τ_tan)
    (hθ : HasIntegralPlaneTangents W θ)
    (hv : VagueMeasureTendsto (fun i ↦ (S i).varifold) atTop W)
    (he : ∀ R, 0 < R → Tendsto (fun i ↦ (S i).defectEnergy 1 R) atTop (𝓝 0))
    {p : E} (hp : p ∈ (ν (-1)).support \ Q)
    {m : ℕ} (hm : 0 < m) (hθp : θ p = (m : ℝ))
    (hn : HasNestedMaterialCuts S p m)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ seed : CutSeed M E S W ν θ Q, seed.center = p ∧ 4 * seed.aScale < δ := by
  obtain ⟨rQ, hrQ_pos, hrQ_sub⟩ := Metric.isOpen_iff.mp hQ_closed.isOpen_compl p hp.2
  let d : ℝ := min (1 / 8) (1 / ((m : ℝ) + 1))
  have hd : 0 < d := by unfold d; positivity
  have hd' : (m : ℝ) * d < 1 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg m)).trans_lt ?_
    rw [← mul_div_assoc, mul_one, div_lt_one (by positivity)]
    exact lt_add_one _
  have hθp_W : p ∈ (surfaceVarifoldMass W).support := hW.symm ▸ hp.1
  obtain ⟨_, ht_p, _⟩ := hθ p hθp_W
  rw [hθp] at ht_p
  have hb : Real.pi < Real.pi * (1 + d) := by linarith only [mul_pos Real.pi_pos hd]
  have hsmall_Q : ∀ᶠ a : ℝ in 𝓝[>] 0, a * 2 < rQ := by
    filter_upwards [(eventually_lt_nhds (half_pos hrQ_pos)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))] with a ha
    linarith
  have hsmall_δ : ∀ᶠ a : ℝ in 𝓝[>] 0, 4 * a < δ := by
    filter_upwards [(eventually_lt_nhds (show (0 : ℝ) < δ / 4 by positivity)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))] with a ha
    linarith
  have ha_pos_ev : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  have hev := ha_pos_ev.and <|
    hsmall_Q.and <| hsmall_δ.and <|
    (hn.component_mass hv ht_p he).and (hn.embedded_components hv ht_p he hb)
  obtain ⟨a, ha_pos, haQ, haδ, hcm, hgood⟩ := hev.exists
  have hcb_Q : Metric.closedBall p (a * 2) ⊆ Qᶜ :=
    (Metric.closedBall_subset_ball haQ).trans hrQ_sub
  refine ⟨{
    center := p
    aScale := a
    aScale_pos := ha_pos
    mult := m
    mult_pos := hm
    density_center := hθp
    mem_support := hp
    closedBall_subset_compl := hcb_Q
    nested := hn
    good_scale := ?_
  }, rfl, haδ⟩
  intro prev hprev
  have hprev_tend := hprev.tendsto_atTop
  have hgood' := hprev_tend.eventually hgood
  have hlow := hcm.2 (Real.pi / 2) (half_lt_self Real.pi_pos) (Real.pi + 1) (lt_add_one _)
  obtain ⟨N, hN⟩ := hgood'.exists_forall_of_atTop
  let g (i : ℕ) := N + i
  have hg_mono : StrictMono g := fun _ _ hi ↦ Nat.add_lt_add_left hi N
  choose t ht using fun i ↦ (hN (g i) (Nat.le_add_right N i)).1
  choose A_cut hA_cut using fun i ↦ label_cut (ht i)
  obtain ⟨s, hs, τ₁, hτ₁, hτ₁s⟩ := (isCompact_Icc (a := a) (b := a * 2)).tendsto_subseq
    (x := t) (fun i ↦ Ioo_subset_Icc_self (ht i).1)
  obtain ⟨τ₂, V, R, hτ₂, hr, hrr, hc', hw, hw'⟩ :=
    IsComponentLabeling.exists_joint_limit (X := (S ∘ prev) ∘ (g ∘ τ₁))
      (t := t ∘ τ₁) (A := A_cut ∘ τ₁)
      (fun i ↦ hA_cut (τ₁ i)) hτ₁s (hv.comp (hprev_tend.comp (hg_mono.comp hτ₁).tendsto_atTop))
  let ψ := τ₁ ∘ τ₂
  have hψ : StrictMono ψ := hτ₁.comp hτ₂
  have hts : Tendsto (t ∘ ψ) atTop (𝓝 s) := hτ₁s.comp hτ₂.tendsto_atTop
  let τ := g ∘ ψ
  have hτ : StrictMono τ := hg_mono.comp hψ
  have hφ : StrictMono (prev ∘ τ) := hprev.comp hτ
  have hU (i j) : IsClosedEmbedding ((A_cut (ψ i) j).domRestrict (S (prev (τ i))).position) ∧
      ∀ z ∈ Metric.closedBall p (t (ψ i)), ∀ ρ ∈ Ioc (0 : ℝ) (t (ψ i)),
        (S (prev (τ i))).area.real
          (A_cut (ψ i) j ∩ (S (prev (τ i))).position ⁻¹' Metric.ball z ρ) <
          Real.pi * (1 + d) * ρ ^ 2 := by
    obtain ⟨hr', e, heq⟩ := hA_cut (ψ i)
    rw [heq]
    exact (hN (τ i) (Nat.le_add_right N (ψ i))).2 _ hr' (e j)
  have hseq : HasEmbeddedComponentSequenceId (S ∘ (prev ∘ τ)) p a s (1 / 8) V := by
    refine ⟨hr, t ∘ ψ, A_cut ∘ ψ, hts, fun i ↦ hA_cut (ψ i), fun i j ↦ ⟨(hU i j).1, ?_⟩, hc'⟩
    intro z hz ρ hρ
    exact ((hU i j).2 _ hz _ hρ).trans_le (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add_right (min_le_left _ _) _) Real.pi_nonneg)
      (sq_nonneg _))
  have hloc : HasLocalUnitComponents W θ p s V := by
    refine unit_components_of_counts (X := S ∘ (prev ∘ τ)) (A := A_cut ∘ ψ) (t := t ∘ ψ)
      (fun i ↦ hA_cut (ψ i)) hts (hv.comp hφ.tendsto_atTop)
      (fun R hR ↦ (he R hR).comp hφ.tendsto_atTop) hc' ⟨hr, R, hrr, hw, hw'⟩ hθ hd hd'
      (fun i j ↦ (hU i j).2) (lt_of_lt_of_le ha_pos hs.1) ?_
    intro j
    filter_upwards [hlow] with r hr'
    filter_upwards [hφ.tendsto_atTop.eventually hr'] with i hi
    obtain ⟨hr'', e, heq⟩ := hA_cut (ψ i)
    dsimp only [Function.comp_apply]
    rw [heq]
    exact (hi _ hr'' (e j)).1.le
  have hsup : (ν (-1)).support ∩ Metric.ball p s =
      ⋃ j, (surfaceVarifoldMass (V j)).support ∩ Metric.ball p s := by
    rw [← hW]; exact hloc.support_inter_ball
  refine ⟨τ, s, V, hτ, hs, hseq, hloc, hsup, fun z hz ↦ hloc.count hg hz, fun j ↦ ?_⟩
  refine ⟨fun z hz r hr_mem ↦ ?_, fun z hz ↦ hloc.smooth_graph hg j hz⟩
  have : (V j).Regular := hr j
  have : IsFiniteMeasureOnCompacts (surfaceVarifoldMass (V j)) :=
    isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  have hbound_lt : ∀ ρ ∈ Ioo (0 : ℝ) s,
      (surfaceVarifoldMass (V j)) (Metric.ball z ρ) ≤
        ENNReal.ofReal (Real.pi * (1 + 1 / 8) * ρ ^ 2) := by
    intro ρ hρ
    apply measure_open_le_of_vague_tendsto (hc' j).surfaceVarifoldMass Metric.isOpen_ball
    filter_upwards [hts.eventually (Ioi_mem_nhds (Metric.mem_ball.mp hz)),
      hts.eventually (Ioi_mem_nhds hρ.2)] with i hzi hri
    rw [mass_part _ _ Metric.isOpen_ball.measurableSet]
    have hfin_i : (S (prev (τ i))).area
        (A_cut (ψ i) j ∩ (S (prev (τ i))).position ⁻¹' Metric.ball z ρ) ≠ ⊤ := by
      let := (S (prev (τ i))).area_compact_finite
      exact ne_top_of_le_ne_top
        ((S (prev (τ i))).proper.isCompact_preimage (isCompact_closedBall z ρ)).measure_lt_top.ne
        (measure_mono (inter_subset_right.trans (preimage_mono Metric.ball_subset_closedBall)))
    refine (ENNReal.le_ofReal_iff_toReal_le hfin_i (by positivity)).mpr ?_
    exact ((hU i j).2 z (Metric.mem_closedBall.mpr hzi.le) ρ ⟨hρ.1, hri.le⟩).le.trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add_right (min_le_left _ _) _) Real.pi_nonneg)
        (sq_nonneg _))
  by_cases hlt : r < s
  · have hbd := hbound_lt r ⟨hr_mem.1, hlt⟩
    exact (ENNReal.le_ofReal_iff_toReal_le (hbd.trans_lt ENNReal.ofReal_lt_top).ne
      (by positivity)).mp hbd
  · have hreq : r = s := le_antisymm hr_mem.2 (not_lt.mp hlt)
    subst hreq
    have hUnion : Metric.ball z r =
        ⋃ n : ℕ, Metric.ball z (max (r / 2) (r - 1 / ((n : ℝ) + 1))) := by
      ext w
      simp only [Metric.mem_ball, mem_iUnion]
      constructor
      · intro hw
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hw)
        exact ⟨n, lt_of_lt_of_le (by linarith) (le_max_right _ _)⟩
      · rintro ⟨n, hw⟩
        exact hw.trans (max_lt (half_lt_self hr_mem.1) (sub_lt_self r (by positivity)))
    have hdir : Monotone (fun n : ℕ ↦ Metric.ball z (max (r / 2) (r - 1 / ((n : ℝ) + 1)))) := by
      intro n₁ n₂ hle
      apply Metric.ball_subset_ball
      refine max_le_max_left _ ?_
      have : 1 / ((n₂ : ℝ) + 1) ≤ 1 / ((n₁ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hle)
      linarith
    have hbd : (surfaceVarifoldMass (V j)) (Metric.ball z r) ≤
        ENNReal.ofReal (Real.pi * (1 + 1 / 8) * r ^ 2) := by
      rw [hUnion, hdir.measure_iUnion]
      refine iSup_le fun n ↦ ?_
      let ρ := max (r / 2) (r - 1 / ((n : ℝ) + 1))
      have hρ_pos : 0 < ρ := lt_of_lt_of_le (half_pos hr_mem.1) (le_max_left _ _)
      have hρ_lt : ρ < r := max_lt (half_lt_self hr_mem.1) (sub_lt_self r (by positivity))
      refine (hbound_lt ρ ⟨hρ_pos, hρ_lt⟩).trans (ENNReal.ofReal_le_ofReal ?_)
      have hsq : ρ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hρ_pos.le hρ_lt.le 2
      nlinarith [Real.pi_pos]
    exact (ENNReal.le_ofReal_iff_toReal_le (hbd.trans_lt ENNReal.ofReal_lt_top).ne
      (by positivity)).mp hbd

omit [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M] [Nonempty M] in
/-- Extract finitely many `SmoothChartPatch`es whose **half-radius closed core balls**
`ball coreCenter (coreRadius / 2)` cover `spt (b.comp j) ∩ closedBall b.center (b.radius / 2)`,
preserving `ball = b` and `sheetIdx = j` literally. -/
private theorem exists_finite_half_patches_for_sheet
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ}
    (b : SmoothComponentBall M E S W ν θ) (j : Fin b.mult) :
    ∃ (k : ℕ) (P : Fin k → SmoothChartPatch M E S W ν θ),
      (∀ a : Fin k, (P a).ball = b ∧
        (P a).sheetSupport = (surfaceVarifoldMass (b.comp j)).support) ∧
      (surfaceVarifoldMass (b.comp j)).support ∩ Metric.closedBall b.center (b.radius / 2) ⊆
        ⋃ a : Fin k, Metric.ball (P a).coreCenter ((P a).coreRadius / 2) := by
  classical
  let K := (surfaceVarifoldMass (b.comp j)).support ∩ Metric.closedBall b.center (b.radius / 2)
  have hK_compact : IsCompact K :=
    (isCompact_closedBall b.center (b.radius / 2)).of_isClosed_subset
      (Measure.isClosed_support.inter Metric.isClosed_closedBall) inter_subset_right
  have hK_sub : K ⊆ (surfaceVarifoldMass (b.comp j)).support ∩ Metric.ball b.center b.radius :=
    inter_subset_inter_right _ (Metric.closedBall_subset_ball (by linarith [b.radius_pos]))
  have hpt' : ∀ z : ↥K, ∃ (U : Set E) (p : E →L[ℝ] Plane) (V : Set Plane) (G : Plane → E)
      (h : IsProjectedSurfaceChart (surfaceVarifoldMass (b.comp j)).support U p V G)
      (ρ : ℝ), 0 < ρ ∧ Metric.closedBall z.val ρ ⊆ U ∧ U ⊆ Metric.ball b.center b.radius ∧
      ContDiffOn ℝ ∞ G V ∧ (∀ a ∈ V, chartShrinkerResidual 1 G frame 0 a = 0) := by
    intro z
    obtain ⟨U, p, V, G, _, hchart, hzU, hU_sub, _, _, _, hsm, hsh, _, _, _⟩ :=
      b.smooth_at j z.val (hK_sub z.property)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hchart.1 z.val hzU.2
    exact ⟨U, p, V, G, hchart, r / 2, by linarith,
      (Metric.closedBall_subset_ball (by linarith)).trans hr_sub, hU_sub, hsm, hsh⟩
  choose U p V G hchart ρ hρ_pos hρ_sub hU_sub hsm hsh using hpt'
  obtain ⟨t, ht⟩ := hK_compact.elim_finite_subcover
    (fun z : ↥K ↦ Metric.ball z.val (ρ z / 2))
    (fun _ ↦ Metric.isOpen_ball)
    (fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (by linarith [hρ_pos ⟨z, hz⟩])⟩)
  let e : Fin t.card ≃ ↥t := (Fintype.equivFinOfCardEq (by simp)).symm
  let P (a : Fin t.card) : SmoothChartPatch M E S W ν θ :=
    let z := (e a).val
    { ball := b
      sheetIdx := j
      U := U z
      proj := p z
      V := V z
      G := G z
      chart := hchart z
      U_subset_ball := hU_sub z
      smooth := hsm z
      shrinker := hsh z
      coreCenter := z.val
      coreRadius := ρ z
      coreRadius_pos := hρ_pos z
      closedCore_subset_U := hρ_sub z }
  refine ⟨t.card, P, fun a ↦ ⟨rfl, rfl⟩, fun x hx ↦ ?_⟩
  obtain ⟨z, hz_mem, hxz⟩ := mem_iUnion₂.mp (ht hx)
  exact mem_iUnion.mpr ⟨e.symm ⟨z, hz_mem⟩, by simpa [P, Equiv.apply_symm_apply] using hxz⟩

end SeedCover

section AtlasResult

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- Complete package returned by `exists_unconditional_shrinker_chart_atlas`:
an `EmbeddedShrinkerChartAtlas E` over `(ν (-1)).support \ Q`, exact range, fiber finiteness,
exact multiplicity `Nat.card (Quotient (A.fiberSetoid z)) = θ z`, properness over `E \ Q`,
and the explicit diagonal material-component realization along `diag : ℕ → ℕ`. -/
public structure UnconditionalShrinkerAtlasData (M E : Type*)
    [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (S : ℕ → ProperImmersedSurfaceSlice M E) (W : Measure (SurfaceVarifoldPoint E))
    (ν : ℝ → Measure E) (θ : E → ℝ) (Q : Set E) where
  /-- Common strictly monotone diagonal subsequence. -/
  diag : ℕ → ℕ
  strictMono_diag : StrictMono diag
  /-- The glued regular self-shrinker chart atlas. -/
  atlas : EmbeddedShrinkerChartAtlas E
  /-- Exact range of the immersion `A.immersion`. -/
  range_eq : range atlas.immersion = (ν (-1)).support \ Q
  /-- Local finiteness of chart windows at every regular point. -/
  fiber_finite : ∀ z ∈ (ν (-1)).support \ Q, {i : atlas.ι | z ∈ atlas.D i ∩ atlas.U i}.Finite
  /-- Exact fiber multiplicity equals the Gaussian density `θ z`. -/
  fiber_mult : ∀ z ∈ (ν (-1)).support \ Q,
    (Nat.card (Quotient (atlas.fiberSetoid z)) : ℝ) = θ z
  /-- Properness of `A.immersion` over every compact `K' ⊆ Qᶜ`. -/
  isCompact_preimage : ∀ K' : Set E, IsCompact K' → K' ⊆ Qᶜ →
    IsCompact (atlas.immersion ⁻¹' K')
  /-- Material component sequence in `M` realizing each chart sheet along `S ∘ diag`. -/
  compSet : atlas.ι → ℕ → Set M
  /-- Tail index after which `compSet i k` is a genuine connected component of a regular cut. -/
  tailIdx : atlas.ι → ℕ
  /-- Unit-density varifold limit of each chart sheet. -/
  sheetVarifold : atlas.ι → Measure (SurfaceVarifoldPoint E)
  /-- Each chart's `D i` equals the mass support of `sheetVarifold i`. -/
  D_eq_support : ∀ i, atlas.D i = (surfaceVarifoldMass (sheetVarifold i)).support
  /-- Vague convergence of each chart's material component along `S ∘ diag`. -/
  tendsto_compSet : ∀ i,
    VagueMeasureTendsto
      (fun k ↦ (S (diag (tailIdx i + k))).partVarifold (compSet i (tailIdx i + k)))
      atTop (sheetVarifold i)
  /-- Overlap characterization via eventual local material-component coincidence. -/
  O_iff_local_eq : ∀ i j z, z ∈ atlas.O i j ↔
    z ∈ (atlas.D i ∩ atlas.U i) ∩ (atlas.D j ∩ atlas.U j) ∧
    ∃ r > 0, Metric.ball z r ⊆ atlas.U i ∩ atlas.U j ∧
      ∀ᶠ k in atTop,
        compSet i k ∩ (S (diag k)).position ⁻¹' Metric.ball z r =
        compSet j k ∩ (S (diag k)).position ⁻¹' Metric.ball z r
  /-- Overlap area lower bound for genus transfer (`hTransfer`):
  if `z ∈ O i j`, then on some small ball `ball z r ⊆ U i ∩ U j`, eventually
  `(S (diag k)).area (compSet i k ∩ compSet j k ∩ f_k⁻¹(ball z r)) ≥ (3 / 4) * π * r ^ 2`. -/
  O_imp_area_lower : ∀ i j z, z ∈ atlas.O i j →
    ∃ r > 0, Metric.closedBall z r ⊆ atlas.U i ∩ atlas.U j ∧
      ∀ᶠ k in atTop, ENNReal.ofReal ((3 / 4 : ℝ) * Real.pi * r ^ 2) ≤
        (S (diag k)).area (compSet i k ∩ compSet j k ∩ (S (diag k)).position ⁻¹' Metric.ball z r)
  /-- Every chart sheet satisfies `HasUnitSmoothShrinkerGraphAt` at every point of `D i ∩ U i`. -/
  smooth_graph_at : ∀ i, ∀ z ∈ atlas.D i ∩ atlas.U i,
    HasUnitSmoothShrinkerGraphAt (sheetVarifold i) (atlas.U i) z
  /-- Eventual open/closedness, closed-embedding injectivity, and unit-density area upper bound
  `< π * (1 + 1 / 8) * r ^ 2` of each material sheet component `compSet i k` over `atlas.U i`. -/
  eventually_embedded_compSet : ∀ i, ∃ R_i > 0, ∀ᶠ k in atTop,
    IsClosed (compSet i k) ∧
    IsOpen (compSet i k ∩ (S (diag k)).position ⁻¹' atlas.U i) ∧
    Topology.IsClosedEmbedding ((compSet i k).domRestrict (S (diag k)).position) ∧
    ∀ z ∈ atlas.U i, ∀ r ∈ Ioc (0 : ℝ) R_i,
      (S (diag k)).area.real (compSet i k ∩ (S (diag k)).position ⁻¹' Metric.ball z r) <
        Real.pi * (1 + 1 / 8) * r ^ 2
  /-- Off the overlap set `atlas.O i j`, `compSet i k` and `compSet j k` are eventually disjoint
  over a small open ball around any point of `(atlas.D i ∩ atlas.U i) ∩ (atlas.D j ∩ atlas.U j)`. -/
  O_compl_eventually_disjoint : ∀ i j,
    ∀ z ∈ (atlas.D i ∩ atlas.U i) ∩ (atlas.D j ∩ atlas.U j),
      z ∉ atlas.O i j →
      ∃ r > 0, ∀ᶠ k in atTop,
        compSet i k ∩ compSet j k ∩ (S (diag k)).position ⁻¹' Metric.ball z r = ∅

omit [Nonempty M] in
set_option maxHeartbeats 1600000 in
/-- **Unconditional compatible shrinker chart atlas over `(ν (-1)).support \ Q`**
(Ilmanen 1995, Theorem 1, Step 3). -/
public theorem exists_unconditional_shrinker_chart_atlas
    {F : ℝ × M → E} {μ ν : ℝ → Measure E} {σ : ℝ → Measure M} {y : E} {T : ℝ}
    {W : Measure (SurfaceVarifoldPoint E)} {A_tan : Set E} {θ : E → ℝ}
    {τ_tan : A_tan → SurfacePlane E} {P : ℝ → E → SurfacePlane E} {d : ℝ}
    {k_seq t_seq : ℕ → ℝ} {S : ℕ → ProperImmersedSurfaceSlice M E}
    {Λ : Measure E} [Λ.Regular] {C : ℝ} {B_fn : ℝ → ℝ}
    (h : HasIntegralGaussianBlowup μ y T ν W A_tan θ τ_tan P d)
    (hsel : HasGaussianBlowupSelection F σ y T k_seq t_seq S W (ν (-1)) Λ C B_fn)
    {Q : Set E} {ε : ℝ}
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B_fn)
    (hcut_all : ∀ p ∈ (ν (-1)).support \ Q,
      ∃ m : ℕ, 0 < m ∧ θ p = m ∧ HasNestedMaterialCuts S p m) :
    Nonempty (UnconditionalShrinkerAtlasData M E S W ν θ Q) := by
  classical
  obtain ⟨_, hWreg, _, hW, hg, _, hθ, _, _, _, _⟩ := h
  have : W.Regular := hWreg
  have hQ_closed : IsClosed Q := hQ.2.2.2.1
  have hQ_fin : ∀ R : ℝ, 0 ≤ R → (Q ∩ Metric.closedBall (0 : E) R).Finite :=
    fun R hR ↦ (hQ.2.2.2.2.2.1 R hR).1
  have hv : VagueMeasureTendsto (fun i ↦ (S i).varifold) atTop W := hsel.1.2.2.2.2.1
  have he : ∀ R, 0 < R → Tendsto (fun i ↦ (S i).defectEnergy 1 R) atTop (𝓝 0) := hsel.1.unit_defect
  have hN_closed : IsClosed (ν (-1)).support := Measure.isClosed_support
  -- Step 1: Cover `(ν (-1)).support \ Q` by a countable locally finite family of `CutSeed`s.
  have hstage_sub : ∀ m : ℕ, openStage Q m ∩ (ν (-1)).support ⊆
      compactBand (ν (-1)).support Q (m + 1) := by
    intro m x ⟨hxo, hxN⟩
    refine ⟨⟨hxN, Metric.mem_closedBall.mpr (by
      have := Metric.mem_ball.mp hxo.1; push_cast; linarith)⟩, ?_⟩
    intro hxU
    obtain ⟨q, ⟨hqQ, _⟩, hxB⟩ := mem_iUnion₂.mp hxU
    have hdxq : dist x q < 1 / (((m + 1 : ℕ) : ℝ) + 1) := Metric.mem_ball.mp hxB
    have hdx : dist x 0 < (m : ℝ) + 1 := Metric.mem_ball.mp hxo.1
    have hle1 : 1 / (((m + 1 : ℕ) : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; push_cast; linarith
    have hq_in : dist q 0 ≤ (m : ℝ) + 2 := by
      have h1 := dist_triangle q x 0; rw [dist_comm q x] at h1; linarith
    have heq : 1 / (((m + 1 : ℕ) : ℝ) + 1) = 1 / ((m : ℝ) + 2) := by push_cast; ring
    exact hxo.2 (mem_iUnion₂.mpr ⟨q, ⟨hqQ, Metric.mem_closedBall.mpr hq_in⟩,
      Metric.mem_closedBall.mpr (by rw [← heq]; exact hdxq.le)⟩)
  have h0_compact : IsCompact (compactBand (ν (-1)).support Q 2) :=
    isCompact_compactBand hN_closed 2
  have hseed0 : ∀ p ∈ compactBand (ν (-1)).support Q 2,
      ∃ s : CutSeed M E S W ν θ Q, s.center = p := by
    intro p hp
    have hp_diff := compactBand_subset_diff _ Q 2 hp
    obtain ⟨m, hm, hθp, hn⟩ := hcut_all p hp_diff
    obtain ⟨sd, hsd_eq, _⟩ := exists_cutSeed_at hQ_closed hW hg hθ hv he hp_diff hm hθp hn zero_lt_one
    exact ⟨sd, hsd_eq⟩
  choose f0 hf0_eq using fun p : ↥(compactBand (ν (-1)).support Q 2) ↦ hseed0 p.val p.property
  obtain ⟨t0, ht0⟩ := h0_compact.elim_finite_subcover
    (fun p : ↥(compactBand (ν (-1)).support Q 2) ↦ Metric.ball (f0 p).center ((f0 p).aScale / 2))
    (fun _ ↦ Metric.isOpen_ball)
    (fun p hp ↦ mem_iUnion.mpr ⟨⟨p, hp⟩, by
      rw [hf0_eq]; exact Metric.mem_ball_self (half_pos (f0 ⟨p, hp⟩).aScale_pos)⟩)
  let e0 : Fin t0.card ≃ ↥t0 := (Fintype.equivFinOfCardEq (by simp)).symm
  have hshell : ∀ n : ℕ,
      let S_n := compactBand (ν (-1)).support Q (n + 3) \ openStage Q (n + 1)
      ∃ (m : ℕ) (sd : Fin m → CutSeed M E S W ν θ Q),
        S_n ⊆ ⋃ a : Fin m, Metric.ball (sd a).center ((sd a).aScale / 2) ∧
        ∀ a : Fin m, Disjoint (Metric.ball (sd a).center ((sd a).aScale * 2))
          (compactBand (ν (-1)).support Q n) := by
    intro n S_n
    have hSn_compact : IsCompact S_n := by
      refine (isCompact_compactBand hN_closed (n + 3)).of_isClosed_subset ?_ sdiff_subset
      have hK_closed : IsClosed (compactBand (ν (-1)).support Q (n + 3)) :=
        (hN_closed.inter Metric.isClosed_closedBall).sdiff (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball)
      exact hK_closed.sdiff (isOpen_openStage (hQ_fin (((n + 1 : ℕ) : ℝ) + 2) (by positivity)))
    have hδ_pos : (0 : ℝ) < 1 / (((n : ℝ) + 1) * ((n : ℝ) + 3)) := by positivity
    have hpt : ∀ p ∈ S_n, ∃ sd : CutSeed M E S W ν θ Q,
        sd.center = p ∧ 4 * sd.aScale < 1 / (((n : ℝ) + 1) * ((n : ℝ) + 3)) := by
      intro p hp
      have hp_diff := compactBand_subset_diff _ Q (n + 3) hp.1
      obtain ⟨m, hm, hθp, hn⟩ := hcut_all p hp_diff
      exact exists_cutSeed_at hQ_closed hW hg hθ hv he hp_diff hm hθp hn hδ_pos
    choose f hf_eq hf_lt using fun p : ↥S_n ↦ hpt p.val p.property
    obtain ⟨t, ht⟩ := hSn_compact.elim_finite_subcover
      (fun p : ↥S_n ↦ Metric.ball (f p).center ((f p).aScale / 2))
      (fun _ ↦ Metric.isOpen_ball)
      (fun p hp ↦ mem_iUnion.mpr ⟨⟨p, hp⟩, by
        rw [hf_eq]; exact Metric.mem_ball_self (half_pos (f ⟨p, hp⟩).aScale_pos)⟩)
    let e : Fin t.card ≃ ↥t := (Fintype.equivFinOfCardEq (by simp)).symm
    refine ⟨t.card, fun a ↦ f (e a).val, ?_, ?_⟩
    · intro x hx
      obtain ⟨p, hp_mem, hxp⟩ := mem_iUnion₂.mp (ht hx)
      exact mem_iUnion.mpr ⟨e.symm ⟨p, hp_mem⟩, by simpa only [Equiv.apply_symm_apply] using hxp⟩
    · intro a
      rw [Set.disjoint_left]
      intro x hx_ball hx_band
      have hmem : (f (e a).val).center ∈ S_n := by rw [hf_eq]; exact (e a).val.property
      have hsep : 1 / (((n : ℝ) + 1) * ((n : ℝ) + 3)) ≤ dist (f (e a).val).center x := by
        have hden_pos : (0 : ℝ) < ((n : ℝ) + 1) * ((n : ℝ) + 3) := by positivity
        by_cases hball : (f (e a).val).center ∈ Metric.ball (0 : E) (((n + 1 : ℕ) : ℝ) + 1)
        · have hxU : (f (e a).val).center ∈ ⋃ q ∈ Q ∩ Metric.closedBall (0 : E) (((n + 1 : ℕ) : ℝ) + 2),
              Metric.closedBall q (1 / (((n + 1 : ℕ) : ℝ) + 2)) := by
            by_contra hnot; exact hmem.2 ⟨hball, hnot⟩
          obtain ⟨q, ⟨hqQ, _⟩, hxq⟩ := mem_iUnion₂.mp hxU
          have hx_dist : 1 / ((n : ℝ) + 1) ≤ dist x q := by
            by_contra hlt; push Not at hlt
            have hx1 : dist x 0 ≤ (n : ℝ) + 1 := Metric.mem_closedBall.mp hx_band.1.2
            have hle1 : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
            have hq_in : dist q 0 ≤ (n : ℝ) + 2 := by
              have h1 := dist_triangle q x 0; rw [dist_comm q x] at h1; linarith
            exact hx_band.2 (mem_iUnion₂.mpr ⟨q, ⟨hqQ, Metric.mem_closedBall.mpr hq_in⟩,
              Metric.mem_ball.mpr hlt⟩)
          have hxq' : dist (f (e a).val).center q ≤ 1 / ((n : ℝ) + 3) := by
            have := Metric.mem_closedBall.mp hxq; convert this using 2; push_cast; ring
          have htri := dist_triangle x (f (e a).val).center q
          have hdiff : 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 3) =
              2 / (((n : ℝ) + 1) * ((n : ℝ) + 3)) := by field_simp; ring
          have hge : 1 / (((n : ℝ) + 1) * ((n : ℝ) + 3)) ≤
              2 / (((n : ℝ) + 1) * ((n : ℝ) + 3)) := by gcongr; norm_num
          rw [dist_comm (f (e a).val).center x]; linarith
        · have hgx : ((n : ℝ) + 2) ≤ dist (f (e a).val).center 0 := by
            have : ¬dist (f (e a).val).center 0 < (((n + 1 : ℕ) : ℝ) + 1) := by
              simpa [Metric.mem_ball] using hball
            push_cast at this; linarith
          have hlz : dist x 0 ≤ (n : ℝ) + 1 := Metric.mem_closedBall.mp hx_band.1.2
          have htri := dist_triangle (f (e a).val).center x 0
          have h1 : 1 / (((n : ℝ) + 1) * ((n : ℝ) + 3)) ≤ 1 := by
            rw [div_le_one hden_pos]; nlinarith
          linarith
      have hlt : dist x (f (e a).val).center < (f (e a).val).aScale * 2 := Metric.mem_ball.mp hx_ball
      rw [dist_comm] at hlt
      linarith [hf_lt (e a).val, (f (e a).val).aScale_pos]
  choose m_sh sd_sh hsd_cov hsd_disj using hshell
  let IB : Type := Fin t0.card ⊕ Σ n : ℕ, Fin (m_sh n)
  let seedData : IB → CutSeed M E S W ν θ Q :=
    Sum.elim (fun a ↦ f0 (e0 a).val) (fun ⟨n, a⟩ ↦ sd_sh n a)
  have hIB_cover : ∀ x ∈ (ν (-1)).support \ Q,
      ∃ ib : IB, x ∈ Metric.ball (seedData ib).center ((seedData ib).aScale / 2) := by
    intro x hx
    have hex : ∃ k : ℕ, x ∈ openStage Q k := by
      obtain ⟨k, hk⟩ := exists_openStage_superset hQ_closed isCompact_singleton
        (singleton_subset_iff.mpr hx.2)
      exact ⟨k, hk rfl⟩
    let k₀ : ℕ := Nat.find hex
    have hk₀ : x ∈ openStage Q k₀ := Nat.find_spec hex
    by_cases hle1 : k₀ ≤ 1
    · have hxK : x ∈ compactBand (ν (-1)).support Q 2 :=
        compactBand_mono _ Q (by omega) (hstage_sub k₀ ⟨hk₀, hx.1⟩)
      obtain ⟨p, hp_mem, hxp⟩ := mem_iUnion₂.mp (ht0 hxK)
      exact ⟨Sum.inl (e0.symm ⟨p, hp_mem⟩), by simpa [seedData, Equiv.apply_symm_apply] using hxp⟩
    · have hnot : x ∉ openStage Q (k₀ - 1) := Nat.find_min hex (by omega)
      have hxK : x ∈ compactBand (ν (-1)).support Q ((k₀ - 2) + 3) := by
        have heq : (k₀ - 2) + 3 = k₀ + 1 := by omega
        rw [heq]; exact hstage_sub k₀ ⟨hk₀, hx.1⟩
      have hxU : x ∉ openStage Q ((k₀ - 2) + 1) := by
        have heq : (k₀ - 2) + 1 = k₀ - 1 := by omega
        rwa [heq]
      obtain ⟨a, hxa⟩ := mem_iUnion.mp (hsd_cov (k₀ - 2) ⟨hxK, hxU⟩)
      exact ⟨Sum.inr ⟨k₀ - 2, a⟩, hxa⟩
  -- Handle the degenerate empty case.
  by_cases hIB_empty : IsEmpty IB
  · have hdiff_empty : (ν (-1)).support \ Q = ∅ := by
      ext x; simp only [mem_empty_iff_false, iff_false]
      intro hx
      obtain ⟨ib, _⟩ := hIB_cover x hx
      exact hIB_empty.false ib
    let A_empty : EmbeddedShrinkerChartAtlas E :=
      { ι := PEmpty
        countable_ι := inferInstance
        decidableEq_ι := inferInstance
        U := PEmpty.elim
        D := PEmpty.elim
        p := PEmpty.elim
        V := PEmpty.elim
        G := PEmpty.elim
        chart := fun i ↦ i.elim
        smooth := fun i ↦ i.elim
        shrinker := fun i ↦ i.elim
        O := fun i ↦ i.elim
        O_refl := fun i ↦ i.elim
        O_symm := fun i ↦ i.elim
        O_trans := fun i ↦ i.elim
        O_sub := fun i ↦ i.elim
        isOpen_preimage_O := fun i ↦ i.elim
        isClosed_O_in_inter := fun i ↦ i.elim }
    refine ⟨{
      diag := id
      strictMono_diag := strictMono_id
      atlas := A_empty
      range_eq := by rw [hdiff_empty, A_empty.range_immersion]; ext x; simp [A_empty]
      fiber_finite := fun z hz ↦ (hdiff_empty ▸ hz).elim
      fiber_mult := fun z hz ↦ (hdiff_empty ▸ hz).elim
      isCompact_preimage := fun _ _ _ ↦ by
        have : IsEmpty A_empty.manifold := ⟨fun q ↦ Quotient.inductionOn q fun x ↦ x.1.elim⟩
        rw [Set.eq_empty_of_isEmpty (A_empty.immersion ⁻¹' _)]; exact isCompact_empty
      compSet := PEmpty.elim
      tailIdx := PEmpty.elim
      sheetVarifold := PEmpty.elim
      D_eq_support := fun i ↦ i.elim
      tendsto_compSet := fun i ↦ i.elim
      O_iff_local_eq := fun i ↦ i.elim
      O_imp_area_lower := fun i ↦ i.elim
      smooth_graph_at := fun i ↦ i.elim
      eventually_embedded_compSet := fun i ↦ i.elim
      O_compl_eventually_disjoint := fun i ↦ i.elim
    }⟩
  -- Step 2: Cantor diagonalization across `IB`.
  have : Nonempty IB := not_isEmpty_iff.mp hIB_empty
  let P_diag (ib : IB) (T_seq : ℕ → ProperImmersedSurfaceSlice M E) : Prop :=
    ∃ (s : ℝ) (V : Fin (seedData ib).mult → Measure (SurfaceVarifoldPoint E)),
      s ∈ Icc (seedData ib).aScale ((seedData ib).aScale * 2) ∧
      HasEmbeddedComponentSequenceId T_seq (seedData ib).center (seedData ib).aScale s (1 / 8) V ∧
      HasLocalUnitComponents W θ (seedData ib).center s V ∧
      (ν (-1)).support ∩ Metric.ball (seedData ib).center s =
        ⋃ j, (surfaceVarifoldMass (V j)).support ∩ Metric.ball (seedData ib).center s ∧
      (∀ z ∈ Metric.ball (seedData ib).center s, θ z =
        (Nat.card {j // z ∈ (surfaceVarifoldMass (V j)).support} : ℝ)) ∧
      (∀ j, (∀ z ∈ Metric.ball (seedData ib).center s, ∀ r ∈ Ioc (0 : ℝ) s,
        (surfaceVarifoldMass (V j)).real (Metric.ball z r) ≤ Real.pi * (1 + 1 / 8) * r ^ 2) ∧
        ∀ z ∈ (surfaceVarifoldMass (V j)).support ∩ Metric.ball (seedData ib).center s,
          HasUnitSmoothShrinkerGraphAt (V j) (Metric.ball (seedData ib).center s) z)
  have hP_sub : ∀ {ib : IB} {T_seq : ℕ → ProperImmersedSurfaceSlice M E} {u : ℕ → ℕ},
      StrictMono u → P_diag ib T_seq → P_diag ib (T_seq ∘ u) := by
    intro ib T_seq u hu ⟨s, V, hs, ⟨hreg, t, A_c, ht, hlab, hemb, hvag⟩, hloc, hsup, hcnt, hV⟩
    refine ⟨s, V, hs, ⟨hreg, t ∘ u, A_c ∘ u, ht.comp hu.tendsto_atTop,
      fun i ↦ hlab (u i), fun i j ↦ hemb (u i) j,
      fun j ↦ (hvag j).comp hu.tendsto_atTop⟩, hloc, hsup, hcnt, hV⟩
  have hstep : ∀ (ib : IB) (prev : ℕ → ℕ), StrictMono prev →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ P_diag ib (S ∘ (prev ∘ τ)) := by
    intro ib prev hprev
    obtain ⟨τ, s, V, hτ, hrest⟩ := (seedData ib).good_scale prev hprev
    exact ⟨τ, hτ, s, V, hrest⟩
  obtain ⟨diag₀, hdiag₀_mono, hdiag₀_P⟩ := exists_common_diagonal_of_step S P_diag hP_sub hstep
  choose tail_b htail_b using hdiag₀_P
  choose s_b V_b hs_b hseq_b hloc_b hsup_b hcnt_b hV_b using htail_b
  have hseq_unpack : ∀ ib : IB,
      (∀ j, (V_b ib j).Regular) ∧
      ∃ (t : ℕ → ℝ) (A_c : ℕ → Fin (seedData ib).mult → Set M),
        Tendsto t atTop (𝓝 (s_b ib)) ∧
        (∀ k, (S (diag₀ (tail_b ib + k))).IsComponentLabeling
          (seedData ib).center (seedData ib).aScale (t k) (seedData ib).mult (A_c k)) ∧
        (∀ k j, IsClosedEmbedding ((A_c k j).domRestrict (S (diag₀ (tail_b ib + k))).position) ∧
          ∀ z ∈ Metric.closedBall (seedData ib).center (t k), ∀ r ∈ Ioc (0 : ℝ) (t k),
            (S (diag₀ (tail_b ib + k))).area.real
              (A_c k j ∩ (S (diag₀ (tail_b ib + k))).position ⁻¹' Metric.ball z r) <
              Real.pi * (1 + 1 / 8) * r ^ 2) ∧
        ∀ j, VagueMeasureTendsto (fun k ↦ (S (diag₀ (tail_b ib + k))).partVarifold (A_c k j))
          atTop (V_b ib j) := fun ib ↦ hseq_b ib
  choose hreg_b hrest_b using hseq_unpack
  choose t₀_b A₀_b ht₀_b hlab₀_b hemb₀_b hvag₀_b using hrest_b
  -- Build a `SmoothComponentBall` over `S ∘ diag₀` to extract the countable patch index `I`.
  let Bdata₀ (ib : IB) : SmoothComponentBall M E (S ∘ diag₀) W ν θ :=
    { center := (seedData ib).center
      aScale := (seedData ib).aScale
      radius := s_b ib
      radius_pos := lt_of_lt_of_le (seedData ib).aScale_pos (hs_b ib).1
      mult := (seedData ib).mult
      mult_pos := (seedData ib).mult_pos
      density_center := (seedData ib).density_center
      comp := V_b ib
      seq := ⟨hreg_b ib, fun k ↦ tail_b ib + k, t₀_b ib, A₀_b ib,
        fun _ _ hlt ↦ Nat.add_lt_add_left hlt (tail_b ib), ht₀_b ib, hlab₀_b ib, hemb₀_b ib, hvag₀_b ib⟩
      local_unit := hloc_b ib
      support_eq := hsup_b ib
      density_eq := hcnt_b ib
      area_upper := fun j ↦ (hV_b ib j).1
      smooth_at := fun j ↦ (hV_b ib j).2 }
  choose kp Pdata₀ hPdata₀_eq hPdata₀_cov using fun (ib : IB) (j : Fin (Bdata₀ ib).mult) ↦
    exists_finite_half_patches_for_sheet (Bdata₀ ib) j
  let I : Type := Σ (ib : IB) (j : Fin (Bdata₀ ib).mult), Fin (kp ib j)
  let compSet₀ : I → ℕ → Set M := fun ⟨ib, j, _⟩ k ↦
    if h : tail_b ib ≤ k then A₀_b ib (k - tail_b ib) j else ∅
  -- Step 3: Stabilize pairwise coincidence on a countable basis of open balls via
  -- `exists_eventually_constant_bool_subseq`.
  obtain ⟨basis, hbasis_cnt, _, hbasis_is⟩ := TopologicalSpace.exists_countable_basis E
  have : Countable basis := hbasis_cnt.to_subtype
  let κ := I × I × ↥basis
  let ind (k : ℕ) (x : κ) : Bool :=
    decide (compSet₀ x.1 k ∩ (S (diag₀ k)).position ⁻¹' x.2.2.val =
      compSet₀ x.2.1 k ∩ (S (diag₀ k)).position ⁻¹' x.2.2.val)
  obtain ⟨σ, hσ_mono, hσ_const⟩ := exists_eventually_constant_bool_subseq ind
  -- Pass to the final common subsequence `diag := diag₀ ∘ σ`!
  let diag : ℕ → ℕ := diag₀ ∘ σ
  have hdiag_mono : StrictMono diag := hdiag₀_mono.comp hσ_mono
  let S' (k : ℕ) : ProperImmersedSurfaceSlice M E := S (diag k)
  let compSet : I → ℕ → Set M := fun i k ↦ compSet₀ i (σ k)
  let tailIdx : I → ℕ := fun ⟨ib, _, _⟩ ↦ tail_b ib
  let sheetVarifold : I → Measure (SurfaceVarifoldPoint E) := fun ⟨ib, j, _⟩ ↦ V_b ib j
  -- Note: since `StrictMono σ`, we have `k ≤ σ k` for all `k`!
  -- So for `k ≥ tail_b ib`, `σ k ≥ tail_b ib`!
  have hcomp_is_cc : ∀ (i : I) (k : ℕ), tailIdx i ≤ k →
      ∃ c : ConnectedComponents ↥((S' k).position ⁻¹'
        Metric.closedBall (seedData i.1).center (t₀_b i.1 (σ k - tailIdx i))),
        compSet i k = materialComponent c := by
    rintro ⟨ib, j, a⟩ k hk
    have hσk : tail_b ib ≤ σ k := hk.trans (hσ_mono.id_le k)
    have hlab := hlab₀_b ib (σ k - tail_b ib)
    rw [Nat.add_sub_cancel' hσk] at hlab
    obtain ⟨_, e, he⟩ := hlab
    exact ⟨e j, by simp [compSet, compSet₀, tailIdx, hσk, he j]⟩
  have htend_comp : ∀ i : I,
      VagueMeasureTendsto
        (fun k ↦ (S' (tailIdx i + k)).partVarifold (compSet i (tailIdx i + k)))
        atTop (sheetVarifold i) := by
    rintro ⟨ib, j, a⟩
    let u (k : ℕ) : ℕ := σ (tail_b ib + k) - tail_b ib
    have hu_mono : StrictMono u := by
      intro k₁ k₂ hlt
      have h1 : tail_b ib ≤ σ (tail_b ib + k₁) := (Nat.le_add_right _ _).trans (hσ_mono.id_le _)
      have h2 : σ (tail_b ib + k₁) < σ (tail_b ib + k₂) :=
        hσ_mono (Nat.add_lt_add_left hlt (tail_b ib))
      exact Nat.sub_lt_sub_right h1 h2
    have heq : (fun k ↦ (S' (tail_b ib + k)).partVarifold (compSet ⟨ib, j, a⟩ (tail_b ib + k))) =
        (fun k ↦ (S (diag₀ (tail_b ib + k))).partVarifold (A₀_b ib k j)) ∘ u := by
      ext k
      have hle : tail_b ib ≤ σ (tail_b ib + k) := (Nat.le_add_right _ _).trans (hσ_mono.id_le _)
      simp only [Function.comp_apply, S', diag, compSet, compSet₀, u, hle, dite_true,
        Nat.add_sub_cancel' hle]
    change VagueMeasureTendsto _ atTop (V_b ib j)
    rw [heq]
    exact (hvag₀_b ib j).comp hu_mono.tendsto_atTop
  have htend_comp_atTop : ∀ i : I,
      VagueMeasureTendsto (fun k ↦ (S' k).partVarifold (compSet i k)) atTop (sheetVarifold i) := by
    intro i f hfc hfk
    refine (tendsto_add_atTop_iff_nat (f := fun k ↦
      ∫ x, f x ∂(S' k).partVarifold (compSet i k)) (tailIdx i)).mp ?_
    simpa only [Nat.add_comm _ (tailIdx i)] using htend_comp i f hfc hfk
  -- Re-wrap `Bdata` and `patch` on `S' = S ∘ diag`!
  let Bdata (ib : IB) : SmoothComponentBall M E S' W ν θ :=
    let u (k : ℕ) : ℕ := σ (tail_b ib + k) - tail_b ib
    have hu_mono : StrictMono u := fun k₁ k₂ hlt ↦
      Nat.sub_lt_sub_right ((Nat.le_add_right _ _).trans (hσ_mono.id_le _))
        (hσ_mono (Nat.add_lt_add_left hlt (tail_b ib)))
    have hadd (k : ℕ) : tail_b ib + u k = σ (tail_b ib + k) :=
      Nat.add_sub_cancel' ((Nat.le_add_right _ _).trans (hσ_mono.id_le _))
    { center := (seedData ib).center
      aScale := (seedData ib).aScale
      radius := s_b ib
      radius_pos := lt_of_lt_of_le (seedData ib).aScale_pos (hs_b ib).1
      mult := (seedData ib).mult
      mult_pos := (seedData ib).mult_pos
      density_center := (seedData ib).density_center
      comp := V_b ib
      seq := ⟨hreg_b ib, fun k ↦ tail_b ib + k, t₀_b ib ∘ u, A₀_b ib ∘ u,
        fun _ _ hlt ↦ Nat.add_lt_add_left hlt (tail_b ib),
        (ht₀_b ib).comp hu_mono.tendsto_atTop,
        fun k ↦ by simpa only [Function.comp_apply, S', diag, hadd k] using hlab₀_b ib (u k),
        fun k j ↦ by simpa only [Function.comp_apply, S', diag, hadd k] using hemb₀_b ib (u k) j,
        fun j ↦ by
          have hv := (hvag₀_b ib j).comp hu_mono.tendsto_atTop
          refine fun f hfc hfk ↦ (hv f hfc hfk).congr fun k ↦ ?_
          simp only [Function.comp_apply, S', diag, hadd k]⟩
      local_unit := hloc_b ib
      support_eq := hsup_b ib
      density_eq := hcnt_b ib
      area_upper := fun j ↦ (hV_b ib j).1
      smooth_at := fun j ↦ (hV_b ib j).2 }
  -- Transport `SmoothChartPatch` from `Bdata₀ ib` to `Bdata ib` (same center, radius, mult, comp).
  have hcomp_cast : ∀ (ib : IB) {b : SmoothComponentBall M E (S ∘ diag₀) W ν θ}
      (h : b = Bdata₀ ib) (k : Fin b.mult),
      V_b ib (cast (by rw [h]) k) = b.comp k := by
    rintro ib _ rfl k; rfl
  let patch : I → SmoothChartPatch M E S' W ν θ := fun ⟨ib, j, a⟩ ↦
    let P0 := Pdata₀ ib j a
    have hbeq : P0.ball = Bdata₀ ib := (hPdata₀_eq ib j a).1
    { ball := Bdata ib
      sheetIdx := cast (by rw [hbeq]) P0.sheetIdx
      U := P0.U
      proj := P0.proj
      V := P0.V
      G := P0.G
      chart := by
        have hcast : (Bdata ib).comp (cast (by rw [hbeq]) P0.sheetIdx) = P0.ball.comp P0.sheetIdx :=
          hcomp_cast ib hbeq P0.sheetIdx
        rw [hcast]; exact P0.chart
      U_subset_ball := by
        have := P0.U_subset_ball; rw [hbeq] at this; exact this
      smooth := P0.smooth
      shrinker := P0.shrinker
      coreCenter := P0.coreCenter
      coreRadius := P0.coreRadius
      coreRadius_pos := P0.coreRadius_pos
      closedCore_subset_U := P0.closedCore_subset_U }
  have hD_eq : ∀ i : I, (patch i).sheetSupport = (surfaceVarifoldMass (sheetVarifold i)).support := by
    rintro ⟨ib, j, a⟩
    have hbeq : (Pdata₀ ib j a).ball = Bdata₀ ib := (hPdata₀_eq ib j a).1
    have hseq : (Pdata₀ ib j a).sheetSupport = (surfaceVarifoldMass (V_b ib j)).support :=
      (hPdata₀_eq ib j a).2
    change (surfaceVarifoldMass ((Bdata ib).comp (cast (by rw [hbeq]) (Pdata₀ ib j a).sheetIdx))).support =
      (surfaceVarifoldMass (V_b ib j)).support
    dsimp only [Bdata]; rw [hcomp_cast ib hbeq (Pdata₀ ib j a).sheetIdx]; exact hseq
  have hmem_diff : ∀ i : I, (patch i).sheetSupport ∩ (patch i).coreBall ⊆ (ν (-1)).support \ Q := by
    rintro ⟨ib, j, a⟩ z ⟨hzS, hzC⟩
    have hz_in_b : z ∈ Metric.ball (Bdata ib).center (Bdata ib).radius :=
      (patch ⟨ib, j, a⟩).U_subset_ball
        ((patch ⟨ib, j, a⟩).closedCore_subset_U (Metric.ball_subset_closedBall hzC))
    have hz_N : z ∈ (ν (-1)).support := by
      have hmem : z ∈ ⋃ j', (surfaceVarifoldMass ((Bdata ib).comp j')).support ∩
          Metric.ball (Bdata ib).center (Bdata ib).radius :=
        mem_iUnion.mpr ⟨j, by rwa [← hD_eq ⟨ib, j, a⟩], hz_in_b⟩
      exact ((Bdata ib).support_eq.symm ▸ hmem).1
    have hz_Q : z ∈ Qᶜ := (seedData ib).closedBall_subset_compl
      (Metric.closedBall_subset_closedBall (hs_b ib).2 (Metric.ball_subset_closedBall hz_in_b))
    exact ⟨hz_N, hz_Q⟩
  -- Basis-dichotomy: for any `i, j : I` and any basis ball `B ∈ basis`, local coincidence on `B`
  -- is either eventually true or eventually false!
  have hbasis_dich : ∀ (i j : I) (B : ↥basis),
      (∀ᶠ k in atTop, compSet i k ∩ (S' k).position ⁻¹' B.val =
        compSet j k ∩ (S' k).position ⁻¹' B.val) ∨
      (∀ᶠ k in atTop, compSet i k ∩ (S' k).position ⁻¹' B.val ≠
        compSet j k ∩ (S' k).position ⁻¹' B.val) := by
    intro i j B
    obtain ⟨c, hc⟩ := hσ_const ⟨i, j, B⟩
    cases c
    · right
      filter_upwards [hc] with k hk
      exact decide_eq_false_iff_not.mp hk
    · left
      filter_upwards [hc] with k hk
      exact decide_eq_true_eq.mp hk
  -- Density & area helpers.
  have hdensity_one : ∀ (i : I) {z : E},
      z ∈ (patch i).sheetSupport ∩ (patch i).coreBall →
      Tendsto (fun r ↦ (surfaceVarifoldMass (sheetVarifold i)).real (Metric.ball z r) /
        (Real.pi * r ^ 2)) (𝓝[>] 0) (𝓝 1) := by
    rintro ⟨ib, j, a⟩ z ⟨hzS, hzC⟩
    have hz_b : z ∈ Metric.ball (Bdata ib).center (Bdata ib).radius :=
      (patch ⟨ib, j, a⟩).U_subset_ball
        ((patch ⟨ib, j, a⟩).closedCore_subset_U (Metric.ball_subset_closedBall hzC))
    exact ((Bdata ib).local_unit.2.2.1 j).2.2 z hz_b (by rwa [← hD_eq ⟨ib, j, a⟩])
  have harea_upper : ∀ (i : I) {z : E},
      z ∈ (patch i).sheetSupport ∩ (patch i).coreBall →
      ∀ r ∈ Ioc (0 : ℝ) (Bdata i.1).radius,
        (surfaceVarifoldMass (sheetVarifold i)).real (Metric.ball z r) ≤
          Real.pi * (1 + 1 / 8) * r ^ 2 := by
    rintro ⟨ib, j, a⟩ z ⟨_, hzC⟩ r hr
    have hz_b : z ∈ Metric.ball (Bdata ib).center (Bdata ib).radius :=
      (patch ⟨ib, j, a⟩).U_subset_ball
        ((patch ⟨ib, j, a⟩).closedCore_subset_U (Metric.ball_subset_closedBall hzC))
    exact (Bdata ib).area_upper j z hz_b r hr
  have hevent_area_lower : ∀ (i : I) {z : E},
      z ∈ (patch i).sheetSupport ∩ (patch i).coreBall →
      ∀ δ > 0, ∃ r ∈ Ioo (0 : ℝ) δ,
        ∀ᶠ k in atTop, ENNReal.ofReal ((3 / 4 : ℝ) * Real.pi * r ^ 2) ≤
          (S' k).area (compSet i k ∩ (S' k).position ⁻¹' Metric.ball z r) := by
    intro i z hz δ hδ
    have hd := hdensity_one i hz
    have hgt := hd.eventually (Ioi_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1))
    obtain ⟨r, hr_gt, hr_pos, hr_lt⟩ := (hgt.and (Ioo_mem_nhdsGT hδ)).exists
    have hpi : 0 < Real.pi * r ^ 2 := by positivity
    have hreal_gt : (3 / 4 : ℝ) * Real.pi * r ^ 2 <
        (surfaceVarifoldMass (sheetVarifold i)).real (Metric.ball z r) := by
      rw [lt_div_iff₀ hpi] at hr_gt; linarith
    have : (sheetVarifold i).Regular := hreg_b i.1 i.2.1
    have : IsFiniteMeasureOnCompacts (surfaceVarifoldMass (sheetVarifold i)) :=
      isFiniteMeasureOnCompacts_surfaceVarifoldMass _
    have hfin_V : (surfaceVarifoldMass (sheetVarifold i)) (Metric.ball z r) ≠ ⊤ :=
      ne_top_of_le_ne_top (isCompact_closedBall z r).measure_lt_top.ne
        (measure_mono Metric.ball_subset_closedBall)
    have henn_gt : ENNReal.ofReal ((3 / 4 : ℝ) * Real.pi * r ^ 2) <
        (surfaceVarifoldMass (sheetVarifold i)) (Metric.ball z r) :=
      (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hfin_V).mpr hreal_gt
    refine ⟨r, ⟨hr_pos, hr_lt⟩, ?_⟩
    filter_upwards [eventually_measure_open_gt_of_vague_tendsto
      (htend_comp_atTop i).surfaceVarifoldMass Metric.isOpen_ball henn_gt] with k hk
    rw [mass_part _ _ Metric.isOpen_ball.measurableSet] at hk
    exact hk.le
  have hevent_nonempty : ∀ (i : I) {z : E} {U : Set E},
      z ∈ (patch i).sheetSupport → IsOpen U → z ∈ U →
      ∀ᶠ k in atTop, (compSet i k ∩ (S' k).position ⁻¹' U).Nonempty := by
    intro i z U hzS hU hzU
    have : (sheetVarifold i).Regular := hreg_b i.1 i.2.1
    have : IsFiniteMeasureOnCompacts (surfaceVarifoldMass (sheetVarifold i)) :=
      isFiniteMeasureOnCompacts_surfaceVarifoldMass _
    have hpos : 0 < (surfaceVarifoldMass (sheetVarifold i)) U :=
      ((Measure.mem_support_iff_forall z).mp (by rwa [← hD_eq i]) U (hU.mem_nhds hzU)).bot_lt
    filter_upwards [eventually_measure_open_gt_of_vague_tendsto
      (htend_comp_atTop i).surfaceVarifoldMass hU hpos] with k hk
    rw [mass_part _ _ hU.measurableSet] at hk
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.mp hempty, measure_empty] at hk
    exact not_lt_zero hk
  -- **Local-cut dichotomy** along `S'`.
  have hlocal_cut : ∀ (z : E), z ∈ (ν (-1)).support \ Q → ∀ (U₀ : Set E), IsOpen U₀ → z ∈ U₀ →
      ∃ (m_z : ℕ) (a_z : ℝ) (r_z : ℕ → ℝ) (L_z : ℕ → Fin m_z → Set M),
        0 < m_z ∧ θ z = (m_z : ℝ) ∧ 0 < a_z ∧
        Metric.closedBall z (a_z * 2) ⊆ U₀ ∧
        (∀ᶠ k in atTop, (S' k).IsComponentLabeling z a_z (r_z k) m_z (L_z k)) ∧
        (∀ ρ > 0, ∀ᶠ k in atTop, ∀ l : Fin m_z,
          (L_z k l ∩ (S' k).position ⁻¹' Metric.ball z ρ).Nonempty) ∧
        (∀ (i : I), z ∈ (patch i).sheetSupport ∩ (patch i).coreBall →
          Metric.closedBall z (a_z * 2) ⊆ (patch i).coreBall →
          ∀ᶠ k in atTop, ∃! l : Fin m_z,
            L_z k l ⊆ compSet i k ∧
            (∀ l', l' ≠ l → Disjoint (L_z k l') (compSet i k)) ∧
            compSet i k ∩ (S' k).position ⁻¹' Metric.ball z a_z =
              L_z k l ∩ (S' k).position ⁻¹' Metric.ball z a_z) := by
    intro z hz U₀ hU₀ hzU₀
    obtain ⟨m_z, hm_z, hθz, hn_z⟩ := hcut_all z hz
    obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.isOpen_iff.mp hU₀ z hzU₀
    let d_z : ℝ := min (1 / 8) (1 / ((m_z : ℝ) + 1))
    have hd_z : 0 < d_z := by unfold d_z; positivity
    have hd_z' : (m_z : ℝ) * d_z < 1 := by
      refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg m_z)).trans_lt ?_
      rw [← mul_div_assoc, mul_one, div_lt_one (by positivity)]
      exact lt_add_one _
    have hz_W : z ∈ (surfaceVarifoldMass W).support := hW.symm ▸ hz.1
    obtain ⟨_, ht_z, _⟩ := hθ z hz_W
    rw [hθz] at ht_z
    have hb_z : Real.pi < Real.pi * (1 + d_z) := by linarith only [mul_pos Real.pi_pos hd_z]
    have hsmall_U : ∀ᶠ a : ℝ in 𝓝[>] 0, a * 2 < δ₀ := by
      filter_upwards [(eventually_lt_nhds (half_pos hδ₀_pos)).filter_mono
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))] with a ha
      linarith
    have ha_z_ev : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
    have hev_z := ha_z_ev.and <|
      hsmall_U.and <|
      (hn_z.component_mass hv ht_z he).and (hn_z.embedded_components hv ht_z he hb_z)
    obtain ⟨a_z, ha_z, haU, hcm_z, hgood_z⟩ := hev_z.exists
    have hcb_U : Metric.closedBall z (a_z * 2) ⊆ U₀ :=
      (Metric.closedBall_subset_ball haU).trans hδ₀_sub
    have hgood_z' := hdiag_mono.tendsto_atTop.eventually hgood_z
    have hlow_z := hcm_z.2 (Real.pi / 2) (half_lt_self Real.pi_pos) (Real.pi + 1) (lt_add_one _)
    let r_z (k : ℕ) : ℝ :=
      if h : ∃ r, (S' k).IsCoveringMaterialCut z a_z r m_z then Classical.choose h else a_z
    let L_z (k : ℕ) : Fin m_z → Set M :=
      if h : (S' k).IsCoveringMaterialCut z a_z (r_z k) m_z then Classical.choose (label_cut h)
      else fun _ ↦ ∅
    have hev_lab : ∀ᶠ k in atTop, (S' k).IsComponentLabeling z a_z (r_z k) m_z (L_z k) := by
      filter_upwards [hgood_z'] with k hk
      have hcut : (S' k).IsCoveringMaterialCut z a_z (r_z k) m_z := by
        have hk1 : ∃ r, (S' k).IsCoveringMaterialCut z a_z r m_z := hk.1
        dsimp only [r_z]
        rw [dite_eq_left hk1]
        exact Classical.choose_spec hk1
      simp only [L_z, hcut, dite_true]
      exact Classical.choose_spec (label_cut hcut)
    have hev_Lne : ∀ ρ > 0, ∀ᶠ k in atTop, ∀ l : Fin m_z,
        (L_z k l ∩ (S' k).position ⁻¹' Metric.ball z ρ).Nonempty := by
      intro ρ hρ
      by_contra hnot
      have hfreq : ∃ᶠ k in atTop, ∃ l : Fin m_z,
          L_z k l ∩ (S' k).position ⁻¹' Metric.ball z ρ = ∅ := by
        have h' : ∃ᶠ k in atTop, ∃ l : Fin m_z,
            ¬ (L_z k l ∩ (S' k).position ⁻¹' Metric.ball z ρ).Nonempty := by
          simpa only [not_eventually, not_forall] using hnot
        exact h'.mono fun k ⟨l, hl⟩ ↦ ⟨l, Set.not_nonempty_iff_eq_empty.mp hl⟩
      have hex_l : ∃ l₀ : Fin m_z, ∃ᶠ k in atTop,
          L_z k l₀ ∩ (S' k).position ⁻¹' Metric.ball z ρ = ∅ := by
        by_contra hno
        push Not at hno
        have hfin : ∀ᶠ k in atTop, ∀ l : Fin m_z,
            L_z k l ∩ (S' k).position ⁻¹' Metric.ball z ρ ≠ ∅ := by
          have hall := (Filter.eventually_all_finset Finset.univ).mpr fun l _ ↦ hno l
          filter_upwards [hall] with k hk l
          exact Set.nonempty_iff_ne_empty.mp (hk l (Finset.mem_univ l))
        obtain ⟨k, ⟨l, hl⟩, hk⟩ := (hfreq.and_eventually hfin).exists
        exact hk l hl
      obtain ⟨l₀, hfreq0⟩ := hex_l
      have hfreq_all : ∃ᶠ k in atTop,
          (S' k).IsComponentLabeling z a_z (r_z k) m_z (L_z k) ∧
          (∀ c : ConnectedComponents ↥((S' k).position ⁻¹' Metric.closedBall z (r_z k)),
            IsClosedEmbedding ((materialComponent c).domRestrict (S' k).position) ∧
            ∀ w ∈ Metric.closedBall z (r_z k), ∀ r ∈ Ioc (0 : ℝ) (r_z k),
              (S' k).area.real (materialComponent c ∩ (S' k).position ⁻¹' Metric.ball w r) <
                Real.pi * (1 + d_z) * r ^ 2) ∧
          L_z k l₀ ∩ (S' k).position ⁻¹' Metric.ball z ρ = ∅ :=
        (hfreq0.and_eventually (hev_lab.and hgood_z')).mono fun k ⟨h0, hl, hg⟩ ↦
          ⟨hl, hg.2 (r_z k) hl.1, h0⟩
      obtain ⟨φ₁, hφ₁, hφ₁_prop⟩ := exists_strictMono_of_frequently hfreq_all
      obtain ⟨s_z, hs_z, φ₂, hφ₂, hφ₂_s⟩ := (isCompact_Icc (a := a_z) (b := a_z * 2)).tendsto_subseq
        (x := r_z ∘ φ₁) (fun k ↦ Ioo_subset_Icc_self (hφ₁_prop k).1.1.1)
      obtain ⟨φ₃, W_z, R_z, hφ₃, hW_z_reg, hR_z_reg, hW_z_conv, hW_z_sum, hR_z_zero⟩ :=
        IsComponentLabeling.exists_joint_limit (X := S' ∘ (φ₁ ∘ φ₂))
          (t := r_z ∘ (φ₁ ∘ φ₂)) (A := L_z ∘ (φ₁ ∘ φ₂))
          (fun k ↦ (hφ₁_prop (φ₂ k)).1) hφ₂_s
          (hv.comp (hdiag_mono.comp (hφ₁.comp hφ₂)).tendsto_atTop)
      let ψ := φ₁ ∘ (φ₂ ∘ φ₃)
      have hψ : StrictMono ψ := hφ₁.comp (hφ₂.comp hφ₃)
      have hts_z : Tendsto (r_z ∘ ψ) atTop (𝓝 s_z) := hφ₂_s.comp hφ₃.tendsto_atTop
      have hU_z (k) (l : Fin m_z) :
          IsClosedEmbedding ((L_z (ψ k) l).domRestrict (S' (ψ k)).position) ∧
          ∀ w ∈ Metric.closedBall z (r_z (ψ k)), ∀ r ∈ Ioc (0 : ℝ) (r_z (ψ k)),
            (S' (ψ k)).area.real (L_z (ψ k) l ∩ (S' (ψ k)).position ⁻¹' Metric.ball w r) <
              Real.pi * (1 + d_z) * r ^ 2 := by
        obtain ⟨_, eL, heL⟩ := (hφ₁_prop (φ₂ (φ₃ k))).1
        have hEq : L_z (ψ k) l = materialComponent (eL l) := heL l
        rw [hEq]; exact (hφ₁_prop (φ₂ (φ₃ k))).2.1 (eL l)
      have hloc_z : HasLocalUnitComponents W θ z s_z W_z := by
        refine unit_components_of_counts (X := S' ∘ ψ) (A := L_z ∘ ψ) (t := r_z ∘ ψ)
          (fun k ↦ (hφ₁_prop (φ₂ (φ₃ k))).1) hts_z
          (hv.comp (hdiag_mono.comp hψ).tendsto_atTop)
          (fun R hR ↦ (he R hR).comp (hdiag_mono.comp hψ).tendsto_atTop)
          hW_z_conv ⟨hW_z_reg, R_z, hR_z_reg, hW_z_sum, hR_z_zero⟩ hθ hd_z hd_z'
          (fun k l ↦ (hU_z k l).2) (lt_of_lt_of_le ha_z hs_z.1) ?_
        intro l
        filter_upwards [hlow_z] with r hr'
        filter_upwards [(hdiag_mono.comp hψ).tendsto_atTop.eventually hr'] with k hk
        obtain ⟨hr'', eL, heL⟩ := (hφ₁_prop (φ₂ (φ₃ k))).1
        dsimp only [ψ, Function.comp_apply]
        rw [heL l]
        exact (hk _ hr'' (eL l)).1.le
      have : (W_z l₀).Regular := hW_z_reg l₀
      have : IsFiniteMeasureOnCompacts (surfaceVarifoldMass (W_z l₀)) :=
        isFiniteMeasureOnCompacts_surfaceVarifoldMass _
      have hzero : (surfaceVarifoldMass (W_z l₀)) (Metric.ball z ρ) ≤ 0 := by
        refine measure_open_le_of_vague_tendsto (hW_z_conv l₀).surfaceVarifoldMass
          Metric.isOpen_ball (Eventually.of_forall fun k ↦ ?_)
        rw [mass_part _ _ Metric.isOpen_ball.measurableSet]
        dsimp only [ψ, Function.comp_apply]
        rw [(hφ₁_prop (φ₂ (φ₃ k))).2.2, measure_empty]
      have hpos : 0 < (surfaceVarifoldMass (W_z l₀)) (Metric.ball z ρ) :=
        ((Measure.mem_support_iff_forall z).mp (hloc_z.2.2.1 l₀).1 (Metric.ball z ρ)
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ))).bot_lt
      exact hpos.not_ge hzero
    refine ⟨m_z, a_z, r_z, L_z, hm_z, hθz, ha_z, hcb_U, hev_lab, hev_Lne, fun i hz_i hcb_i ↦ ?_⟩
    have hcb_in_b : Metric.closedBall z (a_z * 2) ⊆
        Metric.ball (seedData i.1).center (s_b i.1) := fun w hw ↦
      (patch i).U_subset_ball ((patch i).closedCore_subset_U
        (Metric.ball_subset_closedBall (hcb_i hw)))
    obtain ⟨u, hu_lt, hcb_u⟩ := closedBall_subset_ball_lt hcb_in_b
    have hsub_ev : ∀ᶠ k in atTop, tailIdx i ≤ k ∧ u < t₀_b i.1 (σ k - tailIdx i) := by
      have h1 : ∀ᶠ k in atTop, tailIdx i ≤ k := eventually_ge_atTop (tailIdx i)
      have h2 : ∀ᶠ k in atTop, u < t₀_b i.1 (σ k - tailIdx i) := by
        have ht_ev : ∀ᶠ m in atTop, u < t₀_b i.1 m := (ht₀_b i.1).eventually (Ioi_mem_nhds hu_lt)
        have hsub_tend : Tendsto (fun k ↦ σ k - tailIdx i) atTop atTop :=
          (tendsto_sub_atTop_nat (tailIdx i)).comp hσ_mono.tendsto_atTop
        exact hsub_tend.eventually ht_ev
      exact h1.and h2
    have hdich : ∀ᶠ k in atTop, ∀ l : Fin m_z,
        L_z k l ⊆ compSet i k ∨ Disjoint (L_z k l) (compSet i k) := by
      filter_upwards [hev_lab, hsub_ev] with k hlk ⟨hk_ge, hk_u⟩
      intro l
      obtain ⟨cB, hcB⟩ := hcomp_is_cc i k hk_ge
      obtain ⟨hcut_k, eL, heL⟩ := hlk
      have hpre_sub : (S' k).position ⁻¹' Metric.closedBall z (r_z k) ⊆
          (S' k).position ⁻¹' Metric.closedBall (seedData i.1).center (t₀_b i.1 (σ k - tailIdx i)) :=
        preimage_mono fun w hw ↦
          Metric.ball_subset_closedBall
            (Metric.ball_subset_ball hk_u.le (hcb_u
              (Metric.closedBall_subset_closedBall hcut_k.1.2.le hw)))
      rw [heL l, hcB]
      exact materialComponent_subset_or_disjoint hpre_sub (eL l) cB
    have hexist : ∀ᶠ k in atTop, ∃ l : Fin m_z, L_z k l ⊆ compSet i k := by
      by_contra hnot
      have hfreq : ∃ᶠ k in atTop, ∀ l : Fin m_z, ¬ (L_z k l ⊆ compSet i k) := by
        simpa only [not_eventually, not_exists] using hnot
      have : (atTop ⊓ 𝓟 {k | ∀ l : Fin m_z, ¬ (L_z k l ⊆ compSet i k)}).NeBot :=
        Filter.frequently_iff_neBot.mp hfreq
      have hzero : (surfaceVarifoldMass (sheetVarifold i)) (Metric.ball z a_z) ≤ 0 := by
        have : (sheetVarifold i).Regular := hreg_b i.1 i.2.1
        have : IsFiniteMeasureOnCompacts (surfaceVarifoldMass (sheetVarifold i)) :=
          isFiniteMeasureOnCompacts_surfaceVarifoldMass _
        apply measure_open_le_of_vague_tendsto
          (l := atTop ⊓ 𝓟 {k | ∀ l : Fin m_z, ¬ (L_z k l ⊆ compSet i k)})
          (fun f hfc hfk ↦ ((htend_comp_atTop i).surfaceVarifoldMass f hfc hfk).mono_left inf_le_left)
          Metric.isOpen_ball
        have h1 : ∀ᶠ k in atTop ⊓ 𝓟 {k | ∀ l : Fin m_z, ¬ (L_z k l ⊆ compSet i k)},
            ∀ l : Fin m_z, Disjoint (L_z k l) (compSet i k) := by
          filter_upwards [hdich.filter_mono inf_le_left,
            eventually_inf_principal.mpr (Eventually.of_forall fun _ hk ↦ hk)] with k hd hk
          exact fun l ↦ (hd l).resolve_left (hk l)
        filter_upwards [hev_lab.filter_mono inf_le_left, h1] with k hlk hdisj
        rw [mass_part _ _ Metric.isOpen_ball.measurableSet]
        have hempty : compSet i k ∩ (S' k).position ⁻¹' Metric.ball z a_z = ∅ := by
          ext x
          simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
          intro hxc hxb
          have hxr : x ∈ (S' k).position ⁻¹' Metric.closedBall z (r_z k) :=
            Metric.ball_subset_closedBall (Metric.ball_subset_ball hlk.1.1.1.le hxb)
          obtain ⟨_, eL, heL⟩ := hlk
          have hcov : (⋃ l : Fin m_z, L_z k l) =
              (S' k).position ⁻¹' Metric.closedBall z (r_z k) := by
            simp only [heL, eL.surjective.iUnion_comp materialComponent, component_cover]
          obtain ⟨l, hxl⟩ := mem_iUnion.mp (hcov ▸ hxr)
          exact Set.disjoint_left.mp (hdisj l) hxl hxc
        rw [hempty, measure_empty]
      have hpos : 0 < (surfaceVarifoldMass (sheetVarifold i)) (Metric.ball z a_z) :=
        ((Measure.mem_support_iff_forall z).mp (hD_eq i ▸ hz_i.1) (Metric.ball z a_z)
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self ha_z))).bot_lt
      exact hpos.not_ge hzero
    have huniq : ∀ᶠ k in atTop, ∀ l₁ l₂ : Fin m_z,
        L_z k l₁ ⊆ compSet i k → L_z k l₂ ⊆ compSet i k → l₁ = l₂ := by
      by_contra hnot
      have hfreq : ∃ᶠ k in atTop, ∃ p : Fin m_z × Fin m_z,
          p.1 ≠ p.2 ∧ L_z k p.1 ⊆ compSet i k ∧ L_z k p.2 ⊆ compSet i k := by
        have : ∃ᶠ k in atTop, ∃ l₁ l₂ : Fin m_z,
            L_z k l₁ ⊆ compSet i k ∧ L_z k l₂ ⊆ compSet i k ∧ l₁ ≠ l₂ := by
          have h' : ∃ᶠ k in atTop, ∃ l₁ l₂ : Fin m_z,
              ∃ (_ : L_z k l₁ ⊆ compSet i k) (_ : L_z k l₂ ⊆ compSet i k), l₁ ≠ l₂ := by
            simpa only [not_eventually, not_forall] using hnot
          exact h'.mono fun k ⟨l₁, l₂, h1, h2, hne⟩ ↦ ⟨l₁, l₂, h1, h2, hne⟩
        exact this.mono fun k ⟨l₁, l₂, h1, h2, hne⟩ ↦ ⟨(l₁, l₂), hne, h1, h2⟩
      have hex_pair : ∃ l₁ l₂ : Fin m_z, l₁ ≠ l₂ ∧
          ∃ᶠ k in atTop, L_z k l₁ ⊆ compSet i k ∧ L_z k l₂ ⊆ compSet i k := by
        by_contra hno
        push Not at hno
        have hfin : ∀ p : Fin m_z × Fin m_z,
            ∀ᶠ k in atTop, ¬ (p.1 ≠ p.2 ∧ L_z k p.1 ⊆ compSet i k ∧ L_z k p.2 ⊆ compSet i k) := by
          intro ⟨l₁, l₂⟩
          by_cases hne : l₁ = l₂
          · exact Eventually.of_forall fun _ ⟨hn, _⟩ ↦ hn hne
          · filter_upwards [hno l₁ l₂ hne] with k hk ⟨_, h1, h2⟩
            exact hk h1 h2
        exact hfreq (by simpa only [not_exists] using eventually_all.mpr hfin)
      obtain ⟨l₁, l₂, hne, hfreq12⟩ := hex_pair
      have hfreq_all : ∃ᶠ k in atTop,
          (S' k).IsComponentLabeling z a_z (r_z k) m_z (L_z k) ∧
          (∀ c : ConnectedComponents ↥((S' k).position ⁻¹' Metric.closedBall z (r_z k)),
            IsClosedEmbedding ((materialComponent c).domRestrict (S' k).position) ∧
            ∀ w ∈ Metric.closedBall z (r_z k), ∀ ρ ∈ Ioc (0 : ℝ) (r_z k),
              (S' k).area.real (materialComponent c ∩ (S' k).position ⁻¹' Metric.ball w ρ) <
                Real.pi * (1 + d_z) * ρ ^ 2) ∧
          L_z k l₁ ⊆ compSet i k ∧ L_z k l₂ ⊆ compSet i k :=
        (hfreq12.and_eventually (hev_lab.and hgood_z')).mono fun k ⟨⟨h1, h2⟩, hl, hg⟩ ↦
          ⟨hl, hg.2 (r_z k) hl.1, h1, h2⟩
      obtain ⟨φ₁, hφ₁, hφ₁_prop⟩ := exists_strictMono_of_frequently hfreq_all
      obtain ⟨s_z, hs_z, φ₂, hφ₂, hφ₂_s⟩ := (isCompact_Icc (a := a_z) (b := a_z * 2)).tendsto_subseq
        (x := r_z ∘ φ₁) (fun k ↦ Ioo_subset_Icc_self (hφ₁_prop k).1.1.1)
      obtain ⟨φ₃, W_z, R_z, hφ₃, hW_z_reg, hR_z_reg, hW_z_conv, hW_z_sum, hR_z_zero⟩ :=
        IsComponentLabeling.exists_joint_limit (X := S' ∘ (φ₁ ∘ φ₂))
          (t := r_z ∘ (φ₁ ∘ φ₂)) (A := L_z ∘ (φ₁ ∘ φ₂))
          (fun k ↦ (hφ₁_prop (φ₂ k)).1) hφ₂_s
          (hv.comp (hdiag_mono.comp (hφ₁.comp hφ₂)).tendsto_atTop)
      let ψ := φ₁ ∘ (φ₂ ∘ φ₃)
      have hψ : StrictMono ψ := hφ₁.comp (hφ₂.comp hφ₃)
      have hts_z : Tendsto (r_z ∘ ψ) atTop (𝓝 s_z) := hφ₂_s.comp hφ₃.tendsto_atTop
      have hU_z (k) (l : Fin m_z) :
          IsClosedEmbedding ((L_z (ψ k) l).domRestrict (S' (ψ k)).position) ∧
          ∀ w ∈ Metric.closedBall z (r_z (ψ k)), ∀ ρ ∈ Ioc (0 : ℝ) (r_z (ψ k)),
            (S' (ψ k)).area.real
              (L_z (ψ k) l ∩ (S' (ψ k)).position ⁻¹' Metric.ball w ρ) <
              Real.pi * (1 + d_z) * ρ ^ 2 := by
        obtain ⟨_, eL, heL⟩ := (hφ₁_prop (φ₂ (φ₃ k))).1
        have hEq : L_z (ψ k) l = materialComponent (eL l) := heL l
        rw [hEq]; exact (hφ₁_prop (φ₂ (φ₃ k))).2.1 (eL l)
      have hloc_z : HasLocalUnitComponents W θ z s_z W_z := by
        refine unit_components_of_counts (X := S' ∘ ψ) (A := L_z ∘ ψ) (t := r_z ∘ ψ)
          (fun k ↦ (hφ₁_prop (φ₂ (φ₃ k))).1) hts_z
          (hv.comp (hdiag_mono.comp hψ).tendsto_atTop)
          (fun R hR ↦ (he R hR).comp (hdiag_mono.comp hψ).tendsto_atTop)
          hW_z_conv ⟨hW_z_reg, R_z, hR_z_reg, hW_z_sum, hR_z_zero⟩ hθ hd_z hd_z'
          (fun k l ↦ (hU_z k l).2) (lt_of_lt_of_le ha_z hs_z.1) ?_
        intro l
        filter_upwards [hlow_z] with r hr'
        filter_upwards [(hdiag_mono.comp hψ).tendsto_atTop.eventually hr'] with k hk
        obtain ⟨hr'', eL, heL⟩ := (hφ₁_prop (φ₂ (φ₃ k))).1
        dsimp only [ψ, Function.comp_apply]
        rw [heL l]
        exact (hk _ hr'' (eL l)).1.le
      have hd1 := (hloc_z.2.2.1 l₁).2.2 z (Metric.mem_ball_self hloc_z.1) (hloc_z.2.2.1 l₁).1
      have hd2 := (hloc_z.2.2.1 l₂).2.2 z (Metric.mem_ball_self hloc_z.1) (hloc_z.2.2.1 l₂).1
      have hmin_pos : 0 < min a_z (Bdata i.1).radius :=
        lt_min ha_z (Bdata i.1).radius_pos
      have hgt1 := hd1.eventually (Ioi_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1))
      have hgt2 := hd2.eventually (Ioi_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1))
      obtain ⟨ρ, hρ1, hρ2, hρ_pos, hρ_lt⟩ :=
        (hgt1.and (hgt2.and (Ioo_mem_nhdsGT hmin_pos))).exists
      have hρ_le_b : ρ ∈ Ioc (0 : ℝ) (Bdata i.1).radius :=
        ⟨hρ_pos, (hρ_lt.trans_le (min_le_right _ _)).le⟩
      have hpiρ : 0 < Real.pi * ρ ^ 2 := by positivity
      have hlow1 : (3 / 4 : ℝ) * Real.pi * ρ ^ 2 <
          (surfaceVarifoldMass (W_z l₁)).real (Metric.ball z ρ) := by
        rw [lt_div_iff₀ hpiρ] at hρ1; linarith
      have hlow2 : (3 / 4 : ℝ) * Real.pi * ρ ^ 2 <
          (surfaceVarifoldMass (W_z l₂)).real (Metric.ball z ρ) := by
        rw [lt_div_iff₀ hpiρ] at hρ2; linarith
      have hupV : (surfaceVarifoldMass (sheetVarifold i)).real (Metric.ball z ρ) ≤
          Real.pi * (1 + 1 / 8) * ρ ^ 2 := harea_upper i hz_i ρ hρ_le_b
      have : (W_z l₁).Regular := hW_z_reg l₁
      have : (W_z l₂).Regular := hW_z_reg l₂
      have : (sheetVarifold i).Regular := hreg_b i.1 i.2.1
      have : IsFiniteMeasureOnCompacts (surfaceVarifoldMass (W_z l₁)) :=
        isFiniteMeasureOnCompacts_surfaceVarifoldMass _
      have : IsFiniteMeasureOnCompacts (surfaceVarifoldMass (W_z l₂)) :=
        isFiniteMeasureOnCompacts_surfaceVarifoldMass _
      have : IsFiniteMeasureOnCompacts (surfaceVarifoldMass (sheetVarifold i)) :=
        isFiniteMeasureOnCompacts_surfaceVarifoldMass _
      have : ∀ k, IsFiniteMeasureOnCompacts
          (surfaceVarifoldMass ((S' (ψ k)).partVarifold (L_z (ψ k) l₁))) := fun k ↦ by
        let := (S' (ψ k)).part_finite (D := L_z (ψ k) l₁)
        exact isFiniteMeasureOnCompacts_surfaceVarifoldMass _
      have : ∀ k, IsFiniteMeasureOnCompacts
          (surfaceVarifoldMass ((S' (ψ k)).partVarifold (L_z (ψ k) l₂))) := fun k ↦ by
        let := (S' (ψ k)).part_finite (D := L_z (ψ k) l₂)
        exact isFiniteMeasureOnCompacts_surfaceVarifoldMass _
      have : ∀ k, IsFiniteMeasureOnCompacts
          (surfaceVarifoldMass ((S' (ψ k)).partVarifold (compSet i (ψ k)))) := fun k ↦ by
        let := (S' (ψ k)).part_finite (D := compSet i (ψ k))
        exact isFiniteMeasureOnCompacts_surfaceVarifoldMass _
      have hsum_le : (surfaceVarifoldMass (W_z l₁)) (Metric.ball z ρ) +
          (surfaceVarifoldMass (W_z l₂)) (Metric.ball z ρ) ≤
          (surfaceVarifoldMass (sheetVarifold i)) (Metric.ball z ρ) := by
        refine measure_add_open_le_of_vague_tendsto
          (μ₁ := fun k ↦ surfaceVarifoldMass ((S' (ψ k)).partVarifold (L_z (ψ k) l₁)))
          (μ₂ := fun k ↦ surfaceVarifoldMass ((S' (ψ k)).partVarifold (L_z (ψ k) l₂)))
          (ν := fun k ↦ surfaceVarifoldMass ((S' (ψ k)).partVarifold (compSet i (ψ k))))
          (hW_z_conv l₁).surfaceVarifoldMass
          (hW_z_conv l₂).surfaceVarifoldMass
          ((htend_comp_atTop i).comp hψ.tendsto_atTop).surfaceVarifoldMass
          (Eventually.of_forall fun k ↦ ?_) Metric.isOpen_ball
        have hlk := (hφ₁_prop (φ₂ (φ₃ k))).1
        have hsub1 := (hφ₁_prop (φ₂ (φ₃ k))).2.2.1
        have hsub2 := (hφ₁_prop (φ₂ (φ₃ k))).2.2.2
        obtain ⟨_, eL, heL⟩ := hlk
        have hdisj : Disjoint (L_z (ψ k) l₁) (L_z (ψ k) l₂) := by
          dsimp only [ψ, Function.comp_apply]
          rw [heL l₁, heL l₂]
          exact component_disjoint _ (eL.injective.ne hne)
        have hmeas2 : MeasurableSet (L_z (ψ k) l₂) := by
          dsimp only [ψ, Function.comp_apply]
          rw [heL l₂]
          obtain ⟨y₀, hy₀⟩ := ConnectedComponents.surjective_coe (eL l₂)
          have hclosed_pre : IsClosed ((S' (ψ k)).position ⁻¹' Metric.closedBall z (r_z (ψ k))) :=
            Metric.isClosed_closedBall.preimage (S' (ψ k)).proper.continuous
          have hclosed_sub : IsClosed (Subtype.val ⁻¹' materialComponent (eL l₂) :
              Set ↥((S' (ψ k)).position ⁻¹' Metric.closedBall z (r_z (ψ k)))) := by
            rw [show (Subtype.val ⁻¹' materialComponent (eL l₂) :
                Set ↥((S' (ψ k)).position ⁻¹' Metric.closedBall z (r_z (ψ k)))) =
                connectedComponent y₀ from by
              ext y
              rw [← hy₀]
              simp only [mem_preimage, materialComponent, mem_image, Subtype.coe_inj, exists_eq_right]
              exact ⟨fun h ↦ by
                have hc : ConnectedComponents.mk y = ConnectedComponents.mk y₀ := h
                exact (ConnectedComponents.coe_eq_coe.mp hc).symm ▸ mem_connectedComponent,
                fun h ↦ ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq h).symm⟩]
            exact isClosed_connectedComponent
          have := hclosed_pre.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp hclosed_sub
          have himg : Subtype.val '' (Subtype.val ⁻¹' materialComponent (eL l₂) :
              Set ↥((S' (ψ k)).position ⁻¹' Metric.closedBall z (r_z (ψ k)))) =
              materialComponent (eL l₂) := by
            ext x; constructor
            · rintro ⟨y, hy, rfl⟩; exact hy
            · rintro ⟨y, _, rfl⟩; exact ⟨y, ⟨y, by assumption, rfl⟩, rfl⟩
          rw [himg] at this
          exact this.measurableSet
        refine Measure.le_intro fun B hB _ ↦ ?_
        rw [add_apply, mass_part _ _ hB, mass_part _ _ hB, mass_part _ _ hB]
        rw [← measure_union (hdisj.mono inter_subset_left inter_subset_left)
          (hmeas2.inter ((S' (ψ k)).proper.continuous.measurable hB))]
        exact measure_mono (union_subset (inter_subset_inter_left _ hsub1)
          (inter_subset_inter_left _ hsub2))
      have hfin1 : (surfaceVarifoldMass (W_z l₁)) (Metric.ball z ρ) ≠ ⊤ :=
        ne_top_of_le_ne_top (isCompact_closedBall z ρ).measure_lt_top.ne
          (measure_mono Metric.ball_subset_closedBall)
      have hfin2 : (surfaceVarifoldMass (W_z l₂)) (Metric.ball z ρ) ≠ ⊤ :=
        ne_top_of_le_ne_top (isCompact_closedBall z ρ).measure_lt_top.ne
          (measure_mono Metric.ball_subset_closedBall)
      have hfinV : (surfaceVarifoldMass (sheetVarifold i)) (Metric.ball z ρ) ≠ ⊤ :=
        ne_top_of_le_ne_top (isCompact_closedBall z ρ).measure_lt_top.ne
          (measure_mono Metric.ball_subset_closedBall)
      have hreal_sum : (surfaceVarifoldMass (W_z l₁)).real (Metric.ball z ρ) +
          (surfaceVarifoldMass (W_z l₂)).real (Metric.ball z ρ) ≤
          (surfaceVarifoldMass (sheetVarifold i)).real (Metric.ball z ρ) := by
        rw [Measure.real, Measure.real, Measure.real, ← ENNReal.toReal_add hfin1 hfin2]
        exact ENNReal.toReal_mono hfinV hsum_le
      linarith
    filter_upwards [hev_lab, hdich, hexist, huniq] with k hlk hd ⟨l₀, hl₀⟩ hu
    refine ⟨l₀, ⟨hl₀, fun l' hl' ↦ (hd l').resolve_left (fun hsub ↦ hl' (hu l' l₀ hsub hl₀)), ?_⟩,
      fun l ⟨hl_sub, _, _⟩ ↦ hu l l₀ hl_sub hl₀⟩
    ext x
    simp only [mem_inter_iff]
    constructor
    · rintro ⟨hxc, hxb⟩
      have hxr : x ∈ (S' k).position ⁻¹' Metric.closedBall z (r_z k) :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball hlk.1.1.1.le hxb)
      obtain ⟨_, eL, heL⟩ := hlk
      have hcov : (⋃ l : Fin m_z, L_z k l) =
          (S' k).position ⁻¹' Metric.closedBall z (r_z k) := by
        simp only [heL, eL.surjective.iUnion_comp materialComponent, component_cover]
      obtain ⟨l', hxl'⟩ := mem_iUnion.mp (hcov ▸ hxr)
      have hl'_eq : l' = l₀ := by
        by_contra hne
        exact Set.disjoint_left.mp
          ((hd l').resolve_left fun hsub ↦ hne (hu l' l₀ hsub hl₀)) hxl' hxc
      exact ⟨hl'_eq ▸ hxl', hxb⟩
    · rintro ⟨hxl, hxb⟩
      exact ⟨hl₀ hxl, hxb⟩
  -- Step 4: Define the overlap relation `O : I → I → Set E` via eventual local component equality!
  let O (i j : I) : Set E :=
    {z | z ∈ ((patch i).sheetSupport ∩ (patch i).coreBall) ∩
      ((patch j).sheetSupport ∩ (patch j).coreBall) ∧
      ∃ r > 0, Metric.ball z r ⊆ (patch i).coreBall ∩ (patch j).coreBall ∧
        ∀ᶠ k in atTop,
          compSet i k ∩ (S' k).position ⁻¹' Metric.ball z r =
          compSet j k ∩ (S' k).position ⁻¹' Metric.ball z r}
  have hO_sub : ∀ i j, O i j ⊆ ((patch i).sheetSupport ∩ (patch i).coreBall) ∩
      ((patch j).sheetSupport ∩ (patch j).coreBall) := fun _ _ _ hz ↦ hz.1
  have hO_symm : ∀ i j, O i j = O j i := by
    intro i j; ext z
    simp only [O, mem_ofPred_eq, inter_comm ((patch i).sheetSupport ∩ (patch i).coreBall),
      inter_comm (patch i).coreBall]
    constructor
    · rintro ⟨hz, r, hr, hsub, hev⟩; exact ⟨hz, r, hr, hsub, hev.mono fun _ h ↦ h.symm⟩
    · rintro ⟨hz, r, hr, hsub, hev⟩; exact ⟨hz, r, hr, hsub, hev.mono fun _ h ↦ h.symm⟩
  have hO_refl : ∀ i, O i i = (patch i).sheetSupport ∩ (patch i).coreBall := by
    intro i; ext z
    constructor
    · exact fun hz ↦ hz.1.1
    · intro hz
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball z hz.2
      exact ⟨⟨hz, hz⟩, r, hr_pos, by rwa [inter_self], Eventually.of_forall fun _ ↦ rfl⟩
  have hO_trans : ∀ i j l, O i j ∩ O j l ⊆ O i l := by
    rintro i j l z ⟨⟨⟨hzi, _⟩, r₁, hr₁, hsub₁, hev₁⟩, ⟨⟨_, hzl⟩, r₂, hr₂, hsub₂, hev₂⟩⟩
    let r := min r₁ r₂
    have hr : 0 < r := lt_min hr₁ hr₂
    have hsub : Metric.ball z r ⊆ (patch i).coreBall ∩ (patch l).coreBall := fun w hw ↦
      ⟨(hsub₁ (Metric.ball_subset_ball (min_le_left _ _) hw)).1,
       (hsub₂ (Metric.ball_subset_ball (min_le_right _ _) hw)).2⟩
    refine ⟨⟨hzi, hzl⟩, r, hr, hsub, ?_⟩
    filter_upwards [hev₁, hev₂] with k h1 h2
    have hsub_pre : (S' k).position ⁻¹' Metric.ball z r ⊆
        (S' k).position ⁻¹' Metric.ball z r₁ := preimage_mono (Metric.ball_subset_ball (min_le_left _ _))
    have hsub_pre2 : (S' k).position ⁻¹' Metric.ball z r ⊆
        (S' k).position ⁻¹' Metric.ball z r₂ := preimage_mono (Metric.ball_subset_ball (min_le_right _ _))
    have he1 : compSet i k ∩ (S' k).position ⁻¹' Metric.ball z r =
        compSet j k ∩ (S' k).position ⁻¹' Metric.ball z r := by
      have := congrArg (· ∩ (S' k).position ⁻¹' Metric.ball z r) h1
      simpa only [inter_assoc, inter_eq_self_of_subset_right hsub_pre] using this
    have he2 : compSet j k ∩ (S' k).position ⁻¹' Metric.ball z r =
        compSet l k ∩ (S' k).position ⁻¹' Metric.ball z r := by
      have := congrArg (· ∩ (S' k).position ⁻¹' Metric.ball z r) h2
      simpa only [inter_assoc, inter_eq_self_of_subset_right hsub_pre2] using this
    exact he1.trans he2
  -- Openness of `O i j` in `(patch i).V ∩ G⁻¹(coreBall i)`.
  have hO_open : ∀ i j,
      IsOpen (((patch i).V ∩ (patch i).G ⁻¹' (patch i).coreBall) ∩ (patch i).G ⁻¹' O i j) := by
    intro i j
    rw [Metric.isOpen_iff]
    intro a ⟨⟨haV, haC⟩, haO⟩
    obtain ⟨⟨_, _⟩, r, hr_pos, hr_sub, hr_ev⟩ := haO
    have : (sheetVarifold i).Regular := hreg_b i.1 i.2.1
    have : (sheetVarifold j).Regular := hreg_b j.1 j.2.1
    have : IsFiniteMeasureOnCompacts (surfaceVarifoldMass (sheetVarifold i)) :=
      isFiniteMeasureOnCompacts_surfaceVarifoldMass _
    have : IsFiniteMeasureOnCompacts (surfaceVarifoldMass (sheetVarifold j)) :=
      isFiniteMeasureOnCompacts_surfaceVarifoldMass _
    have hres_eq : ∀ᶠ k in atTop,
        (surfaceVarifoldMass ((S' k).partVarifold (compSet i k))).restrict (Metric.ball ((patch i).G a) r) =
        (surfaceVarifoldMass ((S' k).partVarifold (compSet j k))).restrict (Metric.ball ((patch i).G a) r) := by
      filter_upwards [hr_ev] with k hk
      exact mass_partVarifold_restrict_eq_of_inter_eq (S' k) Metric.isOpen_ball.measurableSet hk
    have hW_open : IsOpen (((patch i).V ∩ (patch i).G ⁻¹' (patch i).coreBall) ∩
        (patch i).G ⁻¹' Metric.ball ((patch i).G a) r) := by
      have hopen1 : IsOpen ((patch i).V ∩ (patch i).G ⁻¹' (patch i).coreBall) :=
        (patch i).smooth.continuousOn.isOpen_inter_preimage (patch i).chart.2.1 Metric.isOpen_ball
      have hopen2 : IsOpen ((patch i).V ∩ (patch i).G ⁻¹' Metric.ball ((patch i).G a) r) :=
        (patch i).smooth.continuousOn.isOpen_inter_preimage (patch i).chart.2.1 Metric.isOpen_ball
      have heq : ((patch i).V ∩ (patch i).G ⁻¹' (patch i).coreBall) ∩
          ((patch i).V ∩ (patch i).G ⁻¹' Metric.ball ((patch i).G a) r) =
          ((patch i).V ∩ (patch i).G ⁻¹' (patch i).coreBall) ∩
          (patch i).G ⁻¹' Metric.ball ((patch i).G a) r := by
        ext b; simp only [mem_inter_iff, mem_preimage]; tauto
      rw [← heq]; exact hopen1.inter hopen2
    have haW : a ∈ ((patch i).V ∩ (patch i).G ⁻¹' (patch i).coreBall) ∩
        (patch i).G ⁻¹' Metric.ball ((patch i).G a) r :=
      ⟨⟨haV, haC⟩, Metric.mem_ball_self hr_pos⟩
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hW_open a haW
    refine ⟨δ, hδ_pos, fun b hb ↦ ?_⟩
    obtain ⟨⟨hbV, hbC⟩, hbB⟩ := hδ_sub hb
    refine ⟨⟨hbV, hbC⟩, ?_⟩
    have hb_supp_i : (patch i).G b ∈ (patch i).sheetSupport :=
      (((patch i).chart.regular.2.2 b hbV).1).1
    have hb_supp_j : (patch i).G b ∈ (patch j).sheetSupport := by
      rw [hD_eq j]
      exact (support_mem_iff_of_eventually_restrict_eq
        (htend_comp_atTop i).surfaceVarifoldMass
        (htend_comp_atTop j).surfaceVarifoldMass
        Metric.isOpen_ball hres_eq hbB).mp (by rwa [← hD_eq i])
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball ((patch i).G b) hbB
    refine ⟨⟨⟨hb_supp_i, hbC⟩, ⟨hb_supp_j, (hr_sub hbB).2⟩⟩, ρ, hρ_pos, hρ_sub.trans hr_sub, ?_⟩
    filter_upwards [hr_ev] with k hk
    have hpre : (S' k).position ⁻¹' Metric.ball ((patch i).G b) ρ ⊆
        (S' k).position ⁻¹' Metric.ball ((patch i).G a) r := preimage_mono hρ_sub
    have := congrArg (· ∩ (S' k).position ⁻¹' Metric.ball ((patch i).G b) ρ) hk
    simpa only [inter_assoc, inter_eq_self_of_subset_right hpre] using this
  -- Relative closedness of `O i j` in `inter := (D i ∩ U i) ∩ (D j ∩ U j)`.
  have hO_closed : ∀ i j, ∃ C : Set E, IsClosed C ∧
      O i j = (((patch i).sheetSupport ∩ (patch i).coreBall) ∩
        ((patch j).sheetSupport ∩ (patch j).coreBall)) ∩ C := by
    intro i j
    refine ⟨closure (O i j), isClosed_closure, Subset.antisymm (fun z hz ↦ ⟨hz.1, subset_closure hz⟩) ?_⟩
    intro z ⟨⟨hzi, hzj⟩, hzcl⟩
    by_contra hz_not
    have hz_diff := hmem_diff i hzi
    obtain ⟨m_z, a_z, r_z, L_z, _, _, ha_z, hcb_U, hev_lab, _, hsingle⟩ :=
      hlocal_cut z hz_diff ((patch i).coreBall ∩ (patch j).coreBall)
        (Metric.isOpen_ball.inter Metric.isOpen_ball) ⟨hzi.2, hzj.2⟩
    have hcb_i : Metric.closedBall z (a_z * 2) ⊆ (patch i).coreBall := hcb_U.trans inter_subset_left
    have hcb_j : Metric.closedBall z (a_z * 2) ⊆ (patch j).coreBall := hcb_U.trans inter_subset_right
    have hev_i := hsingle i hzi hcb_i
    have hev_j := hsingle j hzj hcb_j
    -- Since `z ∉ O i j`, `compSet i k ∩ f_k⁻¹(ball z a_z) ≠ compSet j k ∩ f_k⁻¹(ball z a_z)` infinitely often!
    have hfreq_ne : ∃ᶠ k in atTop,
        compSet i k ∩ (S' k).position ⁻¹' Metric.ball z a_z ≠
        compSet j k ∩ (S' k).position ⁻¹' Metric.ball z a_z := by
      intro hnot
      have hev_eq : ∀ᶠ k in atTop,
          compSet i k ∩ (S' k).position ⁻¹' Metric.ball z a_z =
          compSet j k ∩ (S' k).position ⁻¹' Metric.ball z a_z := by
        simpa only [not_frequently, not_not] using hnot
      exact hz_not ⟨⟨hzi, hzj⟩, a_z, ha_z,
        (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))).trans hcb_U,
        hev_eq⟩
    -- On that infinite set of `k`, `compSet i k ∩ compSet j k ∩ f_k⁻¹(ball z a_z) = ∅`!
    have hfreq_disj : ∃ᶠ k in atTop,
        compSet i k ∩ compSet j k ∩ (S' k).position ⁻¹' Metric.ball z a_z = ∅ := by
      refine (hfreq_ne.and_eventually (hev_i.and hev_j)).mono fun k ⟨hne, ⟨li, hli, _⟩, ⟨lj, hlj, _⟩⟩ ↦ ?_
      have hl_ne : li ≠ lj := fun heq ↦ hne (by rw [hli.2.2, hlj.2.2, heq])
      have hdisj : Disjoint (L_z k li) (L_z k lj) :=
        ((hli.2.1 lj hl_ne.symm).mono_right hli.1).symm
      ext x
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      intro ⟨hxi, hxj⟩ hxb
      have hmem_i : x ∈ L_z k li ∩ (S' k).position ⁻¹' Metric.ball z a_z :=
        hli.2.2 ▸ (⟨hxi, hxb⟩ : x ∈ compSet i k ∩ (S' k).position ⁻¹' Metric.ball z a_z)
      have hmem_j : x ∈ L_z k lj ∩ (S' k).position ⁻¹' Metric.ball z a_z :=
        hlj.2.2 ▸ (⟨hxj, hxb⟩ : x ∈ compSet j k ∩ (S' k).position ⁻¹' Metric.ball z a_z)
      exact Set.disjoint_left.mp hdisj hmem_i.1 hmem_j.1
    -- Therefore `ball z a_z` is disjoint from `O i j`, contradicting `z ∈ closure (O i j)`!
    obtain ⟨w, hwO, hwb⟩ := (Metric.mem_closure_iff.mp hzcl) a_z ha_z
    rw [dist_comm] at hwb
    obtain ⟨⟨hwi, _⟩, r_w, hr_w, _, hr_w_ev⟩ := hwO
    have hU_w : IsOpen (Metric.ball z a_z ∩ Metric.ball w r_w) :=
      Metric.isOpen_ball.inter Metric.isOpen_ball
    have hw_in : w ∈ Metric.ball z a_z ∩ Metric.ball w r_w :=
      ⟨hwb, Metric.mem_ball_self hr_w⟩
    have hev_ne := hevent_nonempty i hwi.1 hU_w hw_in
    obtain ⟨k, hdisj_k, heq_k, ⟨x, hxi, hxz, hxw⟩⟩ :=
      (hfreq_disj.and_eventually (hr_w_ev.and hev_ne)).exists
    have hmem_j : x ∈ compSet j k ∩ (S' k).position ⁻¹' Metric.ball w r_w :=
      heq_k ▸ (⟨hxi, hxw⟩ : x ∈ compSet i k ∩ (S' k).position ⁻¹' Metric.ball w r_w)
    have hxj : x ∈ compSet j k := hmem_j.1
    have : x ∈ compSet i k ∩ compSet j k ∩ (S' k).position ⁻¹' Metric.ball z a_z :=
      ⟨⟨hxi, hxj⟩, hxz⟩
    rw [hdisj_k] at this
    exact this
  -- Step 5: Build the `EmbeddedShrinkerChartAtlas E`.
  let A := buildShrinkerChartAtlas patch O hO_refl hO_symm hO_trans hO_sub hO_open hO_closed
  -- Local finiteness of chart windows on every compact `K' ⊆ Qᶜ`.
  have hfin_compact : ∀ K' : Set E, IsCompact K' → K' ⊆ Qᶜ →
      {i : I | ((patch i).coreBall ∩ (K' ∩ (ν (-1)).support)).Nonempty}.Finite := by
    intro K' hK' hK'Q
    have hKN_compact : IsCompact (K' ∩ (ν (-1)).support) :=
      hK'.of_isClosed_subset (hK'.isClosed.inter hN_closed) inter_subset_left
    have hKN_sub : K' ∩ (ν (-1)).support ⊆ (ν (-1)).support \ Q :=
      fun x ⟨hxK, hxN⟩ ↦ ⟨hxN, hK'Q hxK⟩
    obtain ⟨N₀, hN₀⟩ := exists_compactBand_superset hQ_closed hKN_compact hKN_sub
    let F_IB : Set IB :=
      (Sum.inl '' (univ : Set (Fin t0.card))) ∪
      (⋃ n ∈ Finset.range N₀, (fun a : Fin (m_sh n) ↦ Sum.inr ⟨n, a⟩) '' univ)
    have hF_IB_fin : F_IB.Finite :=
      (finite_univ.image Sum.inl).union
        ((Finset.range N₀).finite_toSet.biUnion fun _ _ ↦ finite_univ.image _)
    have hsub : {i : I | ((patch i).coreBall ∩ (K' ∩ (ν (-1)).support)).Nonempty} ⊆
        ⋃ ib ∈ F_IB, ⋃ j : Fin (Bdata₀ ib).mult,
          (fun a : Fin (kp ib j) ↦ (⟨ib, j, a⟩ : I)) '' univ := by
      rintro ⟨ib, j, a⟩ ⟨x, hxC, hxKN⟩
      have hxU : x ∈ Metric.ball (seedData ib).center ((seedData ib).aScale * 2) := by
        have h1 := (patch ⟨ib, j, a⟩).U_subset_ball
          ((patch ⟨ib, j, a⟩).closedCore_subset_U (Metric.ball_subset_closedBall hxC))
        exact Metric.ball_subset_ball (hs_b ib).2 h1
      have hib : ib ∈ F_IB := by
        rcases ib with a₀ | ⟨n, aₙ⟩
        · exact Or.inl ⟨a₀, mem_univ _, rfl⟩
        · right
          by_contra hnot
          have hn_ge : N₀ ≤ n := by
            by_contra hlt; push Not at hlt
            exact hnot (mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr hlt, aₙ, mem_univ _, rfl⟩)
          exact Set.disjoint_left.mp (hsd_disj n aₙ) hxU
            (compactBand_mono _ Q hn_ge (hN₀ hxKN))
      exact mem_iUnion₂.mpr ⟨ib, hib, mem_iUnion.mpr ⟨j, a, mem_univ _, rfl⟩⟩
    exact (hF_IB_fin.biUnion fun ib _ ↦ finite_iUnion fun j ↦ finite_univ.image _).subset hsub
  have hfiber_fin : ∀ z ∈ (ν (-1)).support \ Q, {i : A.ι | z ∈ A.D i ∩ A.U i}.Finite := by
    intro z hz
    refine (hfin_compact {z} isCompact_singleton (singleton_subset_iff.mpr hz.2)).subset ?_
    intro i hi
    exact ⟨z, hi.2, rfl, hz.1⟩
  -- Half-core cover lemma: for every `ib : IB` and `z ∈ spt(V_b ib j) ∩ ball center (aScale / 2)`,
  -- there is a patch `⟨ib, j, a⟩` whose half-core ball contains `z`.
  have hhalf_patch : ∀ (ib : IB) (j : Fin (Bdata₀ ib).mult) {z : E},
      z ∈ (surfaceVarifoldMass (V_b ib j)).support →
      z ∈ Metric.ball (seedData ib).center ((seedData ib).aScale / 2) →
      ∃ a : Fin (kp ib j), z ∈ Metric.closedBall (patch ⟨ib, j, a⟩).coreCenter
        ((patch ⟨ib, j, a⟩).coreRadius / 2) := by
    intro ib j z hzj hz_half
    have hz_in : z ∈ (surfaceVarifoldMass ((Bdata₀ ib).comp j)).support ∩
        Metric.closedBall (Bdata₀ ib).center ((Bdata₀ ib).radius / 2) :=
      ⟨hzj, Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (by linarith [(hs_b ib).1]) hz_half)⟩
    obtain ⟨a, hza⟩ := mem_iUnion.mp (hPdata₀_cov ib j hz_in)
    refine ⟨a, ?_⟩
    exact Metric.ball_subset_closedBall hza
  -- Exact range of `A.immersion`.
  have hrange : range A.immersion = (ν (-1)).support \ Q := by
    rw [A.range_immersion]
    ext z
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩; exact hmem_diff i hi
    · intro hz
      obtain ⟨ib, hz_half⟩ := hIB_cover z hz
      have hz_full : z ∈ Metric.ball (Bdata₀ ib).center (Bdata₀ ib).radius :=
        Metric.ball_subset_ball (by linarith [(hs_b ib).1, (seedData ib).aScale_pos]) hz_half
      have hz_sup : z ∈ ⋃ j : Fin (Bdata₀ ib).mult,
          (surfaceVarifoldMass ((Bdata₀ ib).comp j)).support ∩
            Metric.ball (Bdata₀ ib).center (Bdata₀ ib).radius :=
        (Bdata₀ ib).support_eq ▸ ⟨hz.1, hz_full⟩
      obtain ⟨j, hzj, _⟩ := mem_iUnion.mp hz_sup
      obtain ⟨a, hza⟩ := hhalf_patch ib j hzj hz_half
      refine ⟨⟨ib, j, a⟩, ?_, ?_⟩
      · change z ∈ (patch ⟨ib, j, a⟩).sheetSupport
        rw [hD_eq ⟨ib, j, a⟩]; exact hzj
      · exact Metric.closedBall_subset_ball (by linarith [(patch ⟨ib, j, a⟩).coreRadius_pos]) hza
  -- Exact fiber multiplicity `Nat.card (Quotient (A.fiberSetoid z)) = θ z`!
  have hmult : ∀ z ∈ (ν (-1)).support \ Q,
      (Nat.card (Quotient (A.fiberSetoid z)) : ℝ) = θ z := by
    intro z hz
    let Fset : Set I := {i : I | z ∈ A.D i ∩ A.U i}
    have hF_fin : Fset.Finite := hfiber_fin z hz
    let F : Finset I := hF_fin.toFinset
    obtain ⟨ib₀, hz_half₀⟩ := hIB_cover z hz
    have hU₀_open : IsOpen ((⋂ i ∈ F, (patch i).coreBall) ∩
        Metric.ball (seedData ib₀).center ((seedData ib₀).aScale / 2)) :=
      (F.finite_toSet.isOpen_biInter fun _ _ ↦ Metric.isOpen_ball).inter Metric.isOpen_ball
    have hzU₀ : z ∈ (⋂ i ∈ F, (patch i).coreBall) ∩
        Metric.ball (seedData ib₀).center ((seedData ib₀).aScale / 2) :=
      ⟨mem_iInter₂.mpr fun i hi ↦ ((hF_fin.mem_toFinset.mp hi)).2, hz_half₀⟩
    obtain ⟨m_z, a_z, r_z, L_z, hm_z, hθz, ha_z, hcb_U, hev_lab, hev_Lne, hsingle⟩ :=
      hlocal_cut z hz _ hU₀_open hzU₀
    have hcb_in_F : ∀ i ∈ F, Metric.closedBall z (a_z * 2) ⊆ (patch i).coreBall :=
      fun i hi w hw ↦ mem_iInter₂.mp (hcb_U hw).1 i hi
    have hcb_in_ib₀ : Metric.closedBall z (a_z * 2) ⊆
        Metric.ball (seedData ib₀).center ((seedData ib₀).aScale / 2) :=
      fun w hw ↦ (hcb_U hw).2
    -- Wait: for `z`, pick a basis ball `B ∈ basis` with `z ∈ B ⊆ ball z a_z`!
    obtain ⟨B_set, hB_mem, hzB, hB_sub⟩ := hbasis_is.exists_subset_of_mem_open
      (Metric.mem_ball_self ha_z) Metric.isOpen_ball
    let B : ↥basis := ⟨B_set, hB_mem⟩
    have hB_open : IsOpen B.val := hbasis_is.isOpen hB_mem
    -- Eventually for EVERY `i ∈ F`, there is a unique `l_i k : Fin m_z` with
    -- `L_z k (l_i k) ⊆ compSet i k` and `compSet i k ∩ f_k⁻¹(ball z a_z) = L_z k (l_i k) ∩ f_k⁻¹(ball z a_z)`.
    have hev_all_F : ∀ᶠ k in atTop, ∀ i ∈ F, ∃! l : Fin m_z,
        L_z k l ⊆ compSet i k ∧
        (∀ l', l' ≠ l → Disjoint (L_z k l') (compSet i k)) ∧
        compSet i k ∩ (S' k).position ⁻¹' Metric.ball z a_z =
          L_z k l ∩ (S' k).position ⁻¹' Metric.ball z a_z :=
      (Filter.eventually_all_finset F).mpr fun i hi ↦ hsingle i (hF_fin.mem_toFinset.mp hi) (hcb_in_F i hi)
    -- Eventually for EVERY pair `(i, j) ∈ F ×ˢ F`, `ind` on `B` is settled!
    have hev_pairs : ∀ᶠ k in atTop, ∀ i ∈ F, ∀ j ∈ F,
        ((compSet i k ∩ (S' k).position ⁻¹' B.val = compSet j k ∩ (S' k).position ⁻¹' B.val) ↔
          z ∈ O i j) := by
      refine (Filter.eventually_all_finset F).mpr fun i hi ↦ (Filter.eventually_all_finset F).mpr fun j hj ↦ ?_
      have hzi : z ∈ (patch i).sheetSupport ∩ (patch i).coreBall := hF_fin.mem_toFinset.mp hi
      have hzj : z ∈ (patch j).sheetSupport ∩ (patch j).coreBall := hF_fin.mem_toFinset.mp hj
      rcases hbasis_dich i j B with hev_eq | hev_ne
      · obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hB_open z hzB
        have hzO : z ∈ O i j := by
          refine ⟨⟨hzi, hzj⟩, ρ, hρ_pos, fun w hw ↦ ⟨hcb_in_F i hi
            (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) (hB_sub (hρ_sub hw)))),
            hcb_in_F j hj
            (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) (hB_sub (hρ_sub hw))))⟩, ?_⟩
          filter_upwards [hev_eq] with k hk
          have hpre : (S' k).position ⁻¹' Metric.ball z ρ ⊆ (S' k).position ⁻¹' B.val :=
            preimage_mono hρ_sub
          have := congrArg (· ∩ (S' k).position ⁻¹' Metric.ball z ρ) hk
          simpa only [inter_assoc, inter_eq_self_of_subset_right hpre] using this
        filter_upwards [hev_eq] with k hk
        exact ⟨fun _ ↦ hzO, fun _ ↦ hk⟩
      · have hz_notO : z ∉ O i j := by
          intro hzO
          -- If `z ∈ O i j`, shrink to a ball `ball z ρ ⊆ B.val` where `compSet i = compSet j` eventually.
          -- Pick `k` large enough that `compSet i k` meets `ball z ρ` AND `L_z k` uniquely identifies both!
          obtain ⟨_, r, hr_pos, _, hr_ev⟩ := hzO
          have hmin_open : IsOpen (B.val ∩ Metric.ball z r) := hB_open.inter Metric.isOpen_ball
          have hne_ev := hevent_nonempty i hzi.1 hmin_open ⟨hzB, Metric.mem_ball_self hr_pos⟩
          obtain ⟨k, hneq_k, heq_r, ⟨x, hxi, hxB, hxr⟩, ⟨li, hli, _⟩, ⟨lj, hlj, _⟩⟩ :=
            (hev_ne.and (hr_ev.and (hne_ev.and ((hsingle i hzi (hcb_in_F i hi)).and
              (hsingle j hzj (hcb_in_F j hj)))))).exists
          have hmem_j : x ∈ compSet j k ∩ (S' k).position ⁻¹' Metric.ball z r :=
            heq_r ▸ (⟨hxi, hxr⟩ : x ∈ compSet i k ∩ (S' k).position ⁻¹' Metric.ball z r)
          have hxj : x ∈ compSet j k := hmem_j.1
          have hx_az : x ∈ (S' k).position ⁻¹' Metric.ball z a_z := hB_sub hxB
          have hli_eq : li = lj := by
            by_contra hne
            have hmem_lj : x ∈ L_z k lj ∩ (S' k).position ⁻¹' Metric.ball z a_z :=
              hlj.2.2 ▸ (⟨hxj, hx_az⟩ : x ∈ compSet j k ∩ (S' k).position ⁻¹' Metric.ball z a_z)
            have hmem_li : x ∈ L_z k li ∩ (S' k).position ⁻¹' Metric.ball z a_z :=
              hli.2.2 ▸ (⟨hxi, hx_az⟩ : x ∈ compSet i k ∩ (S' k).position ⁻¹' Metric.ball z a_z)
            exact Set.disjoint_left.mp ((hli.2.1 lj (Ne.symm hne)).mono_right hli.1)
              hmem_lj.1 hmem_li.1
          have hB_eq : compSet i k ∩ (S' k).position ⁻¹' B.val =
              compSet j k ∩ (S' k).position ⁻¹' B.val := by
            have hpre : (S' k).position ⁻¹' B.val ⊆ (S' k).position ⁻¹' Metric.ball z a_z :=
              preimage_mono hB_sub
            have h1 := congrArg (· ∩ (S' k).position ⁻¹' B.val) hli.2.2
            have h2 := congrArg (· ∩ (S' k).position ⁻¹' B.val) hlj.2.2
            simp only [inter_assoc, inter_eq_self_of_subset_right hpre] at h1 h2
            rw [h1, h2, hli_eq]
          exact hneq_k hB_eq
        filter_upwards [hev_ne] with k hk
        exact ⟨fun heq ↦ (hk heq).elim, fun hzO ↦ (hz_notO hzO).elim⟩
    -- Pick a single sufficiently large `k₀` where ALL of the above hold simultaneously!
    have htail_ib₀ : ∀ᶠ k in atTop, tail_b ib₀ ≤ k ∧
        (seedData ib₀).aScale / 2 + dist z (seedData ib₀).center < t₀_b ib₀ (σ k - tail_b ib₀) := by
      have h1 := eventually_ge_atTop (tail_b ib₀)
      have hd_lt : (seedData ib₀).aScale / 2 + dist z (seedData ib₀).center < s_b ib₀ := by
        have hdz : dist z (seedData ib₀).center < (seedData ib₀).aScale / 2 :=
          Metric.mem_ball.mp hz_half₀
        linarith [(hs_b ib₀).1]
      have h2 := ((tendsto_sub_atTop_nat (tail_b ib₀)).comp hσ_mono.tendsto_atTop).eventually
        ((ht₀_b ib₀).eventually (Ioi_mem_nhds hd_lt))
      exact h1.and h2
    have hB_in_half : B.val ⊆ Metric.ball (seedData ib₀).center ((seedData ib₀).aScale / 2) :=
      fun w hw ↦ hcb_in_ib₀ (Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (by linarith) (hB_sub hw)))
    obtain ⟨ρ_B, hρ_B_pos, hρ_B_sub⟩ := Metric.isOpen_iff.mp hB_open z hzB
    have hne_L_ev : ∀ᶠ k in atTop, ∀ l : Fin m_z,
        (L_z k l ∩ (S' k).position ⁻¹' Metric.ball z ρ_B).Nonempty := hev_Lne ρ_B hρ_B_pos
    obtain ⟨k₀, hlab₀, hallF₀, hpairs₀, ⟨htail₀, _⟩, hLne₀⟩ :=
      (hev_lab.and (hev_all_F.and (hev_pairs.and (htail_ib₀.and hne_L_ev)))).exists
    -- Define `Φ : {i : I // z ∈ A.D i ∩ A.U i} → Fin m_z` sending `i` to its unique `l` at `k₀`.
    let Φ (i : {i : I // z ∈ A.D i ∩ A.U i}) : Fin m_z :=
      Classical.choose (hallF₀ i.val (hF_fin.mem_toFinset.mpr i.property))
    have hΦ_spec : ∀ i : {i : I // z ∈ A.D i ∩ A.U i},
        L_z k₀ (Φ i) ⊆ compSet i.val k₀ ∧
        (∀ l', l' ≠ Φ i → Disjoint (L_z k₀ l') (compSet i.val k₀)) ∧
        compSet i.val k₀ ∩ (S' k₀).position ⁻¹' Metric.ball z a_z =
          L_z k₀ (Φ i) ∩ (S' k₀).position ⁻¹' Metric.ball z a_z :=
      fun i ↦ (Classical.choose_spec (hallF₀ i.val (hF_fin.mem_toFinset.mpr i.property))).1
    -- `Φ` respects `A.fiberSetoid z`: `Φ i = Φ j ↔ z ∈ O i j`.
    have hΦ_iff : ∀ i j : {i : I // z ∈ A.D i ∩ A.U i},
        Φ i = Φ j ↔ z ∈ A.O i.val j.val := by
      intro i j
      change Φ i = Φ j ↔ z ∈ O i.val j.val
      rw [← hpairs₀ i.val (hF_fin.mem_toFinset.mpr i.property)
        j.val (hF_fin.mem_toFinset.mpr j.property)]
      have hpre : (S' k₀).position ⁻¹' B.val ⊆ (S' k₀).position ⁻¹' Metric.ball z a_z :=
        preimage_mono hB_sub
      have h1 := congrArg (· ∩ (S' k₀).position ⁻¹' B.val) (hΦ_spec i).2.2
      have h2 := congrArg (· ∩ (S' k₀).position ⁻¹' B.val) (hΦ_spec j).2.2
      simp only [inter_assoc, inter_eq_self_of_subset_right hpre] at h1 h2
      constructor
      · intro heq; rw [h1, h2, heq]
      · intro heq
        by_contra hne
        have hdisj : Disjoint (L_z k₀ (Φ i)) (L_z k₀ (Φ j)) :=
          ((hΦ_spec i).2.1 (Φ j) (Ne.symm hne)).mono_right (hΦ_spec i).1 |>.symm
        obtain ⟨x, hxl, hxb⟩ := hLne₀ (Φ i)
        have hxiB : x ∈ compSet i.val k₀ ∩ (S' k₀).position ⁻¹' B.val :=
          ⟨(hΦ_spec i).1 hxl, hρ_B_sub hxb⟩
        have hxjB : x ∈ compSet j.val k₀ ∩ (S' k₀).position ⁻¹' B.val := heq ▸ hxiB
        have hxl_j : x ∈ L_z k₀ (Φ j) := (h2 ▸ hxjB).1
        exact Set.disjoint_left.mp hdisj hxl hxl_j
    -- Descend `Φ` to an injection `Quotient (A.fiberSetoid z) ↪ Fin m_z`, and prove surjectivity
    -- by counting the `m_z` active sheets of `ib₀` containing `z`!
    let Φq : Quotient (A.fiberSetoid z) → Fin m_z :=
      Quotient.lift Φ fun i j hij ↦ (hΦ_iff i j).mpr hij
    have hΦq_inj : Injective Φq := by
      intro q₁ q₂ heq
      induction q₁ using Quotient.inductionOn with
      | _ i =>
        induction q₂ using Quotient.inductionOn with
        | _ j => exact Quotient.sound ((hΦ_iff i j).mp heq)
    have hΦq_surj : Surjective Φq := by
      let J_z : Type := {j : Fin (Bdata₀ ib₀).mult // z ∈ (surfaceVarifoldMass (V_b ib₀ j)).support}
      have hz_ib₀ : z ∈ Metric.ball (Bdata₀ ib₀).center (Bdata₀ ib₀).radius :=
        Metric.ball_subset_ball (by linarith [(hs_b ib₀).1, (seedData ib₀).aScale_pos]) hz_half₀
      have hcard_J : Nat.card J_z = m_z := by
        have h := (Bdata₀ ib₀).density_eq z hz_ib₀
        rw [hθz] at h
        exact_mod_cast h.symm
      choose aj haj using fun j : J_z ↦ hhalf_patch ib₀ j.val j.property hz_half₀
      let rep (j : J_z) : {i : I // z ∈ A.D i ∩ A.U i} :=
        ⟨⟨ib₀, j.val, aj j⟩,
          ⟨by change z ∈ (patch ⟨ib₀, j.val, aj j⟩).sheetSupport; rw [hD_eq ⟨ib₀, j.val, aj j⟩]; exact j.property,
           Metric.closedBall_subset_ball (by linarith [(patch ⟨ib₀, j.val, aj j⟩).coreRadius_pos]) (haj j)⟩⟩
      let ψ_J (j : J_z) : Fin m_z := Φ (rep j)
      have hψ_inj : Injective ψ_J := by
        intro j₁ j₂ heq
        by_contra hne
        have hσk₀ : tail_b ib₀ ≤ σ k₀ := htail₀.trans (hσ_mono.id_le k₀)
        have hlab_ib₀ := hlab₀_b ib₀ (σ k₀ - tail_b ib₀)
        rw [Nat.add_sub_cancel' hσk₀] at hlab_ib₀
        obtain ⟨_, eB, heB⟩ := hlab_ib₀
        have hdisj : Disjoint (compSet (rep j₁).val k₀) (compSet (rep j₂).val k₀) := by
          simp only [rep, compSet, compSet₀, hσk₀, dite_true, heB]
          exact component_disjoint _ (eB.injective.ne fun h ↦ hne (Subtype.ext h))
        obtain ⟨x, hxl, _⟩ := hLne₀ (ψ_J j₁)
        exact Set.disjoint_left.mp hdisj
          ((hΦ_spec (rep j₁)).1 hxl)
          ((hΦ_spec (rep j₂)).1 (by rw [show Φ (rep j₂) = Φ (rep j₁) from heq.symm]; exact hxl))
      have : Fintype J_z := Fintype.ofFinite J_z
      have hψ_surj : Surjective ψ_J := by
        let e : J_z ≃ Fin m_z := Fintype.equivOfCardEq (by
          rw [← Nat.card_eq_fintype_card, hcard_J, Fintype.card_fin])
        exact (Finite.injective_iff_surjective_of_equiv e).mp hψ_inj
      intro l
      obtain ⟨j, hj⟩ := hψ_surj l
      exact ⟨Quotient.mk _ (rep j), hj⟩
    have hcard : Nat.card (Quotient (A.fiberSetoid z)) = m_z := by
      simpa only [Nat.card_fin] using Nat.card_congr (Equiv.ofBijective Φq ⟨hΦq_inj, hΦq_surj⟩)
    rw [hcard, hθz]
  -- Properness of `A.immersion` over every compact `K' ⊆ Qᶜ` via `buildShrinkerChartAtlas_isCompact_preimage`!
  have hproper : ∀ K' : Set E, IsCompact K' → K' ⊆ Qᶜ → IsCompact (A.immersion ⁻¹' K') := by
    intro K' hK' hK'Q
    let F : Finset I := (hfin_compact K' hK' hK'Q).toFinset
    refine buildShrinkerChartAtlas_isCompact_preimage patch O hO_refl hO_symm hO_trans hO_sub
      hO_open hO_closed hK' hK'Q F ?_
    dsimp only
    intro q hq
    let z := A.immersion q
    have hz_diff : z ∈ (ν (-1)).support \ Q := hrange ▸ mem_range_self q
    obtain ⟨ib, hz_half⟩ := hIB_cover z hz_diff
    let Fz : Finset I := (hfiber_fin z hz_diff).toFinset
    have hFz_sub : Fz ⊆ F := fun i hi ↦ (hfin_compact K' hK' hK'Q).mem_toFinset.mpr
      ⟨z, ((hfiber_fin z hz_diff).mem_toFinset.mp hi).2, hq, hz_diff.1⟩
    have hU₀_open : IsOpen ((⋂ i ∈ Fz, (patch i).coreBall) ∩
        Metric.ball (seedData ib).center ((seedData ib).aScale / 2)) :=
      (Fz.finite_toSet.isOpen_biInter fun _ _ ↦ Metric.isOpen_ball).inter Metric.isOpen_ball
    have hzU₀ : z ∈ (⋂ i ∈ Fz, (patch i).coreBall) ∩
        Metric.ball (seedData ib).center ((seedData ib).aScale / 2) :=
      ⟨mem_iInter₂.mpr fun i hi ↦ ((hfiber_fin z hz_diff).mem_toFinset.mp hi).2, hz_half⟩
    obtain ⟨m_z, a_z, r_z, L_z, hm_z, hθz, ha_z, hcb_U, hev_lab, hev_Lne, hsingle⟩ :=
      hlocal_cut z hz_diff _ hU₀_open hzU₀
    have hcb_in_Fz : ∀ i ∈ Fz, Metric.closedBall z (a_z * 2) ⊆ (patch i).coreBall :=
      fun i hi w hw ↦ mem_iInter₂.mp (hcb_U hw).1 i hi
    obtain ⟨B_set, hB_mem, hzB, hB_sub⟩ := hbasis_is.exists_subset_of_mem_open
      (Metric.mem_ball_self ha_z) Metric.isOpen_ball
    let B : ↥basis := ⟨B_set, hB_mem⟩
    have hB_open : IsOpen B.val := hbasis_is.isOpen hB_mem
    obtain ⟨ρ_B, hρ_B_pos, hρ_B_sub⟩ := Metric.isOpen_iff.mp hB_open z hzB
    have hev_all_Fz : ∀ᶠ k in atTop, ∀ i ∈ Fz, ∃! l : Fin m_z,
        L_z k l ⊆ compSet i k ∧
        (∀ l', l' ≠ l → Disjoint (L_z k l') (compSet i k)) ∧
        compSet i k ∩ (S' k).position ⁻¹' Metric.ball z a_z =
          L_z k l ∩ (S' k).position ⁻¹' Metric.ball z a_z :=
      (Filter.eventually_all_finset Fz).mpr fun i hi ↦
        hsingle i ((hfiber_fin z hz_diff).mem_toFinset.mp hi) (hcb_in_Fz i hi)
    have hev_pairs : ∀ᶠ k in atTop, ∀ i ∈ Fz, ∀ j ∈ Fz,
        ((compSet i k ∩ (S' k).position ⁻¹' B.val = compSet j k ∩ (S' k).position ⁻¹' B.val) ↔
          z ∈ O i j) := by
      refine (Filter.eventually_all_finset Fz).mpr fun i hi ↦
        (Filter.eventually_all_finset Fz).mpr fun j hj ↦ ?_
      have hzi := (hfiber_fin z hz_diff).mem_toFinset.mp hi
      have hzj := (hfiber_fin z hz_diff).mem_toFinset.mp hj
      rcases hbasis_dich i j B with hev_eq | hev_ne
      · have hzO : z ∈ O i j := by
          refine ⟨⟨hzi, hzj⟩, ρ_B, hρ_B_pos, fun w hw ↦ ⟨hcb_in_Fz i hi
            (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) (hB_sub (hρ_B_sub hw)))),
            hcb_in_Fz j hj
            (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) (hB_sub (hρ_B_sub hw))))⟩, ?_⟩
          filter_upwards [hev_eq] with k hk
          have hpre : (S' k).position ⁻¹' Metric.ball z ρ_B ⊆ (S' k).position ⁻¹' B.val :=
            preimage_mono hρ_B_sub
          have := congrArg (· ∩ (S' k).position ⁻¹' Metric.ball z ρ_B) hk
          simpa only [inter_assoc, inter_eq_self_of_subset_right hpre] using this
        filter_upwards [hev_eq] with k hk
        exact ⟨fun _ ↦ hzO, fun _ ↦ hk⟩
      · have hz_notO : z ∉ O i j := by
          intro hzO
          obtain ⟨_, r, hr_pos, _, hr_ev⟩ := hzO
          have hne_ev := hevent_nonempty i hzi.1 (hB_open.inter Metric.isOpen_ball) ⟨hzB, Metric.mem_ball_self hr_pos⟩
          obtain ⟨k, hneq_k, heq_r, ⟨x, hxi, hxB, hxr⟩, ⟨li, hli, _⟩, ⟨lj, hlj, _⟩⟩ :=
            (hev_ne.and (hr_ev.and (hne_ev.and ((hsingle i hzi (hcb_in_Fz i hi)).and
              (hsingle j hzj (hcb_in_Fz j hj)))))).exists
          have hmem_j : x ∈ compSet j k ∩ (S' k).position ⁻¹' Metric.ball z r :=
            heq_r ▸ (⟨hxi, hxr⟩ : x ∈ compSet i k ∩ (S' k).position ⁻¹' Metric.ball z r)
          have hxj : x ∈ compSet j k := hmem_j.1
          have hx_az : x ∈ (S' k).position ⁻¹' Metric.ball z a_z := hB_sub hxB
          have hli_eq : li = lj := by
            by_contra hne
            have hmem_lj : x ∈ L_z k lj ∩ (S' k).position ⁻¹' Metric.ball z a_z :=
              hlj.2.2 ▸ (⟨hxj, hx_az⟩ : x ∈ compSet j k ∩ (S' k).position ⁻¹' Metric.ball z a_z)
            have hmem_li : x ∈ L_z k li ∩ (S' k).position ⁻¹' Metric.ball z a_z :=
              hli.2.2 ▸ (⟨hxi, hx_az⟩ : x ∈ compSet i k ∩ (S' k).position ⁻¹' Metric.ball z a_z)
            exact Set.disjoint_left.mp ((hli.2.1 lj (Ne.symm hne)).mono_right hli.1)
              hmem_lj.1 hmem_li.1
          have hpre : (S' k).position ⁻¹' B.val ⊆ (S' k).position ⁻¹' Metric.ball z a_z := preimage_mono hB_sub
          have h1 := congrArg (· ∩ (S' k).position ⁻¹' B.val) hli.2.2
          have h2 := congrArg (· ∩ (S' k).position ⁻¹' B.val) hlj.2.2
          simp only [inter_assoc, inter_eq_self_of_subset_right hpre] at h1 h2
          exact hneq_k (by rw [h1, h2, hli_eq])
        filter_upwards [hev_ne] with k hk
        exact ⟨fun heq ↦ (hk heq).elim, fun hzO ↦ (hz_notO hzO).elim⟩
    obtain ⟨k₀, hallF₀, hpairs₀, htail₀, hLne₀⟩ :=
      (hev_all_Fz.and (hev_pairs.and ((eventually_ge_atTop (tail_b ib)).and (hev_Lne ρ_B hρ_B_pos)))).exists
    let Φ (i : {i : I // z ∈ A.D i ∩ A.U i}) : Fin m_z :=
      Classical.choose (hallF₀ i.val ((hfiber_fin z hz_diff).mem_toFinset.mpr i.property))
    have hΦ_spec : ∀ i : {i : I // z ∈ A.D i ∩ A.U i},
        L_z k₀ (Φ i) ⊆ compSet i.val k₀ ∧
        (∀ l', l' ≠ Φ i → Disjoint (L_z k₀ l') (compSet i.val k₀)) ∧
        compSet i.val k₀ ∩ (S' k₀).position ⁻¹' Metric.ball z a_z =
          L_z k₀ (Φ i) ∩ (S' k₀).position ⁻¹' Metric.ball z a_z :=
      fun i ↦ (Classical.choose_spec (hallF₀ i.val ((hfiber_fin z hz_diff).mem_toFinset.mpr i.property))).1
    have hΦ_iff : ∀ i j : {i : I // z ∈ A.D i ∩ A.U i}, Φ i = Φ j ↔ z ∈ A.O i.val j.val := by
      intro i j
      change Φ i = Φ j ↔ z ∈ O i.val j.val
      rw [← hpairs₀ i.val ((hfiber_fin z hz_diff).mem_toFinset.mpr i.property)
        j.val ((hfiber_fin z hz_diff).mem_toFinset.mpr j.property)]
      have hpre : (S' k₀).position ⁻¹' B.val ⊆ (S' k₀).position ⁻¹' Metric.ball z a_z := preimage_mono hB_sub
      have h1 := congrArg (· ∩ (S' k₀).position ⁻¹' B.val) (hΦ_spec i).2.2
      have h2 := congrArg (· ∩ (S' k₀).position ⁻¹' B.val) (hΦ_spec j).2.2
      simp only [inter_assoc, inter_eq_self_of_subset_right hpre] at h1 h2
      constructor
      · intro heq; rw [h1, h2, heq]
      · intro heq
        by_contra hne
        have hdisj : Disjoint (L_z k₀ (Φ i)) (L_z k₀ (Φ j)) :=
          ((hΦ_spec i).2.1 (Φ j) (Ne.symm hne)).mono_right (hΦ_spec i).1 |>.symm
        obtain ⟨x, hxl, hxb⟩ := hLne₀ (Φ i)
        have hxiB : x ∈ compSet i.val k₀ ∩ (S' k₀).position ⁻¹' B.val :=
          ⟨(hΦ_spec i).1 hxl, hρ_B_sub hxb⟩
        have hxjB : x ∈ compSet j.val k₀ ∩ (S' k₀).position ⁻¹' B.val := heq ▸ hxiB
        exact Set.disjoint_left.mp hdisj hxl (h2 ▸ hxjB).1
    let J_z : Type := {j : Fin (Bdata₀ ib).mult // z ∈ (surfaceVarifoldMass (V_b ib j)).support}
    have hz_ib : z ∈ Metric.ball (Bdata₀ ib).center (Bdata₀ ib).radius :=
      Metric.ball_subset_ball (by linarith [(hs_b ib).1, (seedData ib).aScale_pos]) hz_half
    have hcard_J : Nat.card J_z = m_z := by
      have h := (Bdata₀ ib).density_eq z hz_ib
      rw [hθz] at h
      exact_mod_cast h.symm
    choose aj haj using fun j : J_z ↦ hhalf_patch ib j.val j.property hz_half
    let rep (j : J_z) : {i : I // z ∈ A.D i ∩ A.U i} :=
      ⟨⟨ib, j.val, aj j⟩,
        ⟨by change z ∈ (patch ⟨ib, j.val, aj j⟩).sheetSupport; rw [hD_eq ⟨ib, j.val, aj j⟩]; exact j.property,
         Metric.closedBall_subset_ball (by linarith [(patch ⟨ib, j.val, aj j⟩).coreRadius_pos]) (haj j)⟩⟩
    have hψ_inj : Injective (fun j : J_z ↦ Φ (rep j)) := by
      intro j₁ j₂ heq
      by_contra hne
      have hσk₀ : tail_b ib ≤ σ k₀ := htail₀.trans (hσ_mono.id_le k₀)
      have hlab_ib := hlab₀_b ib (σ k₀ - tail_b ib)
      rw [Nat.add_sub_cancel' hσk₀] at hlab_ib
      obtain ⟨_, eB, heB⟩ := hlab_ib
      have hdisj : Disjoint (compSet (rep j₁).val k₀) (compSet (rep j₂).val k₀) := by
        simp only [rep, compSet, compSet₀, hσk₀, dite_true, heB]
        exact component_disjoint _ (eB.injective.ne fun h ↦ hne (Subtype.ext h))
      obtain ⟨x, hxl, _⟩ := hLne₀ (Φ (rep j₁))
      exact Set.disjoint_left.mp hdisj
        ((hΦ_spec (rep j₁)).1 hxl)
        ((hΦ_spec (rep j₂)).1 (by rw [show Φ (rep j₂) = Φ (rep j₁) from heq.symm]; exact hxl))
    have : Fintype J_z := Fintype.ofFinite J_z
    have hψ_surj : Surjective (fun j : J_z ↦ Φ (rep j)) := by
      let e : J_z ≃ Fin m_z := Fintype.equivOfCardEq (by
        rw [← Nat.card_eq_fintype_card, hcard_J, Fintype.card_fin])
      exact (Finite.injective_iff_surjective_of_equiv e).mp hψ_inj
    obtain ⟨⟨i₀, a₀⟩, hq_rep⟩ := Quotient.exists_rep q
    have hGz₀ : A.G i₀ a₀.val = z := by
      change A.immersion (Quotient.mk _ ⟨i₀, a₀⟩) = z
      rw [hq_rep]
    have hx_mem : z ∈ A.D i₀ ∩ A.U i₀ := by
      refine ⟨?_, by rw [← hGz₀]; exact a₀.property.2⟩
      rw [← hGz₀]
      exact ((patch i₀).chart.regular.2.2 a₀.val a₀.property.1).1.1
    obtain ⟨j, hj⟩ := hψ_surj (Φ ⟨i₀, hx_mem⟩)
    have hO_eq : z ∈ A.O i₀ (rep j).val := (hΦ_iff ⟨i₀, hx_mem⟩ (rep j)).mp hj.symm
    have hrep_prop : z ∈ (patch (rep j).val).sheetSupport ∩ (patch (rep j).val).coreBall :=
      (rep j).property
    have hz_U : z ∈ (patch (rep j).val).U :=
      (patch (rep j).val).closedCore_subset_U (Metric.ball_subset_closedBall hrep_prop.2)
    have hreg_z := (patch (rep j).val).chart.regular.1 z ⟨hrep_prop.1, hz_U⟩
    have hGz : (patch (rep j).val).G ((patch (rep j).val).proj z) = z := hreg_z.2
    let a_pt : ↥(A.V (rep j).val) :=
      ⟨(patch (rep j).val).proj z,
        hreg_z.1,
        by
          change (patch (rep j).val).G ((patch (rep j).val).proj z) ∈ (patch (rep j).val).coreBall
          rw [hGz]; exact hrep_prop.2⟩
    have hq_eq : A.ιMap (rep j).val a_pt = q := by
      rw [← hq_rep]
      apply Quotient.sound
      refine ⟨?_, ?_⟩
      · change A.G (rep j).val a_pt.val = A.G i₀ a₀.val
        exact hGz.trans hGz₀.symm
      · change (patch (rep j).val).G ((patch (rep j).val).proj z) ∈ O (rep j).val i₀
        rw [hGz, hO_symm (rep j).val i₀]; exact hO_eq
    refine ⟨(rep j).val, hFz_sub ((hfiber_fin z hz_diff).mem_toFinset.mpr (rep j).property),
      a_pt, hq_eq, by change (patch (rep j).val).G a_pt.val ∈ _; rw [hGz]; exact haj j⟩
  -- Forward area lower bound for `hTransfer`.
  have hO_area : ∀ i j z, z ∈ A.O i j →
      ∃ r > 0, Metric.closedBall z r ⊆ A.U i ∩ A.U j ∧
        ∀ᶠ k in atTop, ENNReal.ofReal ((3 / 4 : ℝ) * Real.pi * r ^ 2) ≤
          (S (diag k)).area (compSet i k ∩ compSet j k ∩ (S (diag k)).position ⁻¹' Metric.ball z r) := by
    intro i j z ⟨⟨hzi, _⟩, r₀, hr₀, hr₀_sub, hr₀_ev⟩
    obtain ⟨r, ⟨hr_pos, hr_lt⟩, hlow⟩ := hevent_area_lower i hzi r₀ hr₀
    refine ⟨r, hr_pos, (Metric.closedBall_subset_ball hr_lt).trans hr₀_sub, ?_⟩
    filter_upwards [hr₀_ev, hlow] with k heq hlo
    have hpre : (S' k).position ⁻¹' Metric.ball z r ⊆ (S' k).position ⁻¹' Metric.ball z r₀ :=
      preimage_mono (Metric.ball_subset_ball hr_lt.le)
    have hsub : compSet i k ∩ (S' k).position ⁻¹' Metric.ball z r ⊆
        compSet i k ∩ compSet j k ∩ (S' k).position ⁻¹' Metric.ball z r := by
      rintro x ⟨hxi, hxr⟩
      have hmem_j : x ∈ compSet j k ∩ (S' k).position ⁻¹' Metric.ball z r₀ :=
        heq ▸ (⟨hxi, hpre hxr⟩ : x ∈ compSet i k ∩ (S' k).position ⁻¹' Metric.ball z r₀)
      have hxj : x ∈ compSet j k := hmem_j.1
      exact ⟨⟨hxi, hxj⟩, hxr⟩
    exact hlo.trans (measure_mono hsub)
  -- `smooth_graph_at`: every chart sheet carries `HasUnitSmoothShrinkerGraphAt` on `D i ∩ U i`.
  have hsmooth_at : ∀ i, ∀ z ∈ A.D i ∩ A.U i,
      HasUnitSmoothShrinkerGraphAt (sheetVarifold i) (A.U i) z := by
    rintro ⟨ib, j, a⟩ z ⟨hzS, hzC⟩
    have hball_eq : (patch ⟨ib, j, a⟩).ball = Bdata ib := rfl
    have hz_b : z ∈ Metric.ball (Bdata ib).center (Bdata ib).radius :=
      (patch ⟨ib, j, a⟩).U_subset_ball
        ((patch ⟨ib, j, a⟩).closedCore_subset_U (Metric.ball_subset_closedBall hzC))
    obtain ⟨U, p, V, G, K, hchart, hzU, hU_sub, hK, hlip, hw, hsm, hsh, htan, hmass, hmark⟩ :=
      (Bdata ib).smooth_at j z ⟨by rwa [← hD_eq ⟨ib, j, a⟩], hz_b⟩
    -- Restrict to `U' := U ∩ A.U ⟨ib, j, a⟩`!
    let U' := U ∩ A.U ⟨ib, j, a⟩
    have hU'_open : IsOpen U' := hchart.1.inter Metric.isOpen_ball
    have hchart' := hchart.restrict_open hU'_open inter_subset_left
    refine ⟨U', p, V ∩ G ⁻¹' U', G, K, hchart', ⟨hzU.1, hzU.2, hzC⟩, inter_subset_right, hK,
      fun b₁ hb₁ b₂ hb₂ ↦ hlip b₁ hb₁.1 b₂ hb₂.1,
      ?_, hsm.mono inter_subset_left, fun b hb ↦ hsh b hb.1,
      fun b hb Q ↦ htan b hb.1 Q, ?_, ?_⟩
    · -- `IsWeakShrinkerChartOn (V ∩ G ⁻¹' U') G`
      have hV'_open : IsOpen (V ∩ G ⁻¹' U') :=
        hsm.continuousOn.isOpen_inter_preimage hchart.2.1 hU'_open
      intro φ hφ_sm hφ_cp hφ_sub
      have ⟨h1, h2, h3⟩ := hw φ hφ_sm hφ_cp (hφ_sub.trans inter_subset_left)
      have hdens_eq : (volume.withDensity (coareaAreaDensity G (V ∩ G ⁻¹' U'))).restrict (V ∩ G ⁻¹' U') =
          (volume.withDensity (coareaAreaDensity G V)).restrict (V ∩ G ⁻¹' U') := by
        refine Measure.ext fun S hS ↦ ?_
        rw [Measure.restrict_apply hS, Measure.restrict_apply hS,
          withDensity_apply _ (hS.inter hV'_open.measurableSet),
          withDensity_apply _ (hS.inter hV'_open.measurableSet)]
        exact setLIntegral_congr_fun (hS.inter hV'_open.measurableSet) fun a ha ↦ by
          simp only [coareaAreaDensity, indicator_of_mem ha.2, indicator_of_mem ha.2.1]
      have hsupp_div : ∀ a, a ∉ V ∩ G ⁻¹' U' → chartTangentDivergence G frame φ a = 0 := by
        intro a ha
        have : a ∉ tsupport φ := fun h ↦ ha (hφ_sub h)
        have hfe : fderiv ℝ φ a = 0 := by
          have h0 : φ =ᶠ[𝓝 a] 0 := notMem_tsupport_iff_eventuallyEq.mp this
          simpa using h0.fderiv_eq
        simp [chartTangentDivergence, hfe]
      have hsupp_nrm : ∀ a, a ∉ V ∩ G ⁻¹' U' →
          ⟪chartNormalPosition G frame 0 a, φ a⟫_ℝ = 0 := fun a ha ↦ by
        simp [image_eq_zero_of_notMem_tsupport (fun h ↦ ha (hφ_sub h))]
      have h1' : Integrable (chartTangentDivergence G frame φ)
          (volume.withDensity (coareaAreaDensity G (V ∩ G ⁻¹' U'))) := by
        rw [← integrableOn_univ, ← union_compl_self (V ∩ G ⁻¹' U'), integrableOn_union]
        refine ⟨?_, (integrableOn_zero.congr_fun (fun a ha ↦ (hsupp_div a ha).symm)
          hV'_open.isClosed_compl.measurableSet)⟩
        change Integrable _ ((volume.withDensity (coareaAreaDensity G (V ∩ G ⁻¹' U'))).restrict _)
        rw [hdens_eq]
        exact h1.integrableOn
      have h2' : Integrable (fun z ↦ ⟪chartNormalPosition G frame 0 z, φ z⟫_ℝ)
          (volume.withDensity (coareaAreaDensity G (V ∩ G ⁻¹' U'))) := by
        rw [← integrableOn_univ, ← union_compl_self (V ∩ G ⁻¹' U'), integrableOn_union]
        refine ⟨?_, (integrableOn_zero.congr_fun (fun a ha ↦ (hsupp_nrm a ha).symm)
          hV'_open.isClosed_compl.measurableSet)⟩
        change Integrable _ ((volume.withDensity (coareaAreaDensity G (V ∩ G ⁻¹' U'))).restrict _)
        rw [hdens_eq]
        exact h2.integrableOn
      refine ⟨h1', h2', ?_⟩
      have hi1 : ∫ z, chartTangentDivergence G frame φ z ∂volume.withDensity (coareaAreaDensity G (V ∩ G ⁻¹' U')) =
          ∫ z, chartTangentDivergence G frame φ z ∂volume.withDensity (coareaAreaDensity G V) := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_div,
            ← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume.withDensity (coareaAreaDensity G V)) hsupp_div]
        exact congrArg (fun m ↦ ∫ z, chartTangentDivergence G frame φ z ∂m) hdens_eq
      have hi2 : ∫ z, ⟪chartNormalPosition G frame 0 z, φ z⟫_ℝ ∂volume.withDensity (coareaAreaDensity G (V ∩ G ⁻¹' U')) =
          ∫ z, ⟪chartNormalPosition G frame 0 z, φ z⟫_ℝ ∂volume.withDensity (coareaAreaDensity G V) := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_nrm,
            ← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume.withDensity (coareaAreaDensity G V)) hsupp_nrm]
        exact congrArg (fun m ↦ ∫ z, ⟪chartNormalPosition G frame 0 z, φ z⟫_ℝ ∂m) hdens_eq
      rw [hi1, hi2]; exact h3
    · -- `mass` restriction
      have hV'_open : IsOpen (V ∩ G ⁻¹' U') :=
        hsm.continuousOn.isOpen_inter_preimage hchart.2.1 hU'_open
      have hres := congrArg (fun m : Measure E ↦ m.restrict U') hmass
      rw [Measure.restrict_restrict hU'_open.measurableSet,
        inter_eq_self_of_subset_left inter_subset_left] at hres
      rw [hres]
      let G_ext : Plane → E := V.piecewise G (fun _ ↦ 0)
      have hG_ext_meas : Measurable G_ext :=
        hsm.continuousOn.measurable_piecewise continuousOn_const hchart.2.1.measurableSet
      have hmap_eq : ∀ {W : Set Plane}, IsOpen W → W ⊆ V →
          ((volume.withDensity (coareaAreaDensity G W)).restrict W).map G =
          ((volume.withDensity (coareaAreaDensity G W)).restrict W).map G_ext := fun hW hWV ↦
        Measure.map_congr (ae_restrict_of_forall_mem hW.measurableSet fun a ha ↦
          (Set.piecewise_eq_of_mem (s := V) G (fun _ ↦ 0) (hWV ha)).symm)
      rw [hmap_eq hchart.2.1 Subset.rfl, hmap_eq hV'_open inter_subset_left,
        Measure.restrict_map hG_ext_meas hU'_open.measurableSet,
        Measure.restrict_restrict (hG_ext_meas hU'_open.measurableSet)]
      refine congrArg (Measure.map G_ext) (Measure.ext fun S hS ↦ ?_)
      have hset_eq : S ∩ (G_ext ⁻¹' U' ∩ V) = S ∩ (V ∩ G ⁻¹' U') := by
        ext a; simp only [mem_inter_iff, mem_preimage]
        constructor
        · rintro ⟨haS, haU, haV⟩; exact ⟨haS, haV, by simpa [G_ext, haV] using haU⟩
        · rintro ⟨haS, haV, haU⟩; exact ⟨haS, by simpa [G_ext, haV] using haU, haV⟩
      rw [Measure.restrict_apply hS, Measure.restrict_apply hS,
        show S ∩ (G_ext ⁻¹' U' ∩ V) = S ∩ (V ∩ G ⁻¹' U') from hset_eq,
        withDensity_apply _ (hS.inter hV'_open.measurableSet),
        withDensity_apply _ (hS.inter hV'_open.measurableSet)]
      exact setLIntegral_congr_fun (hS.inter hV'_open.measurableSet) fun a ha ↦ by
        simp only [coareaAreaDensity, indicator_of_mem ha.2.1, indicator_of_mem ha.2]
    · -- `marked` restriction
      have hV'_open : IsOpen (V ∩ G ⁻¹' U') :=
        hsm.continuousOn.isOpen_inter_preimage hchart.2.1 hU'_open
      have hres := congrArg (fun m : Measure (SurfaceVarifoldPoint E) ↦ m.restrict (Prod.fst ⁻¹' U')) hmark
      rw [Measure.restrict_restrict (continuous_fst.measurable hU'_open.measurableSet),
        ← preimage_inter, inter_eq_self_of_subset_left inter_subset_left] at hres
      rw [hres]
      have hm_meas : Measurable hchart.marked := hchart.continuous_marked.measurable
      have hm'_meas : Measurable hchart'.marked := hchart'.continuous_marked.measurable
      rw [Measure.restrict_map hm_meas (continuous_fst.measurable hU'_open.measurableSet)]
      refine Measure.ext fun S hS ↦ ?_
      rw [Measure.map_apply hm_meas hS, Measure.map_apply hm'_meas hS,
        Measure.restrict_apply (hm_meas hS),
        Measure.comap_apply _ Subtype.val_injective
          (fun _ ht ↦ (MeasurableEmbedding.subtype_coe hchart.2.1.measurableSet).measurableSet_image.mpr ht)
          _ ((hm_meas hS).inter (hm_meas (continuous_fst.measurable hU'_open.measurableSet))),
        Measure.comap_apply _ Subtype.val_injective
          (fun _ ht ↦ (MeasurableEmbedding.subtype_coe hV'_open.measurableSet).measurableSet_image.mpr ht)
          _ (hm'_meas hS)]
      have hsub_eq : Subtype.val '' (hchart.marked ⁻¹' S ∩ hchart.marked ⁻¹' (Prod.fst ⁻¹' U')) =
          Subtype.val '' (hchart'.marked ⁻¹' S) := by
        ext a; constructor
        · rintro ⟨⟨a', ha'V⟩, ⟨ha'S, ha'U⟩, rfl⟩
          have ha'V' : a' ∈ V ∩ G ⁻¹' U' := ⟨ha'V, ha'U⟩
          exact ⟨⟨a', ha'V'⟩, ha'S, rfl⟩
        · rintro ⟨⟨a', ha'V'⟩, ha'S, rfl⟩
          exact ⟨⟨a', ha'V'.1⟩, ⟨ha'S, ha'V'.2⟩, rfl⟩
      rw [hsub_eq]
      have hsub_in : Subtype.val '' (hchart'.marked ⁻¹' S) ⊆ V ∩ G ⁻¹' U' := by
        rintro a ⟨⟨a', ha'V'⟩, _, rfl⟩; exact ha'V'
      have hmeas_img : MeasurableSet (Subtype.val '' (hchart'.marked ⁻¹' S)) :=
        (MeasurableEmbedding.subtype_coe hV'_open.measurableSet).measurableSet_image.mpr (hm'_meas hS)
      rw [withDensity_apply _ hmeas_img, withDensity_apply _ hmeas_img]
      exact setLIntegral_congr_fun hmeas_img fun a ha ↦ by
        simp only [coareaAreaDensity, indicator_of_mem (hsub_in ha).1, indicator_of_mem (hsub_in ha)]
  have hev_emb : ∀ i : A.ι, ∃ R_i > 0, ∀ᶠ k in atTop,
      IsClosed (compSet i k) ∧
      IsOpen (compSet i k ∩ (S' k).position ⁻¹' A.U i) ∧
      Topology.IsClosedEmbedding ((compSet i k).domRestrict (S' k).position) ∧
      ∀ z ∈ A.U i, ∀ r ∈ Ioc (0 : ℝ) R_i,
        (S' k).area.real (compSet i k ∩ (S' k).position ⁻¹' Metric.ball z r) <
          Real.pi * (1 + 1 / 8) * r ^ 2 := by
    rintro ⟨ib, j, a⟩
    have hK_core : IsCompact (Metric.closedBall (patch ⟨ib, j, a⟩).coreCenter (patch ⟨ib, j, a⟩).coreRadius) :=
      isCompact_closedBall _ _
    have hsub_core : Metric.closedBall (patch ⟨ib, j, a⟩).coreCenter (patch ⟨ib, j, a⟩).coreRadius ⊆
        Metric.ball (seedData ib).center (s_b ib) :=
      (patch ⟨ib, j, a⟩).closedCore_subset_U.trans (patch ⟨ib, j, a⟩).U_subset_ball
    obtain ⟨u_r, hu_lt, hu_sub⟩ := compact_in_limit_ball hK_core hsub_core
    have hsb_pos : 0 < s_b ib := lt_of_lt_of_le (seedData ib).aScale_pos (hs_b ib).1
    refine ⟨s_b ib / 2, half_pos hsb_pos, ?_⟩
    have ht_ev1 : ∀ᶠ m in atTop, max u_r (s_b ib / 2) < t₀_b ib m :=
      (ht₀_b ib).eventually (lt_mem_nhds (max_lt hu_lt (half_lt_self hsb_pos)))
    have hsub_tend : Tendsto (fun k ↦ σ k - tail_b ib) atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      refine ⟨b + tail_b ib, fun k hk ↦ ?_⟩
      have h1 : b + tail_b ib ≤ σ k := hk.trans (hσ_mono.id_le k)
      omega
    filter_upwards [Filter.eventually_ge_atTop (tail_b ib), hsub_tend.eventually ht_ev1] with k hk htk
    have hσk : tail_b ib ≤ σ k := hk.trans (hσ_mono.id_le k)
    have hcomp_eq : compSet ⟨ib, j, a⟩ k = A₀_b ib (σ k - tail_b ib) j := by
      simp [compSet, compSet₀, hσk]
    have hS'_eq : S' k = S (diag₀ (tail_b ib + (σ k - tail_b ib))) := by
      simp [S', diag, Nat.add_sub_cancel' hσk]
    have hlab_k := hlab₀_b ib (σ k - tail_b ib)
    have hemb_k := hemb₀_b ib (σ k - tail_b ib) j
    have hAU_sub : A.U ⟨ib, j, a⟩ ⊆ Metric.ball (seedData ib).center (t₀_b ib (σ k - tail_b ib)) := by
      change (patch ⟨ib, j, a⟩).coreBall ⊆ _
      exact Metric.ball_subset_closedBall.trans
        (hu_sub.trans (Metric.ball_subset_ball ((le_max_left _ _).trans htk.le)))
    rw [hcomp_eq, hS'_eq]
    refine ⟨hlab_k.closed_part j, ?_, hemb_k.1, ?_⟩
    · have hopen_ball := hlab_k.open_part j
      have hinter : A₀_b ib (σ k - tail_b ib) j ∩
          (S (diag₀ (tail_b ib + (σ k - tail_b ib)))).position ⁻¹' A.U ⟨ib, j, a⟩ =
          (A₀_b ib (σ k - tail_b ib) j ∩
            (S (diag₀ (tail_b ib + (σ k - tail_b ib)))).position ⁻¹'
              Metric.ball (seedData ib).center (t₀_b ib (σ k - tail_b ib))) ∩
          (S (diag₀ (tail_b ib + (σ k - tail_b ib)))).position ⁻¹' A.U ⟨ib, j, a⟩ := by
        ext x
        simp only [mem_inter_iff, mem_preimage]
        exact ⟨fun ⟨hx1, hx2⟩ ↦ ⟨⟨hx1, hAU_sub hx2⟩, hx2⟩, fun ⟨⟨hx1, _⟩, hx2⟩ ↦ ⟨hx1, hx2⟩⟩
      rw [hinter]
      exact hopen_ball.inter ((A.isOpen_U ⟨ib, j, a⟩).preimage
        (S (diag₀ (tail_b ib + (σ k - tail_b ib)))).proper.continuous)
    · intro z hzU r hr
      exact hemb_k.2 z (Metric.ball_subset_closedBall (hAU_sub hzU)) r
        ⟨hr.1, hr.2.trans ((le_max_right _ _).trans htk.le)⟩
  exact ⟨{
    diag := diag
    strictMono_diag := hdiag_mono
    atlas := A
    range_eq := hrange
    fiber_finite := hfiber_fin
    fiber_mult := hmult
    isCompact_preimage := hproper
    compSet := compSet
    tailIdx := tailIdx
    sheetVarifold := sheetVarifold
    D_eq_support := hD_eq
    tendsto_compSet := htend_comp
    O_iff_local_eq := fun _ _ _ ↦ Iff.rfl
    O_imp_area_lower := hO_area
    smooth_graph_at := hsmooth_at
    eventually_embedded_compSet := hev_emb
    O_compl_eventually_disjoint := fun i j z hz hz_not ↦ by
      have hz_diff := hmem_diff i hz.1
      obtain ⟨m_z, a_z, r_z, L_z, _, _, ha_z, hcb_U, _, _, hsingle⟩ :=
        hlocal_cut z hz_diff ((patch i).coreBall ∩ (patch j).coreBall)
          (Metric.isOpen_ball.inter Metric.isOpen_ball) ⟨hz.1.2, hz.2.2⟩
      have hev_i := hsingle i hz.1 (hcb_U.trans inter_subset_left)
      have hev_j := hsingle j hz.2 (hcb_U.trans inter_subset_right)
      obtain ⟨B_set, hB_mem, hzB, hB_sub⟩ :=
        hbasis_is.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self ha_z))
      obtain ⟨r_B, hr_B_pos, hr_B_sub⟩ :=
        Metric.isOpen_iff.mp (hbasis_is.isOpen hB_mem) z hzB
      have hev_ne : ∀ᶠ k in atTop,
          compSet i k ∩ (S' k).position ⁻¹' B_set ≠
          compSet j k ∩ (S' k).position ⁻¹' B_set := by
        rcases hbasis_dich i j ⟨B_set, hB_mem⟩ with hev_eq | hev_ne
        · exfalso
          refine hz_not ⟨hz, r_B, hr_B_pos, ?_, ?_⟩
          · exact hr_B_sub.trans (hB_sub.trans
              ((Metric.ball_subset_closedBall.trans
                (Metric.closedBall_subset_closedBall (by linarith))).trans hcb_U))
          · filter_upwards [hev_eq] with k hk
            have hpre : (S' k).position ⁻¹' Metric.ball z r_B ⊆ (S' k).position ⁻¹' B_set :=
              preimage_mono hr_B_sub
            have := congrArg (· ∩ (S' k).position ⁻¹' Metric.ball z r_B) hk
            simpa only [inter_assoc, inter_eq_self_of_subset_right hpre] using this
        · exact hev_ne
      refine ⟨a_z, ha_z, ?_⟩
      filter_upwards [hev_ne, hev_i, hev_j] with k hne hi hj
      obtain ⟨li, hli, _⟩ := hi
      obtain ⟨lj, hlj, _⟩ := hj
      have hl_ne : li ≠ lj := by
        intro heq
        have hball_eq : compSet i k ∩ (S' k).position ⁻¹' Metric.ball z a_z =
            compSet j k ∩ (S' k).position ⁻¹' Metric.ball z a_z := by
          rw [hli.2.2, hlj.2.2, heq]
        have hpre : (S' k).position ⁻¹' B_set ⊆ (S' k).position ⁻¹' Metric.ball z a_z :=
          preimage_mono hB_sub
        have := congrArg (· ∩ (S' k).position ⁻¹' B_set) hball_eq
        simp only [inter_assoc, inter_eq_self_of_subset_right hpre] at this
        exact hne this
      have hdisj : Disjoint (L_z k li) (L_z k lj) :=
        ((hli.2.1 lj hl_ne.symm).mono_right hli.1).symm
      ext x
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      intro hxi hxb
      obtain ⟨hxi, hxj⟩ := hxi
      have hmem_i : x ∈ L_z k li ∩ (S' k).position ⁻¹' Metric.ball z a_z :=
        hli.2.2 ▸ (⟨hxi, hxb⟩ : x ∈ compSet i k ∩ (S' k).position ⁻¹' Metric.ball z a_z)
      have hmem_j : x ∈ L_z k lj ∩ (S' k).position ⁻¹' Metric.ball z a_z :=
        hlj.2.2 ▸ (⟨hxj, hxb⟩ : x ∈ compSet j k ∩ (S' k).position ⁻¹' Metric.ball z a_z)
      exact Set.disjoint_left.mp hdisj hmem_i.1 hmem_j.1
  }⟩

end AtlasResult

end LeanGeometry.Ilmanen1995
