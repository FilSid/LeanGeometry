module

public import LeanGeometry.Ilmanen1995.EmbeddedEndAnnuliClosure5
public import LeanGeometry.Ilmanen1995.BlowupAtlasEndClosure4
import all LeanGeometry.Ilmanen1995.EmbeddedEndAnnuliClosure5
import all LeanGeometry.Ilmanen1995.AffineHeightMeanValue
import all LeanGeometry.Ilmanen1995.LocalWeakShrinkerGraphs
import all LeanGeometry.Ilmanen1995.LabeledMaterialCuts
import all LeanGeometry.Ilmanen1995.ComponentAreaBalance
import all LeanGeometry.Ilmanen1995.EmbeddedMaterialPart
import all LeanGeometry.Ilmanen1995.UnitComponentLimits
import all LeanGeometry.Ilmanen1995.MaterialGaussTrace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Unconditional Theorem 2 Finalizer (Ilmanen 1995, Part 6)

Builds the modular complete closure chain toward unconditional Theorem 2
(`unconditional_hasEmbeddedPuncturedDecomposition` and
`unconditional_embedded_blowup_smooth_everywhere`) in `dim E = 3`:
1. `exists_unit_normal_of_plane_3d`: unit normal extraction for 2-planes in `ℝ³`.
2. `operator_tilt_le_of_height_estimate`: converts `SurfaceHeight.Disk` flatness
   into a quantitative projection-operator tilt bound `256 * b * ‖x‖`.
3. `exists_macro_component_limits_of_density`: chains
   `eventually_exists_covering_cut_of_macro_density` → `label_cut` →
   `IsComponentLabeling.exists_joint_limit` to decompose any macroscopic limit
   varifold with ball mass `m * π * s²` and vanishing curvature energy into `m`
   vague component limits `V : Fin m → Measure (SurfaceVarifoldPoint E)` with
   `(∑ j, V j) + R = W` and `R (Prod.fst ⁻¹' ball p s) = 0`.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set Topology ProperImmersedSurfaceSlice
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

section PlaneAndTiltHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- In a 3-dimensional real inner product space, every 2-plane `L` admits a
unit normal vector `ν ∈ Lᗮ` with `‖ν‖ = 1`. -/
public theorem exists_unit_normal_of_plane_3d
    (hdim : Module.finrank ℝ E = 3)
    {L : Submodule ℝ E} (hL : Module.finrank ℝ L = 2) :
    ∃ ν : E, ν ∈ Lᗮ ∧ ‖ν‖ = 1 := by
  have horth_dim : Module.finrank ℝ Lᗮ = 1 := by
    have := L.finrank_add_finrank_orthogonal; omega
  have hnt : Lᗮ ≠ ⊥ := by
    intro hb0; rw [hb0, finrank_bot] at horth_dim; omega
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnt
  have hnp : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  refine ⟨‖w‖⁻¹ • w, Submodule.smul_mem _ _ hw_mem, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnp.le), inv_mul_cancel₀ hnp.ne']

variable [MeasurableSpace E] [BorelSpace E]

/-- Convert a local `SurfaceHeight.Disk` on a weak static shrinker into a
quantitative projection-operator tilt bound `‖Q_y.val x - P_v.val x‖ ≤ 256 * b * ‖x‖`
via `normal_tilt_le_of_height_estimate` and `operator_tilt_le_of_normal_tilt`. -/
private theorem operator_tilt_le_of_height_estimate
    (hdim : Module.finrank ℝ E = 3)
    {V : Measure (SurfaceVarifoldPoint E)} {U₀ : Set E}
    (h : IsWeakStaticSurfaceShrinkerOn V U₀)
    {c δ H r s b : ℝ} {y : E}
    (h0 : SurfaceHeight.Disk V c δ H y r) (hSub : closedBall y r ⊆ U₀)
    (hw : ∀ z ∈ (surfaceVarifoldMass V).support, z ∈ ball y r →
      SurfaceHeight.Disk V c δ H z r)
    (hs : 0 < s) (hs' : s ≤ 1 / 8192) (hδ : δ ≤ s ^ 3 / 32)
    (hb : 0 < b) (hb' : b ≤ 1 / 256) (hdr : H * r ≤ s ^ 3 * b / 32)
    {P_v Q_y : SurfacePlane E} {L_v L_y : Submodule ℝ E}
    (hL_v : Module.finrank ℝ L_v = 2) (hL_y : Module.finrank ℝ L_y = 2)
    (hP_v : L_v.starProjection = P_v.val) (hQ_y : L_y.starProjection = Q_y.val)
    {v : E} (hv_orth : v ∈ L_vᗮ) (hv_norm : ‖v‖ = 1)
    (ha : ∀ x ∈ (surfaceVarifoldMass V).support, x ∈ ball y r →
      |⟪v, x - y⟫_ℝ| ≤ b * r)
    (hcone : ∀ u ∈ L_y, ∃ (x : ℕ → E) (t : ℕ → ℝ),
      (∀ n, x n ∈ (surfaceVarifoldMass V).support) ∧ (∀ n, 0 < t n) ∧
      Tendsto t atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (t n)⁻¹ • (x n - y)) atTop (𝓝 u)) :
    ∀ x : E, ‖Q_y.val x - P_v.val x‖ ≤ 256 * b * ‖x‖ := by
  obtain ⟨ν_y, hνy_orth, hνy_norm⟩ := exists_unit_normal_of_plane_3d hdim hL_y
  obtain ⟨sgn, hsgn, hd⟩ := normal_tilt_le_of_height_estimate hdim h h0 hSub hw
    hs hs' hδ hb hb' hdr hv_norm ha hL_y hνy_orth hνy_norm hcone
  intro x
  have h2 := operator_tilt_le_of_normal_tilt hdim hL_v hL_y hP_v hQ_y
    hv_orth hv_norm hνy_orth hνy_norm hsgn hd x
  linarith

end PlaneAndTiltHelpers

section MacroComponentLimits

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- **Macroscopic component limit extraction**:
Given a sequence of smooth slices `X_i` converging vaguely to `W`, vanishing
curvature energy on `closedBall p (2 * a)`, and macroscopic ball mass
`m * π * s²` on `ball p s` (`s ∈ (0, 4 * a)`), extract a strict subsequence of
`m`-component material labelings with radii `t_i → s ∈ [a, 2 * a]` and joint
vague component limits `V : Fin m → Measure (SurfaceVarifoldPoint E)` satisfying
`(∑ j, V j) + R = W` and `R (Prod.fst ⁻¹' ball p s) = 0`. -/
private theorem exists_macro_component_limits_of_density
    {X : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} [W.Regular]
    {p : E} {a : ℝ} {m : ℕ}
    (ha : 0 < a) (hm : 0 < m)
    (hSmooth : ∀ i, ContMDiff IP 𝓘(ℝ, E) ∞ (X i).position)
    (hV : VagueMeasureTendsto (fun i ↦ (X i).varifold) atTop W)
    (hCurv : Tendsto (fun i ↦ (X i).curvatureEnergyMeasure (closedBall p (2 * a))) atTop (𝓝 0))
    (hMass : ∀ s ∈ Ioo (0 : ℝ) (4 * a),
      surfaceVarifoldMass W (ball p s) = ENNReal.ofReal ((m : ℝ) * Real.pi * s ^ 2)) :
    ∃ (s : ℝ) (_ : s ∈ Icc a (2 * a))
      (φ : ℕ → ℕ) (t : ℕ → ℝ) (A : ℕ → Fin m → Set M)
      (V : Fin m → Measure (SurfaceVarifoldPoint E)) (R : Measure (SurfaceVarifoldPoint E)),
      StrictMono φ ∧ Tendsto t atTop (𝓝 s) ∧
      (∀ i, (X (φ i)).IsComponentLabeling p a (t i) m (A i)) ∧
      (∀ j, (V j).Regular) ∧ R.Regular ∧
      (∀ j, VagueMeasureTendsto (fun i ↦ (X (φ i)).partVarifold (A i j)) atTop (V j)) ∧
      (∑ j, V j) + R = W ∧ R (Prod.fst ⁻¹' ball p s) = 0 := by
  have hcut := eventually_exists_covering_cut_of_macro_density ha hm hSmooth hV hCurv hMass
  obtain ⟨N, hN⟩ := hcut.exists_forall_of_atTop
  let g : ℕ → ℕ := fun i ↦ N + i
  have hg : StrictMono g := fun _ _ hi ↦ Nat.add_lt_add_left hi N
  choose t₀ ht₀ using fun i ↦ hN (g i) (Nat.le_add_right N i)
  choose A₀ hA₀ using fun i ↦ label_cut (ht₀ i)
  have ht_Icc : ∀ i, t₀ i ∈ Icc a (2 * a) := fun i ↦ by
    have hmem := (ht₀ i).1
    exact ⟨hmem.1.le, by linarith [hmem.2]⟩
  obtain ⟨s, hs, τ, hτ, hτs⟩ := (isCompact_Icc (a := a) (b := 2 * a)).tendsto_subseq ht_Icc
  obtain ⟨χ, V, R, hχ, hVr, hRr, hcomp, hsum, hR0⟩ :=
    IsComponentLabeling.exists_joint_limit (X := X ∘ (g ∘ τ)) (t := t₀ ∘ τ) (A := A₀ ∘ τ)
      (fun i ↦ hA₀ (τ i)) hτs (hV.comp (hg.comp hτ).tendsto_atTop)
  let ψ : ℕ → ℕ := τ ∘ χ
  have hψ : StrictMono ψ := hτ.comp hχ
  refine ⟨s, hs, g ∘ ψ, t₀ ∘ ψ, A₀ ∘ ψ, V, R, hg.comp hψ,
    hτs.comp hχ.tendsto_atTop, fun i ↦ hA₀ (ψ i), hVr, hRr, hcomp, hsum, hR0⟩

end MacroComponentLimits

section AtlasAndRadialHelpers

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- If the Gaussian density satisfies `θ z = 1` on `(ν (-1)).support \ Q`, then
the glued shrinker atlas immersion `D.atlas.immersion` is globally injective. -/
public theorem atlas_immersion_injective_of_theta_one
    {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (hθ1 : ∀ z ∈ (ν (-1)).support \ Q, θ z = 1) :
    Injective D.atlas.immersion := by
  intro y₁ y₂ heq
  let z : E := D.atlas.immersion y₁
  have hz_range : z ∈ range D.atlas.immersion := ⟨y₁, rfl⟩
  rw [D.range_eq] at hz_range
  have hcard_q : Nat.card (Quotient (D.atlas.fiberSetoid z)) = 1 := by
    have hreal : (Nat.card (Quotient (D.atlas.fiberSetoid z)) : ℝ) = 1 := by
      rw [D.fiber_mult z hz_range, hθ1 z hz_range]
    exact_mod_cast hreal
  have hcard_f : Nat.card ↥(D.atlas.immersion ⁻¹' {z}) = 1 := by
    rw [Nat.card_congr (D.atlas.fiberEquiv z), hcard_q]
  have hsub : Subsingleton ↥(D.atlas.immersion ⁻¹' {z}) :=
    Nat.card_eq_one_iff_exists.mp hcard_f |>.elim fun x hx ↦
      ⟨fun a b ↦ (hx a).trans (hx b).symm⟩
  have h1 : y₁ ∈ D.atlas.immersion ⁻¹' {z} := rfl
  have h2 : y₂ ∈ D.atlas.immersion ⁻¹' {z} := heq.symm
  exact congrArg Subtype.val (hsub.elim ⟨y₁, h1⟩ ⟨y₂, h2⟩)

omit [BorelSpace E] in
/-- **Multiplicity-one regular-point contradiction**: if `θ z_* = 1` at a point
`z_* ∈ ball p c` where `HasLocalUnitComponents W θ p c L`, then `z_*` cannot lie
in the support of two distinct component limits `L l₁` and `L l₂`. -/
public theorem eq_of_mem_two_local_unit_components_theta_one
    {W : Measure (SurfaceVarifoldPoint E)} {θ : E → ℝ} {p z : E} {c : ℝ} {m : ℕ}
    {L : Fin m → Measure (SurfaceVarifoldPoint E)}
    (hL : HasLocalUnitComponents W θ p c L)
    (hz : z ∈ ball p c) (hθ1 : θ z = 1)
    {l₁ l₂ : Fin m}
    (h1 : z ∈ (surfaceVarifoldMass (L l₁)).support)
    (h2 : z ∈ (surfaceVarifoldMass (L l₂)).support) :
    l₁ = l₂ := by
  have hzW : z ∈ (surfaceVarifoldMass W).support := (hL.2.2.2 z hz).1.mpr ⟨l₁, h1⟩
  have hcard_eq : Nat.card {j : Fin m // z ∈ (surfaceVarifoldMass (L j)).support} = 1 := by
    have hr := (hL.2.2.2 z hz).2 hzW
    rw [hθ1] at hr
    exact_mod_cast hr.symm
  obtain ⟨x, hx⟩ := Nat.card_eq_one_iff_exists.mp hcard_eq
  have heq : (⟨l₁, h1⟩ : {j : Fin m // z ∈ (surfaceVarifoldMass (L j)).support}) = ⟨l₂, h2⟩ :=
    (hx ⟨l₁, h1⟩).trans (hx ⟨l₂, h2⟩).symm
  exact congrArg Subtype.val heq

/-- **Single-plane tangent reduction from absence of distinct intersecting planes**:
in `dim E = 3`, packages `exists_single_plane_of_no_distinct_inter` with
`exists_ball_mass_of_plane_sum_inter` so any candidate pair of distinct planes
`P₁ ≠ P₂` in a nonzero integral plane sum `C_W` produces a unit intersection
vector `x₀ ∈ L₁ ∩ L₂` and a macroscopic ball radius `a₀ ∈ (0, 1/16)` with exact
mass `m₀ * π * s²` (`m₀ ≥ 2`) on `ball x₀ s` (`s ∈ (0, 4 * a₀)`). -/
public theorem exists_single_plane_of_no_macro_intersection_3d
    (hdim : Module.finrank ℝ E = 3)
    {C_W : Measure (SurfaceVarifoldPoint E)} {θ₀ : ℝ}
    (hsum : IsIntegralPlaneSum C_W θ₀)
    (hne : C_W ≠ 0)
    (hno : ∀ (P₁ P₂ : SurfacePlane E) (L₁ L₂ : Submodule ℝ E) (x₀ : E),
      P₁ ≠ P₂ →
      Module.finrank ℝ L₁ = 2 → Module.finrank ℝ L₂ = 2 →
      L₁.starProjection = P₁.val → L₂.starProjection = P₂.val →
      x₀ ∈ L₁ → x₀ ∈ L₂ → ‖x₀‖ = 1 →
      (∃ x₁, (x₁, P₁) ∈ C_W.support) →
      (∃ x₂, (x₂, P₂) ∈ C_W.support) →
      (∃ (F : Finset (SurfacePlane E)) (n_Q : SurfacePlane E → ℕ) (m₀ : ℕ) (a₀ : ℝ),
        C_W = ∑ Q ∈ F, (n_Q Q : ℝ≥0∞) • Q.markedArea ∧
        P₁ ∈ F ∧ P₂ ∈ F ∧ 2 ≤ m₀ ∧ a₀ ∈ Ioo (0 : ℝ) (1 / 16) ∧
        ∀ s ∈ Ioo (0 : ℝ) (4 * a₀),
          surfaceVarifoldMass C_W (ball x₀ s) = ENNReal.ofReal ((m₀ : ℝ) * Real.pi * s ^ 2)) →
      False) :
    ∃ (P₀ : SurfacePlane E) (N₀ : ℕ),
      0 < N₀ ∧ C_W = (N₀ : ℝ≥0∞) • P₀.markedArea ∧ θ₀ = (N₀ : ℝ) := by
  classical
  refine exists_single_plane_of_no_distinct_inter hdim hsum hne ?_
  intro P₁ P₂ hPne L₁ L₂ hL₁ hL₂ hP₁ hP₂ x₀ hx₀₁ hx₀₂ hx₀_norm hsupp₁ hsupp₂
  obtain ⟨F, n_Q, hn_pos, hCW_eq, _⟩ := hsum
  have hmem_F : ∀ P : SurfacePlane E, (∃ x, (x, P) ∈ C_W.support) → P ∈ F := by
    intro P ⟨x, hx⟩
    by_contra hnot
    have hopen : IsOpen ((Set.univ : Set E) ×ˢ (Fᶜ : Set (SurfacePlane E))) :=
      isOpen_univ.prod (F.finite_toSet.isClosed.isOpen_compl)
    have hx_in : (x, P) ∈ (Set.univ : Set E) ×ˢ (Fᶜ : Set (SurfacePlane E)) := ⟨trivial, hnot⟩
    have hpos : 0 < C_W ((Set.univ : Set E) ×ˢ (Fᶜ : Set (SurfacePlane E))) :=
      (Measure.mem_support_iff_forall (x, P)).mp hx _ (hopen.mem_nhds hx_in)
    have hzero : C_W ((Set.univ : Set E) ×ˢ (Fᶜ : Set (SurfacePlane E))) = 0 := by
      rw [hCW_eq, sum_apply]
      refine Finset.sum_eq_zero fun Q hQ ↦ ?_
      have hf : Measurable (fun y : E ↦ (y, Q)) := measurable_id.prodMk measurable_const
      rw [smul_apply, smul_eq_mul, SurfacePlane.markedArea,
        Measure.map_apply hf hopen.measurableSet]
      have hemp : (fun y : E ↦ (y, Q)) ⁻¹' ((Set.univ : Set E) ×ˢ (Fᶜ : Set (SurfacePlane E))) = ∅ := by
        ext y; simp [hQ]
      rw [hemp, measure_empty, mul_zero]
    exact hpos.ne' hzero
  have hP₁F : P₁ ∈ F := hmem_F P₁ hsupp₁
  have hP₂F : P₂ ∈ F := hmem_F P₂ hsupp₂
  have hfix₁ : P₁.val x₀ = x₀ := by
    rw [← hP₁]; exact Submodule.starProjection_eq_self_iff.mpr hx₀₁
  have hfix₂ : P₂.val x₀ = x₀ := by
    rw [← hP₂]; exact Submodule.starProjection_eq_self_iff.mpr hx₀₂
  let F₀ := F.filter (fun Q ↦ Q.val x₀ = x₀)
  let m₀ := ∑ Q ∈ F₀, n_Q Q
  have hP₁F₀ : P₁ ∈ F₀ := Finset.mem_filter.mpr ⟨hP₁F, hfix₁⟩
  have hP₂F₀ : P₂ ∈ F₀ := Finset.mem_filter.mpr ⟨hP₂F, hfix₂⟩
  have hm₀_ge : 2 ≤ m₀ := by
    have hsub : ({P₁, P₂} : Finset (SurfacePlane E)) ⊆ F₀ := by
      intro Q hQ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
      rcases hQ with rfl | rfl <;> assumption
    have hle : ∑ Q ∈ ({P₁, P₂} : Finset (SurfacePlane E)), n_Q Q ≤ m₀ :=
      Finset.sum_le_sum_of_subset hsub
    rw [Finset.sum_pair hPne] at hle
    have h1 : 1 ≤ n_Q P₁ := (hn_pos P₁).mpr hP₁F
    have h2 : 1 ≤ n_Q P₂ := (hn_pos P₂).mpr hP₂F
    omega
  obtain ⟨a₀, ha₀, hball⟩ := exists_ball_mass_of_plane_sum_inter (F := F) (n_Q := n_Q) (x₀ := x₀)
  refine hno P₁ P₂ L₁ L₂ x₀ hPne hL₁ hL₂ hP₁ hP₂ hx₀₁ hx₀₂ hx₀_norm hsupp₁ hsupp₂
    ⟨F, n_Q, m₀, a₀, hCW_eq, hP₁F, hP₂F, hm₀_ge, ha₀, ?_⟩
  intro s hs
  rw [hCW_eq]
  exact hball s hs

/-- **Single-sheet collapse by connectedness of an intermediate punctured annulus**:
if a set `S_ann` is covered by pairwise-disjoint relatively open sets `G : Fin κ → Set E`
and a connected subset `A_mid ⊆ S_ann` intersects every `G j`, then `κ ≤ 1`. -/
public theorem card_le_one_of_connected_subset_meets_all
    {α : Type*} [TopologicalSpace α]
    {S_ann A_mid : Set α} {κ : ℕ} {G : Fin κ → Set α}
    (hA_conn : IsConnected A_mid)
    (hA_sub : A_mid ⊆ S_ann)
    (hcov : S_ann ⊆ ⋃ j, G j)
    (hG_open : ∀ j, IsOpen (G j))
    (hG_disj : Pairwise fun i j ↦ Disjoint (G i) (G j))
    (hG_meet : ∀ j, (A_mid ∩ G j).Nonempty) :
    κ ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have h0 : 0 < κ := by omega
  have h1 : 1 < κ := by omega
  let i₀ : Fin κ := ⟨0, h0⟩
  let i₁ : Fin κ := ⟨1, h1⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁]
  let U : Set α := G i₀
  let V : Set α := ⋃ j ∈ ({i₀}ᶜ : Set (Fin κ)), G j
  have hUo : IsOpen U := hG_open i₀
  have hVo : IsOpen V := isOpen_biUnion fun j _ ↦ hG_open j
  have hsub : A_mid ⊆ U ∪ V := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov (hA_sub hx))
    by_cases hji : j = i₀
    · exact Or.inl (by dsimp [U]; exact hji ▸ hj)
    · exact Or.inr (mem_biUnion (by simpa [mem_compl_iff, mem_singleton_iff] using hji) hj)
  have hAU : (A_mid ∩ U).Nonempty := hG_meet i₀
  have hAV : (A_mid ∩ V).Nonempty := by
    obtain ⟨x, hxA, hx1⟩ := hG_meet i₁
    exact ⟨x, hxA, mem_biUnion (by simp [hne.symm]) hx1⟩
  obtain ⟨x, _, hxU, hxV⟩ := hA_conn.isPreconnected U V hUo hVo hsub hAU hAV
  obtain ⟨j, hj_ne, hxG⟩ := mem_iUnion₂.mp hxV
  have hji : i₀ ≠ j := fun heq ↦ hj_ne (by simp [heq])
  exact Set.disjoint_left.mp (hG_disj hji) hxU hxG

/-- **Flat-plane radial non-degeneracy wrapper for `UnconditionalShrinkerAtlasData`**:
directly connects `radial_sq_mfderiv_ne_zero_of_flat_plane_and_tilt` to the
regularity condition `hreg_Q` required by `theorem1_punctureFilling_of_radialSq_regular`. -/
public theorem radial_sq_mfderiv_ne_zero_of_single_plane_tilt
    {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    {q : E} {y : D.atlas.manifold}
    {P_L T_y : SurfacePlane E} {η : ℝ}
    (hz : D.atlas.immersion y ≠ q)
    (hdist : ‖(D.atlas.immersion y - q) - P_L.val (D.atlas.immersion y - q)‖ ≤
      η * ‖D.atlas.immersion y - q‖)
    (htilt : ‖T_y.val - P_L.val‖ ≤ η)
    (hη : 2 * η < 1)
    (hT_range : ∀ w : E, T_y.val w ∈
      range (fderiv ℝ (D.atlas.G (D.atlas.chosenIdx y))
        (D.atlas.sheetChart (D.atlas.chosenIdx y) y))) :
    letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) (atlasRadialSq D.atlas q) y ≠ 0 :=
  radial_sq_mfderiv_ne_zero_of_flat_plane_and_tilt D.atlas hz hdist htilt hη hT_range

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Height-difference Lipschitz bound from an `η`-Lipschitz graph over `L`**:
if every point `z ∈ S` decomposes as `z = q + L.starProjection (z - q) + u(π z) • ν`
with `u` `η`-Lipschitz on `π '' S`, then
`|⟪z₁ - z₂, ν⟫_ℝ| ≤ η * ‖L.starProjection (z₁ - z₂)‖` for all `z₁, z₂ ∈ S`. -/
public theorem height_diff_le_of_lipschitz_graph
    (L : Submodule ℝ E) {ν : E} (hν_orth : ν ∈ Lᗮ) (hν_norm : ‖ν‖ = 1)
    {q : E} {S : Set E} {u : L → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hu_lip : LipschitzOnWith (Real.toNNReal η) u
      ((fun z : E ↦ (⟨L.starProjection (z - q), L.starProjection_apply_mem _⟩ : L)) '' S))
    (hgraph : ∀ z ∈ S,
      z = q + L.starProjection (z - q) +
        u ⟨L.starProjection (z - q), L.starProjection_apply_mem _⟩ • ν) :
    ∀ z₁ ∈ S, ∀ z₂ ∈ S,
      |⟪z₁ - z₂, ν⟫_ℝ| ≤ η * ‖L.starProjection (z₁ - z₂)‖ := by
  intro z₁ hz₁ z₂ hz₂
  let π : E → L := fun z ↦ ⟨L.starProjection (z - q), L.starProjection_apply_mem _⟩
  have hinner : ∀ z ∈ S, ⟪z - q, ν⟫_ℝ = u (π z) := by
    intro z hz
    have hdz := hgraph z hz
    have hsub : z - q = L.starProjection (z - q) + u (π z) • ν := by
      have := congrArg (fun w : E ↦ w - q) hdz
      simpa only [add_assoc, add_sub_cancel_left] using this
    rw [hsub, inner_add_left,
      (Submodule.mem_orthogonal L ν).mp hν_orth _ (L.starProjection_apply_mem _),
      zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq, hν_norm, one_pow, mul_one]
  have hsub_eq : z₁ - z₂ = (z₁ - q) - (z₂ - q) := by abel
  rw [hsub_eq, inner_sub_left, hinner z₁ hz₁, hinner z₂ hz₂]
  have hd := hu_lip.dist_le_mul (π z₁) ⟨z₁, hz₁, rfl⟩ (π z₂) ⟨z₂, hz₂, rfl⟩
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal η hη] at hd
  have hproj_eq : ‖π z₁ - π z₂‖ = ‖L.starProjection ((z₁ - q) - (z₂ - q))‖ := by
    change ‖((π z₁ - π z₂ : L) : E)‖ = ‖L.starProjection ((z₁ - q) - (z₂ - q))‖
    congr 1
    simp [π, map_sub]
  rwa [hproj_eq] at hd

end AtlasAndRadialHelpers

end LeanGeometry.Ilmanen1995
