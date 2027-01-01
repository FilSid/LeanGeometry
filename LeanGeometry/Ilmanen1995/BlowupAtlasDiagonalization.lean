module

public import LeanGeometry.Ilmanen1995.BlowupAtlasConstruction
public import LeanGeometry.Ilmanen1995.GaussianBlowupSelection
public import LeanGeometry.Ilmanen1995.RegularBranchedLocus
import Mathlib.Basic.Countable.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Diagonalization of slice subsequences and overlap indicators (Ilmanen 1995, Theorem 1, Step 3)

This module provides the unconditional subsequence-diagonalization infrastructure
for assembling a single common subsequence `S ∘ diag` across the countable locally
finite `SmoothComponentBall` cover from `BlowupAtlasConstruction.lean`:

1. `HasCurvatureConcentrationSet.comp_strictMono`,
   `HasSelectedGaussProjectionCovers.comp_strictMono`,
   `HasConvergingMaterialSlices.comp_strictMono`, and
   `HasGaussianBlowupSelection.comp_strictMono`: stability of the Step 2 selection
   predicates under arbitrary strictly monotone subsequences.
2. `HasEmbeddedComponentSequenceId`: variant of `HasEmbeddedComponentSequence`
   realized directly on the given sequence `S` (no extra inner subsequence `φ`).
3. `HasEmbeddedComponentSequenceId.of_common_tail`: if `S ∘ σ` has
   `HasEmbeddedComponentSequenceId` and `diag (n + i) = σ (u i)` for a strictly
   monotone `u : ℕ → ℕ`, then `fun i ↦ S (diag (n + i))` also has
   `HasEmbeddedComponentSequenceId` (and hence `S ∘ diag` has
   `HasEmbeddedComponentSequence`).
4. `exists_common_diagonal`: given a nested family of strictly monotone maps
   `σ : ℕ → ℕ → ℕ` with `σ (n + 1) = σ n ∘ τ n`, produces a single strictly
   monotone diagonal `diag : ℕ → ℕ` such that for every `n`, the tail
   `i ↦ diag (n + i)` factors through `σ n` via a strictly monotone map `u : ℕ → ℕ`.
5. `exists_eventually_constant_bool_subseq`: countable diagonalization making a
   family of boolean overlap indicators `f : ℕ → κ → Bool` eventually constant
   for every `k : κ` simultaneously along a single strictly monotone subsequence.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

section SubsequenceStability

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

omit [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M] [BorelSpace M] [BorelSpace E] in
/-- `HasCurvatureConcentrationSet` is preserved under any strictly monotone subsequence. -/
public theorem HasCurvatureConcentrationSet.comp_strictMono
    {S : ℕ → ProperImmersedSurfaceSlice M E} {Λ : Measure E} {N Q : Set E}
    {ε : ℝ} {B : ℝ → ℝ}
    (hQ : HasCurvatureConcentrationSet S Λ N Q ε B)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    HasCurvatureConcentrationSet (S ∘ σ) Λ N Q ε B := by
  refine ⟨hQ.1, hQ.2.1, hQ.2.2.1, hQ.2.2.2.1, hQ.2.2.2.2.1, hQ.2.2.2.2.2.1, ?_⟩
  intro R hR K hK hKsub
  obtain ⟨r, hr_pos, hr_le, b, hb_lt, hb_cond, hev⟩ := hQ.2.2.2.2.2.2 R hR K hK hKsub
  exact ⟨r, hr_pos, hr_le, b, hb_lt, hb_cond, hσ.tendsto_atTop.eventually hev⟩

omit [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M] [BorelSpace M] [BorelSpace E] in
/-- `HasSelectedGaussProjectionCovers` is preserved under any strictly monotone subsequence. -/
public theorem HasSelectedGaussProjectionCovers.comp_strictMono [Nonempty M]
    {S : ℕ → ProperImmersedSurfaceSlice M E} {Λ : Measure E} {Ω : ℝ}
    {x : E} {ε : ℝ≥0∞} {δ a b : ℝ}
    (hcov : HasSelectedGaussProjectionCovers S Λ Ω x ε δ a b)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    HasSelectedGaussProjectionCovers (S ∘ σ) Λ Ω x ε δ a b := by
  obtain ⟨N, e, horth, htilt, r, hr, c, hc_lt, hΛ_lt, hev⟩ := hcov
  exact ⟨N, e, horth, htilt, r, hr, c, hc_lt, hΛ_lt, hσ.tendsto_atTop.eventually hev⟩

omit [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M] [BorelSpace M] [BorelSpace E] in
/-- `HasConvergingMaterialSlices` is preserved under any strictly monotone subsequence. -/
public theorem HasConvergingMaterialSlices.comp_strictMono
    {F : ℝ × M → E} {μ : ℝ → Measure M} {y : E} {T : ℝ} {k t : ℕ → ℝ}
    {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {ν Λ : Measure E} {C : ℝ}
    (h : HasConvergingMaterialSlices F μ y T k t S W ν Λ C)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    HasConvergingMaterialSlices F μ y T (k ∘ σ) (t ∘ σ) (S ∘ σ) W ν Λ C := by
  obtain ⟨hk, hz, ht, hPhys, hV, hA, hΛ, hH, hD⟩ := h
  have hs := hσ.tendsto_atTop
  exact ⟨fun i ↦ hk (σ i), hz.comp hs, ht.comp hs, fun i ↦ hPhys (σ i),
    hV.comp hs, hA.comp hs, hΛ.comp hs,
    fun K hK ε hε ↦ hs.eventually (hH K hK ε hε),
    fun R hR ↦ (hD R hR).comp hs⟩

omit [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M] [BorelSpace M] [BorelSpace E] in
/-- `HasGaussianBlowupSelection` is preserved under any strictly monotone subsequence. -/
public theorem HasGaussianBlowupSelection.comp_strictMono [Nonempty M]
    {F : ℝ × M → E} {μ : ℝ → Measure M} {y : E} {T : ℝ} {k t : ℕ → ℝ}
    {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {ν Λ : Measure E} {C : ℝ} {B : ℝ → ℝ}
    (hsel : HasGaussianBlowupSelection F μ y T k t S W ν Λ C B)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    HasGaussianBlowupSelection F μ y T (k ∘ σ) (t ∘ σ) (S ∘ σ) W ν Λ C B := by
  obtain ⟨hS, hg, hbd, hΛ, hconc⟩ := hsel
  refine ⟨hS.comp_strictMono hσ, hg.comp hσ.tendsto_atTop, ?_, hΛ, ?_⟩
  · intro j
    have hle : j ≤ σ j := hσ.id_le j
    have hle_real : (j : ℝ) + 1 ≤ (σ j : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hle
    have he_le : 1 / ((σ j : ℝ) + 1) ≤ 1 / ((j : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hle_real
    obtain ⟨htj, hgj, hcurv⟩ := hbd (σ j)
    refine ⟨⟨by simp only [Function.comp_apply]; linarith [htj.1], htj.2⟩,
      hgj.trans_le (ENNReal.ofReal_le_ofReal he_le), ?_⟩
    intro R hR
    exact (hcurv R ⟨hR.1, hR.2.trans hle_real⟩).trans_le
      (ENNReal.ofReal_le_ofReal (by linarith))
  · intro ε hε
    obtain ⟨Q, hQ, hcov⟩ := hconc ε hε
    exact ⟨Q, hQ.comp_strictMono hσ,
      fun x hx δ a b hδ ha hab hrad ↦ (hcov x hx δ a b hδ ha hab hrad).comp_strictMono hσ⟩

/-- Embedded component sequence realized directly along the given sequence `S`
(no hidden inner subsequence `φ`). -/
@[expose] public def HasEmbeddedComponentSequenceId
    (S : ℕ → ProperImmersedSurfaceSlice M E)
    (y : E) (c s η : ℝ) {n : ℕ} (L : Fin n → Measure (SurfaceVarifoldPoint E)) : Prop :=
  (∀ j, (L j).Regular) ∧
  ∃ (t : ℕ → ℝ) (A : ℕ → Fin n → Set M),
    Tendsto t atTop (𝓝 s) ∧ (∀ i, (S i).IsComponentLabeling y c (t i) n (A i)) ∧
    (∀ i j, IsClosedEmbedding ((A i j).domRestrict (S i).position) ∧
      ∀ z ∈ Metric.closedBall y (t i), ∀ r ∈ Ioc (0 : ℝ) (t i),
        (S i).area.real (A i j ∩ (S i).position ⁻¹' Metric.ball z r) <
          Real.pi * (1 + η) * r ^ 2) ∧
    ∀ j, VagueMeasureTendsto (fun i ↦ (S i).partVarifold (A i j)) atTop (L j)

omit [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M] [BorelSpace M] [BorelSpace E] in
/-- Extract the inner subsequence `φ` from `HasEmbeddedComponentSequence` so that
`S ∘ φ` satisfies `HasEmbeddedComponentSequenceId`. -/
public theorem HasEmbeddedComponentSequence.exists_id_subseq
    {S : ℕ → ProperImmersedSurfaceSlice M E}
    {p : E} {a s η : ℝ} {m : ℕ} {L : Fin m → Measure (SurfaceVarifoldPoint E)}
    (h : HasEmbeddedComponentSequence S p a s η L) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ HasEmbeddedComponentSequenceId (S ∘ φ) p a s η L := by
  obtain ⟨hreg, φ, t, A, hφ, ht, hlab, hemb, hvag⟩ := h
  exact ⟨φ, hφ, hreg, t, A, ht, hlab, hemb, hvag⟩

omit [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M] [BorelSpace M] [BorelSpace E] in
/-- Convert `HasEmbeddedComponentSequenceId (S ∘ σ)` into `HasEmbeddedComponentSequence (S ∘ diag)`
along any diagonal `diag` whose tail `i ↦ diag (n + i)` factors through `σ` via a strictly
monotone map `u : ℕ → ℕ`. -/
public theorem HasEmbeddedComponentSequenceId.to_common_diag
    {S : ℕ → ProperImmersedSurfaceSlice M E}
    {p : E} {a s η : ℝ} {m : ℕ} {L : Fin m → Measure (SurfaceVarifoldPoint E)}
    {σ diag : ℕ → ℕ} {n : ℕ} {u : ℕ → ℕ}
    (h : HasEmbeddedComponentSequenceId (S ∘ σ) p a s η L)
    (hu : StrictMono u)
    (htail : ∀ i, diag (n + i) = σ (u i)) :
    HasEmbeddedComponentSequence (S ∘ diag) p a s η L := by
  obtain ⟨hreg, t, A, ht, hlab, hemb, hvag⟩ := h
  refine ⟨hreg, (fun i ↦ n + i), t ∘ u, fun i ↦ A (u i),
    fun _ _ hlt ↦ Nat.add_lt_add_left hlt n,
    ht.comp hu.tendsto_atTop,
    fun i ↦ by simpa [Function.comp_apply, htail i] using hlab (u i),
    fun i j ↦ by simpa [Function.comp_apply, htail i] using hemb (u i) j,
    fun j ↦ ?_⟩
  have heq : (fun i ↦ (S (diag (n + i))).partVarifold (A (u i) j)) =
      (fun i ↦ (S (σ i)).partVarifold (A i j)) ∘ u := by
    ext i; simp only [Function.comp_apply, htail i]
  simpa only [Function.comp_apply, heq] using (hvag j).comp hu.tendsto_atTop

end SubsequenceStability

section DiagonalExtraction

/-- **Cantor diagonal extraction** from a nested chain of strictly monotone subsequences:
given `σ 0 = id` and `σ (n + 1) = σ n ∘ τ n` with `StrictMono (τ n)`, the diagonal
`diag m := σ m m` is strictly monotone, and for every `n : ℕ`, the tail `i ↦ diag (n + i)`
factors through `σ n` via a strictly monotone map `u : ℕ → ℕ`. -/
public theorem exists_common_diagonal
    (τ : ℕ → ℕ → ℕ) (hτ : ∀ n, StrictMono (τ n)) :
    let σ : ℕ → ℕ → ℕ := Nat.rec id (fun n prev ↦ prev ∘ τ n)
    let diag : ℕ → ℕ := fun m ↦ σ m m
    StrictMono diag ∧
    ∀ n : ℕ, ∃ u : ℕ → ℕ, StrictMono u ∧ ∀ i : ℕ, diag (n + i) = σ n (u i) := by
  intro σ diag
  have hσ_mono : ∀ n, StrictMono (σ n) := by
    intro n
    induction n with
    | zero => exact strictMono_id
    | succ n ih => exact ih.comp (hτ n)
  have hfactor : ∀ n k : ℕ, ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ j, σ (n + k) j = σ n (r j) := by
    intro n k
    induction k with
    | zero => exact ⟨id, strictMono_id, fun _ ↦ rfl⟩
    | succ k ih =>
      obtain ⟨r, hr, hreq⟩ := ih
      refine ⟨r ∘ τ (n + k), hr.comp (hτ (n + k)), fun j ↦ ?_⟩
      change σ (n + k) (τ (n + k) j) = σ n (r (τ (n + k) j))
      exact hreq (τ (n + k) j)
  have hfactor_le : ∀ n m : ℕ, n ≤ m → ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ j, σ m j = σ n (r j) := by
    intro n m hnm
    have h := hfactor n (m - n)
    rwa [Nat.add_sub_cancel' hnm] at h
  have hdiag_mono : StrictMono diag := by
    refine strictMono_nat_of_lt_succ fun m ↦ ?_
    change σ m m < σ m (τ m (m + 1))
    exact hσ_mono m (lt_of_lt_of_le (Nat.lt_succ_self m) ((hτ m).id_le (m + 1)))
  refine ⟨hdiag_mono, fun n ↦ ?_⟩
  have hmem : ∀ i : ℕ, ∃ v : ℕ, diag (n + i) = σ n v := by
    intro i
    obtain ⟨r, _, hreq⟩ := hfactor_le n (n + i) (Nat.le_add_right n i)
    exact ⟨r (n + i), hreq (n + i)⟩
  choose u hu_eq using hmem
  have hu_mono : StrictMono u := by
    intro i j hij
    have hlt : diag (n + i) < diag (n + j) := hdiag_mono (Nat.add_lt_add_left hij n)
    rw [hu_eq i, hu_eq j] at hlt
    exact (hσ_mono n).lt_iff_lt.mp hlt
  exact ⟨u, hu_mono, hu_eq⟩

private theorem exists_strictMono_of_infinite {p : ℕ → Prop} (hinf : {i : ℕ | p i}.Infinite) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ i : ℕ, p (τ i) := by
  classical
  have hnext : ∀ N : ℕ, ∃ m : ℕ, N < m ∧ p m := by
    intro N
    by_contra hno
    push Not at hno
    have hsub : {i : ℕ | p i} ⊆ (Finset.range (N + 1) : Set ℕ) := by
      intro m hm
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      push Not at hge
      exact hno m (by omega) hm
    exact hinf ((Finset.range (N + 1)).finite_toSet.subset hsub)
  let τ : ℕ → ℕ := Nat.rec
    (Classical.choose (hnext 0))
    (fun _ prev ↦ Classical.choose (hnext prev))
  refine ⟨τ, strictMono_nat_of_lt_succ fun n ↦ ?_, fun n ↦ ?_⟩
  · exact (Classical.choose_spec (hnext (τ n))).1
  · cases n with
    | zero => exact (Classical.choose_spec (hnext 0)).2
    | succ n => exact (Classical.choose_spec (hnext (τ n))).2

/-- **Eventually constant boolean indicator diagonalization**:
for any countable index type `κ` and any family `f : ℕ → κ → Bool`, there exists a
strictly monotone subsequence `σ : ℕ → ℕ` such that for every `k : κ`, the sequence
`m ↦ f (σ m) k` is eventually constant. -/
public theorem exists_eventually_constant_bool_subseq
    {κ : Type*} [Countable κ] (f : ℕ → κ → Bool) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ k : κ, ∃ c : Bool, ∀ᶠ m in atTop, f (σ m) k = c := by
  classical
  cases isEmpty_or_nonempty κ with
  | inl h =>
    exact ⟨id, strictMono_id, fun k ↦ h.elim k⟩
  | inr hne =>
    obtain ⟨g, hg⟩ := exists_surjective_nat κ
    have hstep : ∀ n : ℕ, ∀ prev : ℕ → ℕ, StrictMono prev →
        ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∃ c : Bool, ∀ i : ℕ, f (prev (τ i)) (g n) = c := by
      intro n prev _
      by_cases hinf : {i : ℕ | f (prev i) (g n) = true}.Infinite
      · obtain ⟨τ, hτ_mono, hτ_mem⟩ := exists_strictMono_of_infinite hinf
        exact ⟨τ, hτ_mono, true, hτ_mem⟩
      · have hfin : {i : ℕ | f (prev i) (g n) = true}.Finite := Set.not_infinite.mp hinf
        obtain ⟨N, hN⟩ := hfin.bddAbove
        refine ⟨fun i ↦ N + 1 + i, fun a b hlt ↦ Nat.add_lt_add_left hlt (N + 1), false, fun i ↦ ?_⟩
        cases hf : f (prev (N + 1 + i)) (g n)
        · rfl
        · exfalso
          have hmem : N + 1 + i ∈ {j : ℕ | f (prev j) (g n) = true} := hf
          have hle : N + 1 + i ≤ N := hN hmem
          omega
    let state : ℕ → {σ : ℕ → ℕ // StrictMono σ} :=
      Nat.rec ⟨id, strictMono_id⟩ fun n st ↦
        let h := Classical.choose (hstep n st.val st.property)
        let hh := Classical.choose_spec (hstep n st.val st.property)
        ⟨st.val ∘ h, st.property.comp hh.1⟩
    let diag : ℕ → ℕ := fun m ↦ (state m).val m
    have hconst_next : ∀ n : ℕ, ∃ c : Bool, ∀ i : ℕ, f ((state (n + 1)).val i) (g n) = c := by
      intro n
      have hh := Classical.choose_spec (hstep n (state n).val (state n).property)
      exact hh.2
    have hfactor : ∀ n k : ℕ, ∃ r : ℕ → ℕ, StrictMono r ∧
        ∀ j, (state (n + k)).val j = (state n).val (r j) := by
      intro n k
      induction k with
      | zero => exact ⟨id, strictMono_id, fun _ ↦ rfl⟩
      | succ k ih =>
        obtain ⟨r, hr, hreq⟩ := ih
        let h := Classical.choose (hstep (n + k) (state (n + k)).val (state (n + k)).property)
        have hh := Classical.choose_spec (hstep (n + k) (state (n + k)).val (state (n + k)).property)
        refine ⟨r ∘ h, hr.comp hh.1, fun j ↦ ?_⟩
        change (state (n + k)).val (h j) = (state n).val (r (h j))
        exact hreq (h j)
    have hdiag_mono : StrictMono diag := by
      refine strictMono_nat_of_lt_succ fun m ↦ ?_
      let h := Classical.choose (hstep m (state m).val (state m).property)
      have hh := Classical.choose_spec (hstep m (state m).val (state m).property)
      change (state m).val m < (state m).val (h (m + 1))
      exact (state m).property (lt_of_lt_of_le (Nat.lt_succ_self m) (hh.1.id_le (m + 1)))
    refine ⟨diag, hdiag_mono, fun k ↦ ?_⟩
    obtain ⟨n, rfl⟩ := hg k
    obtain ⟨c, hc⟩ := hconst_next n
    refine ⟨c, ?_⟩
    filter_upwards [eventually_ge_atTop (n + 1)] with m hm
    have hfac := hfactor (n + 1) (m - (n + 1))
    rw [Nat.add_sub_cancel' hm] at hfac
    obtain ⟨r, _, hreq⟩ := hfac
    change f ((state m).val m) (g n) = c
    rw [hreq m]
    exact hc (r m)

end DiagonalExtraction

end LeanGeometry.Ilmanen1995
