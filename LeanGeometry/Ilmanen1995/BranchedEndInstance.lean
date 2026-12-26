module

public import LeanGeometry.Ilmanen1995.BlowupChartAtlasInstance
public import LeanGeometry.Ilmanen1995.BlowupRegularAtlas
public import LeanGeometry.Ilmanen1995.BranchedEndConstruction
public import LeanGeometry.Ilmanen1995.BranchedEndGluing
public import LeanGeometry.Ilmanen1995.ConformalBranchedShrinker
public import LeanGeometry.Ilmanen1995.ExhaustionGenusTransfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Concrete exhaustion, branch-cover normal form, and puncture-filling instances
(Ilmanen 1995, Theorem 1, Step 4)

This module instantiates the concrete Step 4 infrastructure on `A.manifold` for an
`EmbeddedShrinkerChartAtlas E` in an arbitrary finite-dimensional real inner product space `E`:

1. `openStage_mono`: monotonicity of `openStage Q : ℕ → Set E`.
2. `atlasExhaustion`: `U_ex n := A.immersion ⁻¹' openStage Q n`, proving monotonicity,
   openness, and full coverage `⋃ n, U_ex n = univ` whenever `range A.immersion ⊆ Qᶜ`.
3. `puncturedDiscScaleHomeomorph`: explicit homeomorphism `ball (0 : ℂ) 1 \ {0} ≃ₜ ball c r \ {c}`
   for any `c : ℂ` and `r > 0`.
4. `branch_cover_over_scaled_puncturedDisc`: applies `punctured_disc_covering_branch` to a
   proper connected local homeomorphism `p : A_end → ball c r \ {c}`, returning sheet count
   `κ ≥ 1`, homeomorphism `h : A_end ≃ₜ 𝔻*`, and `p (h.symm z) = c + r * z^κ`.
5. `tendsto_center_of_power_cover`: shows that any continuous map `θ : A_end → E` bounded by
   `dist (θ a) q ≤ C * ‖(h a : ℂ)‖ ^ κ` automatically converges to `q` along the puncture filter.
6. `branched_atlas_genus_and_manifold`: bundles the smooth `ℂ`-manifold structure,
   transported smooth `ℝ × ℝ`-manifold structure, and genus bound `≤ G` on
   `X := TauCeti.PunctureFilling φ` using `atlasExhaustion`.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "𝔻*" => Set.Elem (Metric.ball (0 : ℂ) 1 \ {0})

section Exhaustion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- `openStage Q : ℕ → Set E` is monotone in `n`. -/
public theorem openStage_mono (Q : Set E) : Monotone (openStage Q) := by
  intro m n hmn x hx
  have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
  refine ⟨Metric.ball_subset_ball (by linarith) hx.1, ?_⟩
  intro hxU
  obtain ⟨q, ⟨hqQ, _⟩, hxB⟩ := mem_iUnion₂.mp hxU
  have hx1 : dist x 0 < (m : ℝ) + 1 := Metric.mem_ball.mp hx.1
  have hdxq : dist x q ≤ 1 / ((n : ℝ) + 2) := Metric.mem_closedBall.mp hxB
  have hle_div : 1 / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hle1 : 1 / ((n : ℝ) + 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hq_in : dist q 0 ≤ (m : ℝ) + 2 := by
    have h1 := dist_triangle q x 0
    rw [dist_comm q x] at h1
    linarith
  exact hx.2 (mem_iUnion₂.mpr ⟨q, ⟨hqQ, Metric.mem_closedBall.mpr hq_in⟩,
    Metric.mem_closedBall.mpr (hdxq.trans hle_div)⟩)

/-- Concrete open exhaustion of `A.manifold` pulled back from `openStage Q`. -/
@[expose] public noncomputable def atlasExhaustion
    (A : EmbeddedShrinkerChartAtlas E) (Q : Set E) (n : ℕ) : Set A.manifold :=
  A.immersion ⁻¹' openStage Q n

/-- `atlasExhaustion A Q` is monotone. -/
public theorem atlasExhaustion_mono (A : EmbeddedShrinkerChartAtlas E) (Q : Set E) :
    Monotone (atlasExhaustion A Q) :=
  fun _ _ hmn ↦ preimage_mono (openStage_mono Q hmn)

/-- Each stage of `atlasExhaustion A Q` is open in `A.manifold`. -/
public theorem atlasExhaustion_isOpen (A : EmbeddedShrinkerChartAtlas E) {Q : Set E}
    (hQ_fin : ∀ R : ℝ, 0 ≤ R → (Q ∩ Metric.closedBall (0 : E) R).Finite) (n : ℕ) :
    IsOpen (atlasExhaustion A Q n) :=
  (isOpen_openStage (hQ_fin ((n : ℝ) + 2) (by positivity))).preimage A.continuous_immersion

/-- `atlasExhaustion A Q` covers all of `A.manifold` whenever `Q` is closed and
`A.immersion` avoids `Q`. -/
public theorem atlasExhaustion_iUnion_eq_univ (A : EmbeddedShrinkerChartAtlas E) {Q : Set E}
    (hQ_closed : IsClosed Q) (hA_notQ : ∀ y : A.manifold, A.immersion y ∉ Q) :
    (⋃ n : ℕ, atlasExhaustion A Q n) = univ := by
  ext y
  simp only [mem_iUnion, mem_univ, iff_true]
  obtain ⟨n, hn⟩ := exists_openStage_superset hQ_closed isCompact_singleton
    (singleton_subset_iff.mpr (hA_notQ y))
  exact ⟨n, hn rfl⟩

end Exhaustion

section BranchCoverNormalForm

/-- Explicit homeomorphism from the punctured unit disc `𝔻*` onto the scaled, translated
punctured disc `ball c r \ {c}` in `ℂ`. -/
public noncomputable def puncturedDiscScaleHomeomorph (c : ℂ) {r : ℝ} (hr : 0 < r) :
    𝔻* ≃ₜ Set.Elem (Metric.ball c r \ {c}) where
  toFun z := ⟨c + (r : ℂ) * z.val, by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr.le]
      have hz_lt : ‖z.val‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using z.2.1
      nlinarith
    · intro heq
      have h0 : (r : ℂ) * z.val = 0 := by
        have := congrArg (fun w : ℂ ↦ w - c) heq
        simpa only [add_sub_cancel_left, sub_self] using this
      have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      exact z.2.2 ((mul_eq_zero.mp h0).resolve_left hrc)⟩
  invFun w := ⟨(r : ℂ)⁻¹ * (w.val - c), by
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hr.le]
      have hw_lt : ‖w.val - c‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using w.2.1
      rw [inv_mul_lt_iff₀ hr, mul_one]
      exact hw_lt
    · intro heq
      have : w.val - c = 0 := (mul_eq_zero.mp heq).resolve_left (inv_ne_zero hrc)
      exact w.2.2 (sub_eq_zero.mp this)⟩
  left_inv z := Subtype.ext <| by
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    simp only [add_sub_cancel_left, inv_mul_cancel_left₀ hrc]
  right_inv w := Subtype.ext <| by
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    simp only [mul_inv_cancel_left₀ hrc, add_sub_cancel]
  continuous_toFun :=
    (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _
  continuous_invFun :=
    (continuous_const.mul (continuous_subtype_val.sub continuous_const)).subtype_mk _

/-- **Lemma 12 branch-cover normal form over a scaled punctured disc `ball c r \ {c}`**:
every proper surjective local homeomorphism `p : A_end → ball c r \ {c}` from a connected
Hausdorff space `A_end` is homeomorphic to the `κ`-sheeted branched cover `z ↦ c + r * z^κ`
on `𝔻*` for `κ = Nat.card (p ⁻¹' {w₀}) ≥ 1`. -/
public theorem branch_cover_over_scaled_puncturedDisc
    {A_end : Type*} [TopologicalSpace A_end] [T2Space A_end] [ConnectedSpace A_end]
    {c : ℂ} {r : ℝ} (hr : 0 < r)
    {p : A_end → Set.Elem (Metric.ball c r \ {c})}
    (hloc : IsLocalHomeomorph p) (hprop : IsProperMap p) (hsurj : Surjective p)
    (w₀ : Set.Elem (Metric.ball c r \ {c})) :
    ∃ (κ : ℕ) (_hκ : κ ≠ 0) (h : A_end ≃ₜ 𝔻*),
      Nat.card (p ⁻¹' {w₀}) = κ ∧
      ∀ z : 𝔻*, (p (h.symm z) : ℂ) = c + (r : ℂ) * (z : ℂ) ^ κ := by
  let s := puncturedDiscScaleHomeomorph c hr
  let p₀ : A_end → 𝔻* := s.symm ∘ p
  have hloc₀ : IsLocalHomeomorph p₀ := s.symm.isLocalHomeomorph.comp hloc
  have hprop₀ : IsProperMap p₀ := s.symm.isProperMap.comp hprop
  have hsurj₀ : Surjective p₀ := s.symm.surjective.comp hsurj
  obtain ⟨κ, hκ, h, hcard, hcomp⟩ :=
    punctured_disc_covering_branch hloc₀ hprop₀ hsurj₀ (s.symm w₀)
  have hcard_eq : Nat.card (p ⁻¹' {w₀}) = κ := by
    have hpre : p ⁻¹' {w₀} = p₀ ⁻¹' {s.symm w₀} := by
      ext a
      simp only [p₀, mem_preimage, Function.comp_apply, mem_singleton_iff, s.symm.injective.eq_iff]
    rw [hpre, hcard]
  refine ⟨κ, hκ, h, hcard_eq, fun z ↦ ?_⟩
  have hz := congrFun hcomp (h.symm z)
  simp only [Function.comp_apply, Homeomorph.apply_symm_apply, p₀] at hz
  have hs := congrArg (fun u : 𝔻* ↦ (s u : ℂ)) hz
  simp only [Homeomorph.apply_symm_apply] at hs
  rw [← hs]
  change c + (r : ℂ) * ((TauCeti.puncturedDiscPow hκ z : 𝔻*) : ℂ) = c + (r : ℂ) * (z : ℂ) ^ κ
  rw [TauCeti.coe_puncturedDiscPow_apply]

/-- **Automatic puncture limit along a Lemma 12 parametrization**:
if `θ : A_end → E` satisfies `dist (θ (φ z)) q ≤ C * ‖(z : ℂ)‖ ^ κ` with `κ ≥ 1`, then
`θ ∘ φ` converges to `q` as `z → 0` inside `𝔻*`. -/
public theorem tendsto_center_of_power_bound
    {E : Type*} [PseudoMetricSpace E]
    {q : E} {θ : 𝔻* → E} {C : ℝ} {κ : ℕ} (hκ : κ ≠ 0)
    (hbd : ∀ z : 𝔻*, dist (θ z) q ≤ C * ‖(z : ℂ)‖ ^ κ) :
    Tendsto θ (comap ((↑) : 𝔻* → ℂ) (𝓝 0)) (𝓝 q) := by
  have hnorm : Tendsto (fun z : 𝔻* ↦ ‖(z : ℂ)‖) (comap ((↑) : 𝔻* → ℂ) (𝓝 0)) (𝓝 0) :=
    (tendsto_norm_zero.comp tendsto_comap)
  have hpow : Tendsto (fun z : 𝔻* ↦ C * ‖(z : ℂ)‖ ^ κ)
      (comap ((↑) : 𝔻* → ℂ) (𝓝 0)) (𝓝 0) := by
    have h0 : Tendsto (fun z : 𝔻* ↦ ‖(z : ℂ)‖ ^ κ) (comap ((↑) : 𝔻* → ℂ) (𝓝 0)) (𝓝 (0 ^ κ)) :=
      hnorm.pow κ
    rw [zero_pow hκ] at h0
    simpa only [mul_zero] using h0.const_mul C
  exact tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ dist_nonneg) hbd hpow)

end BranchCoverNormalForm

section PunctureFillingInstance

variable {M : Type} {E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Manifold structure and genus bound on `X := TauCeti.PunctureFilling φ`** using
the concrete exhaustion `atlasExhaustion A Q`. -/
public theorem branched_atlas_manifold_and_genus
    {G : ℕ} {Q : Set E}
    (hQ_closed : IsClosed Q)
    (hQ_fin : ∀ R : ℝ, 0 ≤ R → (Q ∩ Metric.closedBall (0 : E) R).Finite)
    (A : EmbeddedShrinkerChartAtlas E)
    (hA_notQ : ∀ y : A.manifold, A.immersion y ∉ Q)
    {ι : Type*} (φ : ι → 𝔻* → A.manifold)
    [ChartedSpace ℂ A.manifold] [IsManifold IC ∞ A.manifold]
    (hφ_emb : ∀ i, IsOpenEmbedding (φ i))
    (hφ_atlas : ∀ i, PunctureFilling.puncturedDiscChart (hφ_emb i) ∈
      IsManifold.maximalAtlas IC ∞ A.manifold)
    (hM_genus : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞))
    (hTransfer : ∀ n, ∀ S : CompactSmoothSubsurface A.manifold ∞,
      S.carrier ⊆ atlasExhaustion A Q n →
      ∃ (S_M : CompactSmoothSubsurface M ∞) (e : S.carrier ≃ₜ S_M.carrier),
        ∀ p : S.carrier, e p ∈ S_M.boundary ↔ p ∈ S.boundary)
    (hPuncture :
      letI : ChartedSpace Plane (PunctureFilling φ) :=
        @chartedSpacePlaneOfComplex (PunctureFilling φ) _ (PunctureFilling.chartedSpace hφ_emb)
      ∀ S : CompactSmoothSubsurface (PunctureFilling φ) ∞,
        ∃ (S' : CompactSmoothSubsurface A.manifold ∞) (k : ℕ),
          Nat.card (ConnectedComponents S'.carrier) = Nat.card (ConnectedComponents S.carrier) ∧
          Nat.card (ConnectedComponents S'.boundary) = Nat.card (ConnectedComponents S.boundary) + k ∧
          materialEulerCharacteristic S'.carrier = materialEulerCharacteristic S.carrier - (k : ℤ)) :
    let X := PunctureFilling φ
    let cX : ChartedSpace ℂ X := PunctureFilling.chartedSpace hφ_emb
    let pX : ChartedSpace Plane X := @chartedSpacePlaneOfComplex X _ cX
    @IsManifold ℝ _ ℂ _ _ ℂ _ IC ∞ X _ cX ∧
      @IsManifold ℝ _ Plane _ _ Plane _ IP ∞ X _ pX ∧
      @materialTwiceCappedGenus X _ pX ∞ (univ : Set X) ≤ (G : ℕ∞) :=
  punctureFilling_isManifold_and_genus A φ hφ_emb hφ_atlas
    (atlasExhaustion A Q) (atlasExhaustion_mono A Q)
    (atlasExhaustion_isOpen A hQ_fin)
    (atlasExhaustion_iUnion_eq_univ A hQ_closed hA_notQ)
    hM_genus hTransfer hPuncture

end PunctureFillingInstance

end LeanGeometry.Ilmanen1995
