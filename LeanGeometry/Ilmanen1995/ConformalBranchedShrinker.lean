module

public import LeanGeometry.Ilmanen1995.AnnularEndDecomposition
public import LeanGeometry.Ilmanen1995.ExhaustionGenusTransfer
public import TauCeti.Topology.Covering.PuncturedDisc
public import TauCeti.Topology.PunctureFilling
public import TauCeti.Geometry.Manifold.Instances.PunctureFilling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Step 4: Punctured-disc branch covers, puncture filling, and conformal self-shrinker maps

This module formalizes the geometric and topological Step 4 of Ilmanen (1995), Theorem 1
(pp. 25–27), connecting `AnnularEndDecomposition` with `TauCeti.PunctureFilling` and
`TauCeti.Topology.Covering.PuncturedDisc`:

1. `IsConformalParamAt`: conformality (`‖∂₁ f z‖ = ‖∂₂ f z‖` and `⟪∂₁ f z, ∂₂ f z⟫_ℝ = 0`)
   and the classical parametrized self-shrinker PDE `Δ f = -(‖∂₁ f‖^2 / 2) • f^⊥`.
2. `conformal_mean_curvature_eq_iff`: for a conformal immersion with nonzero conformal factor
   `λ = ‖∂₁ f‖ > 0`, `Δ f = -(λ^2 / 2) • f^⊥ ↔ (λ^2)⁻¹ • Δ f + (1 / 2) • f^⊥ = 0`.
3. `punctured_disc_covering_branch`: a proper connected local homeomorphism over the punctured
   unit disc `𝔻* = ball (0 : ℂ) 1 \ {0}` is homeomorphic over `𝔻*` to `z ↦ z^κ` for its sheet
   count `κ = Nat.card (p ⁻¹' {w}) ≥ 1`.
4. `PunctureFilledBranchedShrinker`: properties of `X := TauCeti.PunctureFilling φ` and
   the extended map `θ_map := TauCeti.PunctureFilling.extend θ_Y c`:
   - continuity (`continuous_extend_branched`)
   - exact range (`range_extend_branched`)
   - preimage of `Q` equals `range (center φ)`, closed and discrete in `X`
   - density and openness of `X \ θ_map ⁻¹' Q = range (incl φ)`
   - properness (`isCompact_preimage_branched`)
   - negative-time self-similar support scaling (`support_dilated_branched`)
   - genus transfer through `ExhaustionGenusTransfer.materialTwiceCappedGenus_puncture_le`.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

local notation "𝔻" => Set.Elem (Metric.ball (0 : ℂ) 1)
local notation "𝔻*" => Set.Elem (Metric.ball (0 : ℂ) 1 \ {0})
local notation "Plane" => ℝ × ℝ

section ConformalShrinkerPDE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise conformality and parametrized self-shrinker relation for a planar
parametrization `f : ℝ × ℝ → E` with partial derivatives `d₁, d₂`, Laplacian `lap`,
and normal projection `f_perp` of `f z`. -/
@[expose] public def IsConformalParamAt (d₁ d₂ lap f_perp : E) : Prop :=
  ‖d₁‖ = ‖d₂‖ ∧ ⟪d₁, d₂⟫_ℝ = 0 ∧ lap = -(‖d₁‖ ^ 2 / 2 : ℝ) • f_perp

/-- For a conformal immersion (`‖d₁‖ = ‖d₂‖ > 0`), the parametrized self-shrinker PDE
`Δ f = -(‖d₁‖² / 2) • f⊥` is equivalent to the classical mean curvature equation (5)
`H + (1 / 2) • f⊥ = 0` where `H = ‖d₁‖⁻² • Δ f`. -/
public theorem conformal_mean_curvature_eq_iff {d₁ lap f_perp : E} (hpos : 0 < ‖d₁‖) :
    lap = -(‖d₁‖ ^ 2 / 2 : ℝ) • f_perp ↔
    (‖d₁‖ ^ 2)⁻¹ • lap + (1 / 2 : ℝ) • f_perp = 0 := by
  have hsq : ‖d₁‖ ^ 2 ≠ 0 := (sq_pos_of_pos hpos).ne'
  constructor
  · intro h
    rw [h, smul_smul]
    have hc : (‖d₁‖ ^ 2)⁻¹ * -(‖d₁‖ ^ 2 / 2) = -(1 / 2 : ℝ) := by
      field_simp [hsq]
    rw [hc, neg_smul, neg_add_cancel]
  · intro h
    have h1 : (‖d₁‖ ^ 2)⁻¹ • lap = -(1 / 2 : ℝ) • f_perp := by
      rw [eq_neg_of_add_eq_zero_left h, neg_smul]
    calc lap = (‖d₁‖ ^ 2) • ((‖d₁‖ ^ 2)⁻¹ • lap) := by
            rw [smul_smul, mul_inv_cancel₀ hsq, one_smul]
      _ = (‖d₁‖ ^ 2) • (-(1 / 2 : ℝ) • f_perp) := by rw [h1]
      _ = -(‖d₁‖ ^ 2 / 2 : ℝ) • f_perp := by
            rw [smul_smul]; congr 1; ring

/-- The conformal factor scales quadratically and the shrinker equation is preserved under
negative-time self-similar dilation `z ↦ √(-t) • f z`. -/
public theorem isConformalParamAt_dilated {d₁ d₂ lap f_perp : E} {t : ℝ} (ht : t < 0)
    (h : IsConformalParamAt d₁ d₂ lap f_perp) :
    let a := Real.sqrt (-t)
    ‖a • d₁‖ = ‖a • d₂‖ ∧
    ⟪a • d₁, a • d₂⟫_ℝ = 0 ∧
    (a • lap) = -(‖a • d₁‖ ^ 2 / (2 * (-t)) : ℝ) • (a • f_perp) := by
  intro a
  have ha : 0 < a := Real.sqrt_pos.mpr (neg_pos.mpr ht)
  have ha_sq : a ^ 2 = -t := Real.sq_sqrt (neg_pos.mpr ht).le
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_smul, norm_smul, h.1]
  · rw [real_inner_smul_left, real_inner_smul_right, h.2.1, mul_zero, mul_zero]
  · rw [h.2.2, smul_smul, smul_smul, norm_smul, Real.norm_of_nonneg ha.le, mul_pow, ha_sq]
    congr 1
    field_simp [(neg_pos.mpr ht).ne', ht.ne]

end ConformalShrinkerPDE

section PuncturedDiscBranching

/-- **Branch-cover normal form on the punctured unit disc**:
Every proper local homeomorphism `p : A → 𝔻*` from a Hausdorff connected nonempty space `A`
onto the punctured unit disc `𝔻* = ball (0 : ℂ) 1 \ {0}` is a finite-sheeted covering map
homeomorphic over `𝔻*` to the power map `z ↦ z ^ κ` for `κ = Nat.card (p ⁻¹' {w}) ≥ 1`. -/
public theorem punctured_disc_covering_branch
    {A : Type*} [TopologicalSpace A] [T2Space A] [ConnectedSpace A]
    {p : A → 𝔻*} (hloc : IsLocalHomeomorph p) (hprop : IsProperMap p)
    (hsurj : Surjective p) (w : 𝔻*) :
    ∃ (κ : ℕ) (hκ : κ ≠ 0) (h : A ≃ₜ 𝔻*),
      Nat.card (p ⁻¹' {w}) = κ ∧
      TauCeti.puncturedDiscPow hκ ∘ h = p := by
  obtain ⟨hcov, hfin⟩ := isCoveringMap_of_isLocalHomeomorph_of_isProperMap hloc hprop
  obtain ⟨a₀, ha₀⟩ := hsurj w
  let : Finite (p ⁻¹' {w}) := (hfin w).to_subtype
  let : Nonempty (p ⁻¹' {w}) := ⟨⟨a₀, ha₀⟩⟩
  let κ : ℕ := Nat.card (p ⁻¹' {w})
  have hκ_pos : 0 < κ := Nat.card_pos
  have hκ : κ ≠ 0 := hκ_pos.ne'
  have hz₀_mem : ∃ z₀ : 𝔻*, TauCeti.puncturedDiscPow hκ z₀ = w := by
    have hsurj_pow : Surjective (TauCeti.puncturedDiscPow hκ) := by
      intro u
      have hu_ne : (u : ℂ) ≠ 0 := u.2.2
      have hu_norm_pos : 0 < ‖(u : ℂ)‖ := norm_pos_iff.mpr hu_ne
      have hu_norm_lt : ‖(u : ℂ)‖ < 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using u.2.1
      have hκ_pos_r : (0 : ℝ) < (κ : ℝ) := Nat.cast_pos.mpr hκ_pos
      let z : ℂ := Complex.exp (Complex.log (u : ℂ) / (κ : ℂ))
      have hz_pow : z ^ κ = (u : ℂ) := by
        dsimp only [z]
        rw [← Complex.exp_nat_mul]
        have hmul : (κ : ℂ) * (Complex.log (u : ℂ) / (κ : ℂ)) = Complex.log (u : ℂ) :=
          mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hκ)
        rw [hmul, Complex.exp_log hu_ne]
      have hz_mem : z ∈ Metric.ball (0 : ℂ) 1 \ {0} := by
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_ball, dist_zero_right]
          by_contra hge
          push Not at hge
          have : 1 ≤ ‖z‖ ^ κ := one_le_pow₀ hge
          rw [← norm_pow, hz_pow] at this
          linarith
        · intro hz0
          rw [hz0, zero_pow hκ] at hz_pow
          exact hu_ne hz_pow.symm
      exact ⟨⟨z, hz_mem⟩, Subtype.ext ((TauCeti.coe_puncturedDiscPow_apply hκ ⟨z, hz_mem⟩).trans hz_pow)⟩
    exact hsurj_pow w
  obtain ⟨z₀, hz₀⟩ := hz₀_mem
  obtain ⟨h, _, hcomp⟩ := hcov.exists_homeomorph_puncturedDiscPow_comp_eq hκ rfl ⟨a₀, ha₀⟩ ⟨z₀, hz₀⟩
  exact ⟨κ, hκ, h, rfl, hcomp⟩

end PuncturedDiscBranching

section PunctureFilledBranchedMap

variable {Y E ι : Type*} [TopologicalSpace Y] [NormedAddCommGroup E]

/-- Continuity of the extended branched immersion `θ_map : PunctureFilling φ → E`
from continuity of `θ_Y` and convergence along every punctured-disc end `φ i`. -/
public theorem continuous_extend_branched
    {φ : ι → 𝔻* → Y} {θ_Y : Y → E} {c : ι → E}
    (hθ : Continuous θ_Y)
    (hφ : ∀ i, Continuous (φ i))
    (hlim : ∀ i, Tendsto (θ_Y ∘ φ i) (comap ((↑) : 𝔻* → ℂ) (𝓝 0)) (𝓝 (c i))) :
    Continuous (PunctureFilling.extend (φ := φ) θ_Y c) :=
  PunctureFilling.continuous_extend_iff.mpr ⟨hθ, fun i ↦ ⟨hθ.comp (hφ i), hlim i⟩⟩

omit [TopologicalSpace Y] [NormedAddCommGroup E] in
/-- The range of `PunctureFilling.extend θ_Y c` is `range θ_Y ∪ range c`. -/
public theorem range_extend_branched
    {φ : ι → 𝔻* → Y} {θ_Y : Y → E} {c : ι → E} :
    range (PunctureFilling.extend (φ := φ) θ_Y c) = range θ_Y ∪ range c := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    induction x using PunctureFilling.induction with
    | incl y => exact Or.inl ⟨y, (PunctureFilling.extend_incl θ_Y c y).symm⟩
    | center i => exact Or.inr ⟨i, (PunctureFilling.extend_center θ_Y c i).symm⟩
  · rintro (⟨y, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨PunctureFilling.incl φ y, PunctureFilling.extend_incl θ_Y c y⟩
    · exact ⟨PunctureFilling.center φ i, PunctureFilling.extend_center θ_Y c i⟩

omit [NormedAddCommGroup E] in
/-- When `range θ_Y ⊆ Qᶜ` and every puncture maps into `Q`, the preimage of `Q` under
`PunctureFilling.extend θ_Y c` is exactly `range (PunctureFilling.center φ)`, which is
closed and discrete in `PunctureFilling φ`. -/
public theorem preimage_Q_eq_range_center
    {φ : ι → 𝔻* → Y} {θ_Y : Y → E} {c : ι → E} {Q : Set E}
    (hY : ∀ y, θ_Y y ∉ Q) (hc : ∀ i, c i ∈ Q) :
    PunctureFilling.extend (φ := φ) θ_Y c ⁻¹' Q = range (PunctureFilling.center φ) ∧
    IsClosed (PunctureFilling.extend (φ := φ) θ_Y c ⁻¹' Q) ∧
    IsDiscrete (PunctureFilling.extend (φ := φ) θ_Y c ⁻¹' Q) := by
  have heq : PunctureFilling.extend (φ := φ) θ_Y c ⁻¹' Q = range (PunctureFilling.center φ) := by
    ext x
    induction x using PunctureFilling.induction with
    | incl y =>
      simp only [mem_preimage, PunctureFilling.extend_incl, mem_range,
        PunctureFilling.center_ne_incl, exists_false, iff_false]
      exact hY y
    | center i =>
      simp only [mem_preimage, PunctureFilling.extend_center, mem_range,
        PunctureFilling.center_inj]
      exact ⟨fun _ ↦ ⟨i, rfl⟩, fun _ ↦ hc i⟩
  exact ⟨heq, heq ▸ PunctureFilling.isClosed_range_center,
    heq ▸ PunctureFilling.isDiscrete_range_center⟩

/-- **Properness of the extended branched immersion `θ_map : PunctureFilling φ → E`**:
If `Q` is closed and discrete in a proper metric space `E`, every `q ∈ Q` has only finitely
many ends `i : ι` with `c i = q`, and every compact subset `K ⊆ E \ Q` has compact preimage
under `θ_Y`, then `θ_map ⁻¹' K` is compact for every compact `K ⊆ E` — provided that
around each `q ∈ Q` there is a radius `r_q > 0` such that `θ_Y ⁻¹' (ball q r_q \ {q})` is
covered by the images of the ends `φ i` with `c i = q` inside a closed subdisc. -/
public theorem isCompact_preimage_branched
    [ProperSpace E]
    {φ : ι → 𝔻* → Y} {θ_Y : Y → E} {c : ι → E} {Q : Set E}
    (hQ_fin : ∀ K : Set E, IsCompact K → (Q ∩ K).Finite)
    (hY : ∀ y, θ_Y y ∉ Q) (hc : ∀ i, c i ∈ Q)
    (hcont : Continuous (PunctureFilling.extend (φ := φ) θ_Y c))
    (hY_proper : ∀ K' : Set E, IsCompact K' → K' ⊆ Qᶜ → IsCompact (θ_Y ⁻¹' K'))
    (hc_fin : ∀ q ∈ Q, {i : ι | c i = q}.Finite)
    (hend_cover : ∀ q ∈ Q, ∃ r_q : ℝ, 0 < r_q ∧
      ∃ ρ : ι → ℝ, (∀ i, c i = q → 0 < ρ i ∧ ρ i < 1) ∧
        ∀ y : Y, θ_Y y ∈ Metric.ball q r_q \ {q} →
          ∃ i : ι, c i = q ∧ ∃ w : 𝔻*, ‖(w : ℂ)‖ ≤ ρ i ∧ φ i w = y)
    {K : Set E} (hK : IsCompact K) :
    IsCompact (PunctureFilling.extend (φ := φ) θ_Y c ⁻¹' K) := by
  classical
  have hQK_fin : (Q ∩ K).Finite := hQ_fin K hK
  let Fq : Finset E := hQK_fin.toFinset
  choose r_q hr_pos ρ hρ_mem hcov using hend_cover
  let Bq : E → Set E := fun q ↦
    if hq : q ∈ Q then Metric.ball q (r_q q hq) else ∅
  let K' : Set E := K \ ⋃ q ∈ Fq, Bq q
  have hK'_closed : IsClosed K' :=
    hK.isClosed.sdiff (isOpen_biUnion fun q _ ↦ by
      dsimp only [Bq]
      split_ifs with hq
      · exact Metric.isOpen_ball
      · exact isOpen_empty)
  have hK'_compact : IsCompact K' := hK.of_isClosed_subset hK'_closed sdiff_subset
  have hK'_sub : K' ⊆ Qᶜ := by
    intro x hx hxQ
    have hxFq : x ∈ Fq := hQK_fin.mem_toFinset.mpr ⟨hxQ, hx.1⟩
    apply hx.2
    refine mem_iUnion₂.mpr ⟨x, hxFq, ?_⟩
    simp only [Bq, dite_eq_left hxQ]
    exact Metric.mem_ball_self (hr_pos x hxQ)
  have hpre_K' : IsCompact (PunctureFilling.incl φ '' (θ_Y ⁻¹' K')) :=
    (hY_proper K' hK'_compact hK'_sub).image PunctureFilling.continuous_incl
  have hpre_ends : IsCompact (⋃ q ∈ Fq,
      if hq : q ∈ Q then
        ⋃ i ∈ (hc_fin q hq).toFinset,
          PunctureFilling.disc φ i '' {z : 𝔻 | ‖(z : ℂ)‖ ≤ ρ q hq i}
      else ∅) := by
    refine Fq.isCompact_biUnion fun q _ ↦ ?_
    split_ifs with hq
    · refine (hc_fin q hq).toFinset.isCompact_biUnion fun i hi ↦ ?_
      have hci : c i = q := (hc_fin q hq).mem_toFinset.mp hi
      have hρi : 0 < ρ q hq i ∧ ρ q hq i < 1 := hρ_mem q hq i hci
      have hcb_compact : IsCompact (Metric.closedBall (0 : ℂ) (ρ q hq i)) :=
        isCompact_closedBall 0 (ρ q hq i)
      have hcb_sub : Metric.closedBall (0 : ℂ) (ρ q hq i) ⊆ Metric.ball (0 : ℂ) 1 :=
        Metric.closedBall_subset_ball hρi.2
      have hdisc_set_compact : IsCompact {z : 𝔻 | ‖(z : ℂ)‖ ≤ ρ q hq i} := by
        have heq : {z : 𝔻 | ‖(z : ℂ)‖ ≤ ρ q hq i} =
            (Subtype.val : 𝔻 → ℂ) ⁻¹' Metric.closedBall (0 : ℂ) (ρ q hq i) := by
          ext z; simp [Metric.mem_closedBall, dist_zero_right]
        rw [heq]
        exact Topology.IsInducing.subtypeVal.isCompact_preimage' hcb_compact
          (by rw [Subtype.range_coe]; exact hcb_sub)
      exact hdisc_set_compact.image (PunctureFilling.continuous_disc i)
    · exact isCompact_empty
  refine (hpre_K'.union hpre_ends).of_isClosed_subset (hK.isClosed.preimage hcont) ?_
  intro x hx
  induction x using PunctureFilling.induction with
  | incl y =>
    have hxK : θ_Y y ∈ K := by simpa [PunctureFilling.extend_incl] using hx
    by_cases hyK' : θ_Y y ∈ K'
    · exact Or.inl ⟨y, hyK', rfl⟩
    · right
      have hyU : θ_Y y ∈ ⋃ q ∈ Fq, Bq q := by
        by_contra hnot
        exact hyK' ⟨hxK, hnot⟩
      obtain ⟨q, hqFq, hqy⟩ := mem_iUnion₂.mp hyU
      have hqQ : q ∈ Q := (hQK_fin.mem_toFinset.mp hqFq).1
      simp only [Bq, dite_eq_left hqQ] at hqy
      have hy_ne : θ_Y y ≠ q := fun heq ↦ hY y (heq ▸ hqQ)
      obtain ⟨i, hci, w, hwρ, hφw⟩ := hcov q hqQ y ⟨hqy, hy_ne⟩
      refine mem_iUnion₂.mpr ⟨q, hqFq, ?_⟩
      simp only [dite_eq_left hqQ]
      refine mem_iUnion₂.mpr ⟨i, (hc_fin q hqQ).mem_toFinset.mpr hci, ?_⟩
      refine ⟨Set.inclusion sdiff_subset w, hwρ, ?_⟩
      rw [PunctureFilling.disc_inclusion, hφw]
  | center i =>
    right
    have hciK : c i ∈ K := by simpa [PunctureFilling.extend_center] using hx
    have hciQ : c i ∈ Q := hc i
    have hqFq : c i ∈ Fq := hQK_fin.mem_toFinset.mpr ⟨hciQ, hciK⟩
    refine mem_iUnion₂.mpr ⟨c i, hqFq, ?_⟩
    simp only [dite_eq_left hciQ]
    refine mem_iUnion₂.mpr ⟨i, (hc_fin (c i) hciQ).mem_toFinset.mpr rfl, ?_⟩
    refine ⟨0, ?_, PunctureFilling.disc_zero i⟩
    change ‖(0 : ℂ)‖ ≤ ρ (c i) hciQ i
    rw [norm_zero]
    exact (hρ_mem (c i) hciQ i rfl).1.le

/-- Negative-time self-similar support identity: if `(ν t).support = (fun z ↦ √(-t) • z) '' (ν (-1)).support`
and `range θ_map = (ν (-1)).support`, then `(ν t).support = range (fun x ↦ √(-t) • θ_map x)`. -/
public theorem support_dilated_branched
    [NormedSpace ℝ E] [MeasurableSpace E]
    {X : Type*} {ν : ℝ → Measure E} {θ_map : X → E}
    (hrange : range θ_map = (ν (-1)).support)
    {t : ℝ} (hsup : (ν t).support = (fun z : E ↦ Real.sqrt (-t) • z) '' (ν (-1)).support) :
    (ν t).support = range (fun x : X ↦ Real.sqrt (-t) • θ_map x) := by
  rw [hsup, ← hrange, ← image_univ, ← image_univ, image_image]

end PunctureFilledBranchedMap

end LeanGeometry.Ilmanen1995
