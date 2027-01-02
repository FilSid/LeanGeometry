module

public import LeanGeometry.Ilmanen1995.AtlasNormalVariation
public import LeanGeometry.Ilmanen1995.SliceArcTurns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Projected turns on a long material arc

Ilmanen (1995), Lemma 12, p. 26. Extract a subarc of prescribed length
from a long regular spherical traversal. Control its tilt from (25) in
the form of a curvature times length bound. The ray hits are distinct
points of the material surface. No global tilt or degree is assumed.
-/

namespace LeanGeometry.Ilmanen1995.EmbeddedShrinkerChartAtlas

open Filter Function Set
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "basis" => Module.Basis.finTwoProd ℝ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : EmbeddedShrinkerChartAtlas E) {γ : ℝ → A.manifold} {C s a u v K : ℝ} {q : E}

private theorem tangent_normal_zero (hγ : ContMDiff IR IP ∞ γ) (t : ℝ) :
    (TauCeti.normalSubspace IP A.immersion (γ t)).starProjection (deriv (A.immersion ∘ γ) t) = 0 := by
  let L : Plane →L[ℝ] E := mfderiv IP 𝓘(ℝ, E) A.immersion (γ t)
  let H : ℝ →L[ℝ] Plane := mfderiv IR IP γ t
  have he : deriv (A.immersion ∘ γ) t = L (H 1) := by
    have hc := mfderiv_comp t (A.contMDiff_immersion.mdifferentiableAt (by simp))
      (hγ.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hc
    exact DFunLike.congr_fun hc (1 : ℝ)
  rw [he]
  exact L.range.starProjection_orthogonal_apply_eq_zero ⟨H 1, rfl⟩

/-- A regular traversal of length greater than `K * s` includes an arc
of length exactly `K * s` making at least `K / (2π + 1)` projected turns.
A half-open interval allows a simple closed material curve as input.
At an integer threshold `n` the initial ray meets at least `n+1` distinct
material points on the extracted arc, counting its endpoints. -/
public theorem exists_long_arc_turns (hγ : ContMDiff IR IP ∞ γ)
    (huv : u ≤ v) (hi : InjOn γ (Ioc u v))
    (hv : ∀ t ∈ Ioc u v, deriv (A.immersion ∘ γ) t ≠ 0)
    (hs : 0 < s) (hr : ∀ t, ‖A.immersion (γ t) - q‖ = s)
    (hn : ∀ t ∈ Ioc u v, A.annularNormalHeight q (γ t) ≤ a * s)
    (hC : 0 ≤ C)
    (hcurv : ∀ t ∈ Ioc u v, let i := A.chosenIdx (γ t)
      Real.sqrt (chartSecondFundamentalSq (A.G i) basis (A.sheetChart i (γ t))) ≤ C)
    (hK : 0 ≤ K)
    (hl : K * s < ∫ t in u..v, ‖deriv (A.immersion ∘ γ) t‖)
    (hsmall : let b := 8 * C * (K * s)
      ((a + b)^2 + b^2) * (2 * Real.pi + 1) ≤ 1) :
    ∃ w ∈ Ioc u v, (∫ t in w..v, ‖deriv (A.immersion ∘ γ) t‖) = K * s ∧
      ∃ (P : Submodule ℝ E) (e : P ≃ₗᵢ[ℝ] ℂ),
        Pᗮ = TauCeti.normalSubspace IP A.immersion (γ w) ∧
        let z := fun t ↦ sliceProjection e (A.immersion (γ t) - q)
        (∀ t ∈ Icc w v, z t ≠ 0) ∧
        ∃ θ : ℝ → ℝ, Continuous θ ∧
          (∀ t ∈ Icc w v, (‖z t‖ : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I) = z t) ∧
          K / (2 * Real.pi + 1) ≤ |θ v - θ w| / (2 * Real.pi) ∧
          ∀ n : ℕ, (n : ℝ) ≤ K / (2 * Real.pi + 1) →
            ∃ τ : Fin (n + 1) → ℝ, Injective (γ ∘ τ) ∧ ∀ i, τ i ∈ Icc w v ∧
              |θ (τ i) - θ w| = (i.val : ℝ) * (2 * Real.pi) ∧
              (‖z (τ i)‖ : ℂ) * Complex.exp ((θ w : ℂ) * Complex.I) = z (τ i) := by
  let X := A.immersion ∘ γ
  let x := fun t ↦ X t - q
  have hX : ContDiff ℝ 1 X :=
    (contMDiff_iff_contDiff.mp (A.contMDiff_immersion.comp hγ)).of_le (by simp)
  have hx : ContDiff ℝ 1 x := hX.sub contDiff_const
  have hdx (t : ℝ) : deriv x t = deriv X t := deriv_sub_const _
  let f := fun t ↦ ‖deriv X t‖
  have hf : Continuous f := (hX.continuous_deriv le_rfl).norm
  let L := fun t ↦ ∫ y in t..v, f y
  have hL : Continuous L := continuous_iff_continuousAt.mpr fun t ↦
    (intervalIntegral.integral_hasDerivAt_left (hf.intervalIntegrable t v)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt).continuousAt
  have hmem : K * s ∈ Icc (L v) (L u) := ⟨by simp [L]; positivity, hl.le⟩
  obtain ⟨w, hw, he⟩ := intermediate_value_Icc' huv hL.continuousOn hmem
  have hwu : u < w := hw.1.lt_of_ne (fun h ↦ hl.ne (he.symm.trans (congrArg L h.symm)))
  have hsub : Icc w v ⊆ Ioc u v := fun _ ht ↦ ⟨hwu.trans_le ht.1, ht.2⟩
  obtain ⟨P, hP, ⟨e⟩⟩ := A.exists_sliceProjection (γ w)
  refine ⟨w, ⟨hwu, hw.2⟩, he, P, e, hP, ?_⟩
  let b := 8 * C * (K * s)
  have ht (t) (h : t ∈ Icc w v) :
      ‖Pᗮ.starProjection - (TauCeti.normalSubspace IP A.immersion (γ t)).starProjection‖ ≤ b := by
    rw [congrArg (fun U : Submodule ℝ E ↦ U.starProjection) hP, norm_sub_rev]
    refine (A.normalProjection_sub_le_length hγ h.1
      (fun r hr ↦ hcurv r (hsub ⟨hr.1.le, hr.2.le.trans h.2⟩))).trans ?_
    unfold b
    rw [← he]
    exact mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_interval le_rfl h.1 h.2
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (hf.intervalIntegrable _ _)) (by positivity)
  have hb (t) (h : t ∈ Icc w v) (y : E) : ‖Pᗮ.starProjection y‖ -
      ‖(TauCeti.normalSubspace IP A.immersion (γ t)).starProjection y‖ ≤ b * ‖y‖ :=
    (norm_sub_norm_le _ _).trans
      (((Pᗮ.starProjection - (TauCeti.normalSubspace IP A.immersion (γ t)).starProjection).le_opNorm
        y).trans (mul_le_mul_of_nonneg_right (ht t h) (norm_nonneg _)))
  have ha' (t) (h : t ∈ Icc w v) : ‖Pᗮ.starProjection (x t)‖ ≤ (a + b) * s := by
    have hy := hb t h (A.immersion (γ t) - q)
    rw [hr] at hy
    have hh := hn t (hsub h)
    unfold annularNormalHeight at hh
    dsimp only [x, X, comp_apply]
    linarith only [hh, hy]
  have hb' (t) (h : t ∈ Icc w v) : ‖Pᗮ.starProjection (deriv x t)‖ ≤ b * ‖deriv x t‖ := by
    have hy := hb t h (deriv (A.immersion ∘ γ) t)
    rw [A.tangent_normal_zero hγ t, norm_zero, sub_zero] at hy
    rwa [hdx]
  have hsplit (y : E) : ‖sliceProjection e y‖ ^ 2 + ‖Pᗮ.starProjection y‖ ^ 2 = ‖y‖ ^ 2 := by
    change ‖e (P.orthogonalProjectionOnto y)‖ ^ 2 + ‖Pᗮ.orthogonalProjectionOnto y‖ ^ 2 = _
    rw [e.norm_map]
    exact (Submodule.norm_sq_eq_add_norm_sq_projection y P).symm
  obtain ⟨hz, θ, hc, hp, hθ, hτ⟩ := sphericalArc_turns_of_length (sliceProjection e)
    Pᗮ.starProjection hsplit hx hs hr hw.2 (fun t h ↦ by rw [hdx]; exact hv t (hsub h))
      ha' hb' hsmall hK (by simp_rw [hdx]; exact he.ge)
  refine ⟨hz, θ, hc, hp, hθ, fun n hn' ↦ ?_⟩
  obtain ⟨τ, hiτ, hm⟩ := hτ n hn'
  exact ⟨τ, fun i j hij ↦ hiτ (hi (hsub (hm i).1) (hsub (hm j).1) hij), hm⟩

/-- A long component forces a large ray fiber in the material surface.
The multiplicity is taken before applying the immersion. -/
public theorem exists_many_ray_hits_of_long_slice
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : EmbeddedShrinkerChartAtlas E) {γ : ℝ → A.manifold} {C s a u v K : ℝ} {q : E}
    {U : Set A.manifold} (hγ : ContMDiff IR IP ∞ γ)
    (huv : u ≤ v) (hi : BijOn γ (Ioc u v) U)
    (hv : ∀ t ∈ Ioc u v, deriv (A.immersion ∘ γ) t ≠ 0)
    (hs : 0 < s) (hr : ∀ t, ‖A.immersion (γ t) - q‖ = s)
    (hn : ∀ y ∈ U, A.annularNormalHeight q y ≤ a * s)
    (hC : 0 ≤ C)
    (hcurv : ∀ y ∈ U, let i := A.chosenIdx y
      Real.sqrt (chartSecondFundamentalSq (A.G i) basis (A.sheetChart i y)) ≤ C)
    (hK : 0 ≤ K)
    (hl : K * s < ∫ t in u..v, ‖deriv (A.immersion ∘ γ) t‖)
    (hsmall : let b := 8 * C * (K * s)
      ((a + b)^2 + b^2) * (2 * Real.pi + 1) ≤ 1) :
    ∃ (y₀ : A.manifold) (P : Submodule ℝ E) (e : P ≃ₗᵢ[ℝ] ℂ) (α : ℝ),
      y₀ ∈ U ∧ Pᗮ = TauCeti.normalSubspace IP A.immersion y₀ ∧
      let z := fun y ↦ sliceProjection e (A.immersion y - q)
      ∀ n : ℕ, (n : ℝ) ≤ K / (2 * Real.pi + 1) →
        ↑(n + 1) ≤ {y ∈ U | z y ≠ 0 ∧
          (‖z y‖ : ℂ) * Complex.exp ((α : ℂ) * Complex.I) = z y}.encard := by
  obtain ⟨w, hw, _, P, e, hp, hz, θ, _, _, _, ht⟩ :=
    A.exists_long_arc_turns hγ huv hi.injOn hv hs hr (fun _ h ↦ hn _ (hi.mapsTo h)) hC
      (fun _ h ↦ hcurv _ (hi.mapsTo h)) hK hl hsmall
  refine ⟨γ w, P, e, θ w, hi.mapsTo hw, hp, ?_⟩
  intro z n h
  obtain ⟨τ, hin, hm⟩ := ht n h
  have hc : (range (γ ∘ τ)).encard = ↑(n + 1) := by
    rw [hin.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  rw [← hc]
  apply encard_mono
  rintro _ ⟨i, rfl⟩
  obtain ⟨hτ, _, he⟩ := hm i
  exact ⟨hi.mapsTo ⟨hw.1.trans_le hτ.1, hτ.2⟩, hz _ hτ, he⟩

end LeanGeometry.Ilmanen1995.EmbeddedShrinkerChartAtlas
