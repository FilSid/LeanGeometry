module

public import LeanGeometry.Ilmanen1995.RadialDichotomy
public import LeanGeometry.Ilmanen1995.AtlasRadialMinimum
public import LeanGeometry.Ilmanen1995.PrescribedComponentBands
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Disk or punctured disk at a prescribed scale

Ilmanen (1995), Lemma 12. The one-ball bound from (23), with cost below 1/2,
gives the topological dichotomy on the entire punctured half-ball. Transversality
on the annular component is expressed in the complex model used for winding.
-/

namespace LeanGeometry.Ilmanen1995.UnconditionalShrinkerAtlasData

open Filter Function MeasureTheory Metric Set Topology TauCeti
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "basis" => Module.Basis.finTwoProd ℝ

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {ν : ℝ → Measure E} {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} {θ : E → ℝ} {Q : Set E}
    {B : ℝ → ℝ} {ε₀ ε R r η : ℝ} {q : E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)


private theorem compact_sqr_band {X : Type*} [TopologicalSpace X] {g : X → ℝ}
    (hr : 0 < r) (hn : ∀ x, 0 ≤ g x)
    (hc : ∀ c d : ℝ, 0 < c → d < r → IsCompact {x | g x ∈ Icc c d})
    (c d : ℝ) (hc₀ : 0 < c) (hd : d < r ^ 2 / 2) :
    IsCompact ((fun y ↦ g y ^ 2 / 2) ⁻¹' Icc c d) := by
  by_cases hcd : c ≤ d
  · have hd₀ : 0 ≤ 2 * d := by linarith
    have he : (fun y ↦ g y ^ 2 / 2) ⁻¹' Icc c d =
        {y | g y ∈ Icc (Real.sqrt (2 * c)) (Real.sqrt (2 * d))} := by
      ext y
      simp only [mem_preimage, mem_Icc, mem_ofPred_eq, Real.sqrt_le_iff, hn y, true_and,
        Real.le_sqrt (hn y) hd₀]
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    rw [he]
    exact hc _ _ (by positivity) ((Real.sqrt_lt hd₀ hr.le).mpr (by linarith))
  · rw [Icc_eq_empty_of_lt (lt_of_not_ge hcd), preimage_empty]
    exact isCompact_empty

/-- Small punctured concentration excludes other atoms and bounds scaled
curvature on the entire punctured half-ball, including all sheets. -/
public theorem prescribed_half_ball_bound
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε₀ B)
    (hε : ε ∈ Ioc 0 ε₀) (hR : 0 < R) (hr : r ∈ Ioc 0 (ε / R))
    (hball : ball q r ⊆ ball 0 R)
    (hsmall : Λ (ball q r \ {q}) < ENNReal.ofReal (ε ^ 2))
    (hlocal : ∀ y : D.atlas.manifold, ∀ s > 0, s * R ≤ ε →
      closedBall (D.atlas.immersion y) s ⊆ ball 0 R \ Q →
      Λ (closedBall (D.atlas.immersion y) s) < ENNReal.ofReal (ε ^ 2) →
      let i := D.atlas.chosenIdx y
      Real.sqrt (chartSecondFundamentalSq (D.atlas.G i) basis (D.atlas.sheetChart i y)) * s ≤ η) :
    ball q (r / 2) \ {q} ⊆ Qᶜ ∧ ∀ y ∈ D.atlas.immersion ⁻¹' (ball q (r / 2) \ {q}),
      let i := D.atlas.chosenIdx y
      Real.sqrt (chartSecondFundamentalSq (D.atlas.G i) basis (D.atlas.sheetChart i y)) *
        ‖D.atlas.immersion y - q‖ ≤ 2 * η := by
  let f := D.atlas.immersion
  have haway : ball q r \ {q} ⊆ Qᶜ := by
    intro z hz hzQ
    rw [hQ.1] at hzQ
    exact hsmall.not_ge ((ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hε.1.le hε.2 2)).trans
      (le_trans hzQ (measure_mono (singleton_subset_iff.mpr hz))))
  have hhalf := (sdiff_subset_sdiff_left (ball_subset_ball (half_le_self hr.1.le))).trans haway
  refine ⟨hhalf, ?_⟩
  intro y hy
  let d := ‖f y - q‖
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hy.2)
  have hdy : d < r/2 := by unfold d; rw [← dist_eq_norm]; exact hy.1
  have hK : closedBall (f y) (d/2) ⊆ ball q r \ {q} := by
    intro z hz
    have hle := mem_closedBall.mp hz
    have he : dist (f y) q = d := dist_eq_norm _ _
    constructor
    · rw [mem_ball]
      linarith [dist_triangle z (f y) q]
    · rintro (h : z = q)
      rw [h,dist_comm,he] at hle
      linarith
  have hk := hlocal y (d/2) (half_pos hd)
    ((le_div_iff₀ hR).mp ((show d/2 ≤ r by linarith).trans hr.2))
    (fun z hz ↦ ⟨hball (hK hz).1,haway (hK hz)⟩) ((measure_mono hK).trans_lt hsmall)
  dsimp only [d,f] at hk ⊢
  linarith only [hk]

/-- The actual component alternatives at the given half-radius, including the
positive-distance minimum in the disk case, without assumed transversality. -/
public theorem prescribed_disk_or_regular_annulus
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε₀ B)
    (hε : ε ∈ Ioc 0 ε₀) (hR : 0 < R) (hr : r ∈ Ioc 0 (ε / R))
    (hball : ball q r ⊆ ball 0 R)
    (hsmall : Λ (ball q r \ {q}) < ENNReal.ofReal (ε ^ 2))
    (hη : η < 1 / 2)
    (hlocal : ∀ y : D.atlas.manifold, ∀ s > 0, s * R ≤ ε →
      closedBall (D.atlas.immersion y) s ⊆ ball 0 R \ Q →
      Λ (closedBall (D.atlas.immersion y) s) < ENNReal.ofReal (ε ^ 2) →
      let i := D.atlas.chosenIdx y
      Real.sqrt (chartSecondFundamentalSq (D.atlas.G i) basis (D.atlas.sheetChart i y)) * s ≤ η)
    (x : D.atlas.manifold)
    (hx : x ∈ D.atlas.immersion ⁻¹' (ball q (r / 2) \ {q}))
    (U : TopologicalSpace.Opens D.atlas.manifold)
    (hU : (U : Set D.atlas.manifold) =
      connectedComponentIn (D.atlas.immersion ⁻¹' (ball q (r / 2) \ {q})) x) :
    (∃ z : U, (∀ w : U, w ≠ z → ‖D.atlas.immersion z.val - q‖ < ‖D.atlas.immersion w.val - q‖) ∧
      (∀ y ∈ (U : Set D.atlas.manifold), y ≠ z.val →
        letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
        mfderiv IC IR (atlasRadialSq D.atlas q) y ≠ 0) ∧
      ∃ e : U ≃ₜ ↥(ball (0 : ℂ) 1), (e z : ℂ) = 0) ∨
    ((∀ y ∈ connectedComponentIn (D.atlas.immersion ⁻¹' (ball q (r / 2) \ {q})) x,
      letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
      mfderiv IC IR (atlasRadialSq D.atlas q) y ≠ 0) ∧
      Nonempty (U ≃ₜ ↥(ball (0 : ℂ) 1 \ {0}))) := by
  let f := D.atlas.immersion
  let g : U → ℝ := fun z ↦ atlasRadialSq D.atlas q z.val
  let V := connectedComponentIn (f ⁻¹' (ball q (r / 2) \ {q})) x
  have hsub : V ⊆ f ⁻¹' (ball q (r / 2) \ {q}) := connectedComponentIn_subset _ _
  have hv (z : U) : z.val ∈ V := (show z.val ∈ (U : Set D.atlas.manifold) from z.property) |> hU.le
  have hd (z : U) : 0 < ‖f z.val - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hsub (hv z)).2)
  have hl (z : U) : ‖f z.val - q‖ < r / 2 := by rw [← dist_eq_norm]; exact (hsub (hv z)).1
  obtain ⟨hhalf, hdecay⟩ := D.prescribed_half_ball_bound hQ hε hR hr hball hsmall hlocal
  have hcurv (y) (hy : y ∈ V) := hdecay y (hsub hy)
  have hconn : IsConnected (U : Set D.atlas.manifold) := by
    rw [hU]
    exact ⟨⟨x, mem_connectedComponentIn hx⟩, isPreconnected_connectedComponentIn⟩
  let _ : ConnectedSpace U := isConnected_iff_connectedSpace.mp hconn
  have hsm := D.atlas.contMDiff_radialSq q
  have hg : ContMDiff IP IR ∞ g := hsm.comp contMDiff_subtype_val
  have hgr (z : U) : g z ∈ Ioo 0 ((r / 2) ^ 2 / 2) :=
    ⟨half_pos (sq_pos_of_pos (hd z)), div_lt_div_of_pos_right
      ((sq_lt_sq₀ (hd z).le (half_pos hr.1).le).mpr (hl z)) two_pos⟩
  have hgc := compact_sqr_band (g := fun z : U ↦ ‖f z.val - q‖) (half_pos hr.1)
    (fun _ ↦ norm_nonneg _) (D.isCompact_component_radial_band hhalf hx U hU)
  have hcrit (z : U) := mvfderiv_comp_open_inclusion_eq_zero_iff hsm U z
  have hmin (z : U) (hz : mvfderiv IP g z = 0) : ∀ᶠ w in 𝓝 z, g w ≤ g z → w = z := by
    have hh := D.atlas.strict_min_radialSq_of_critical q z.val
      ((hcurv _ (hv z)).trans_lt (by linarith only [hη])) ((hcrit z).mp hz)
    filter_upwards [continuous_subtype_val.continuousAt.eventually hh] with w hw h
    exact Subtype.ext (hw h)
  rcases radial_disk_or_annulus hg hgr hgc hmin with ⟨z, _, hz, e, he, _⟩ | ⟨hreg, e, _⟩
  · refine Or.inl ⟨z, ?_, ?_, e, he⟩
    · intro w hw
      exact (sq_lt_sq₀ (hd z).le (hd w).le).mp ((div_lt_div_iff_of_pos_right two_pos).mp (hz w hw))
    · intro y hy hyz
      let w : U := ⟨y,hy⟩
      have hw : w ≠ z := fun h ↦ hyz (congrArg Subtype.val h)
      refine (D.atlas.regular_radialSq_iff q y).mpr ((hcrit w).not.mp ?_)
      intro h
      exact (hz w hw).asymm (strict_global_minimum_of_critical hg hgr hgc hmin h z (Ne.symm hw))
  · refine Or.inr ⟨?_, ⟨e⟩⟩
    intro y hy
    let z : U := ⟨y, hU.ge hy⟩
    exact (D.atlas.regular_radialSq_iff q y).mpr ((hcrit z).not.mp (hreg z))

/-- The same alternatives when disk transversality is not needed. -/
public theorem prescribed_disk_or_annulus
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε₀ B)
    (hε : ε ∈ Ioc 0 ε₀) (hR : 0 < R) (hr : r ∈ Ioc 0 (ε / R))
    (hball : ball q r ⊆ ball 0 R)
    (hsmall : Λ (ball q r \ {q}) < ENNReal.ofReal (ε ^ 2))
    (hη : η < 1 / 2)
    (hlocal : ∀ y : D.atlas.manifold, ∀ s > 0, s * R ≤ ε →
      closedBall (D.atlas.immersion y) s ⊆ ball 0 R \ Q →
      Λ (closedBall (D.atlas.immersion y) s) < ENNReal.ofReal (ε ^ 2) →
      let i := D.atlas.chosenIdx y
      Real.sqrt (chartSecondFundamentalSq (D.atlas.G i) basis (D.atlas.sheetChart i y)) * s ≤ η)
    (x : D.atlas.manifold)
    (hx : x ∈ D.atlas.immersion ⁻¹' (ball q (r / 2) \ {q}))
    (U : TopologicalSpace.Opens D.atlas.manifold)
    (hU : (U : Set D.atlas.manifold) =
      connectedComponentIn (D.atlas.immersion ⁻¹' (ball q (r / 2) \ {q})) x) :
    (∃ z : U, (∀ w : U, w ≠ z → ‖D.atlas.immersion z.val - q‖ < ‖D.atlas.immersion w.val - q‖) ∧
      ∃ e : U ≃ₜ ↥(ball (0 : ℂ) 1), (e z : ℂ) = 0) ∨
    ((∀ y ∈ connectedComponentIn (D.atlas.immersion ⁻¹' (ball q (r / 2) \ {q})) x,
      letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
      mfderiv IC IR (atlasRadialSq D.atlas q) y ≠ 0) ∧
      Nonempty (U ≃ₜ ↥(ball (0 : ℂ) 1 \ {0}))) := by
  rcases D.prescribed_disk_or_regular_annulus hQ hε hR hr hball hsmall hη hlocal x hx U hU with
    ⟨z, hm, _, e, he⟩ | ha
  · exact Or.inl ⟨z, hm, e, he⟩
  · exact Or.inr ha

end LeanGeometry.Ilmanen1995.UnconditionalShrinkerAtlasData
