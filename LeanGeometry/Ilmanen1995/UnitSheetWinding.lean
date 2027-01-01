module

public import LeanGeometry.Ilmanen1995.BoundedSliceLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Winding without assumed angle, length, or level parametrization

Ilmanen (1995), Lemma 12, pp. 26–27. On a compact spherical level,
the moving normal bound ensures regularity. A uniform unit-sheet scale
then excludes long traversals. This yields a tangent plane, nonzero
integer winding, exact material ray counts and a quadratic length error.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Manifold InnerProductSpace

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "basis" => Module.Basis.finTwoProd ℝ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {q : E} {s a : ℝ}

/-- Small normal height alone implies regularity of the spherical cut in
the original real atlas. -/
public theorem EmbeddedShrinkerChartAtlas.radialSq_regular_of_normal_height
    (A : EmbeddedShrinkerChartAtlas E) (y : A.manifold)
    (h : A.annularNormalHeight q y < ‖A.immersion y - q‖) :
    mfderiv IP IR (atlasRadialSq A q) y ≠ 0 := by
  let f := fun z : E ↦ ‖z - q‖ ^ 2 / 2
  let z := A.immersion y
  have hd : HasFDerivAt f (innerSL ℝ (z - q)) z := by
    have h0 := (((hasFDerivAt_id (𝕜 := ℝ) z).sub_const q).norm_sq).mul_const (1/2 : ℝ)
    have hfn : (fun w : E ↦ ‖id w - q‖^2 * (1/2 : ℝ)) = f := by
      funext w; dsimp [f]; ring
    rw [hfn] at h0
    convert h0 using 1
    ext v
    simp [two_smul]
    ring
  intro hz
  have he := mfderiv_comp (f := A.immersion) (g := f) y hd.differentiableAt.mdifferentiableAt
    (A.contMDiff_immersion.mdifferentiableAt (by simp))
  change mfderiv IP IR (f ∘ A.immersion) y = 0 at hz
  rw [hz, mfderiv_eq_fderiv, hd.fderiv] at he
  have hn : z - q ∈ TauCeti.normalSubspace IP A.immersion y := by
    apply TauCeti.mem_normalSubspace_iff.mpr
    intro v
    exact (DFunLike.congr_fun he v).symm
  unfold annularNormalHeight at h
  rw [Submodule.starProjection_eq_self_iff.mpr hn] at h
  exact lt_irrefl _ h

/-- Uniform estimates on every regular traversal inside a specified
material region. The reference plane may depend on the traversal. -/
@[expose] public def EmbeddedShrinkerChartAtlas.HasBoundedTraversalWindings
    (A : EmbeddedShrinkerChartAtlas E) (q : E) (s K a b : ℝ) (C : Set A.manifold) : Prop :=
  (∀ y ∈ C, ‖A.immersion y - q‖ = s → A.annularNormalHeight q y ≤ a * s) ∧
  ∀ (γ : ℝ → A.manifold) (U : Set A.manifold), ContMDiff IR IP ∞ γ →
    Periodic γ (2 * Real.pi) → (∀ t, Injective (mfderiv IR IP γ t)) →
    BijOn γ (Ioc 0 (2 * Real.pi)) U → (∀ t, γ t ∈ C) → (∀ t, ‖A.immersion (γ t) - q‖ = s) →
    (∫ t in (0 : ℝ)..(2 * Real.pi), ‖deriv (A.immersion ∘ γ) t‖) ≤ K * s ∧
    ∃ (P : Submodule ℝ E) (e : P ≃ₗᵢ[ℝ] ℂ) (k : ℤ),
      Pᗮ = TauCeti.normalSubspace IP A.immersion (γ 0) ∧
      HasSliceWinding A.immersion U q (sliceProjection e) s (2 * Real.pi)
        (2 * ((a + b)^2 + b^2)) γ k

namespace UnconditionalShrinkerAtlasData

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [BorelSpace M] [MeasurableSpace E] [BorelSpace E] {S : ℕ → ProperImmersedSurfaceSlice M E}
    {ν : ℝ → Measure E} {Q : Set E} {θ : E → ℝ} {W : Measure (SurfaceVarifoldPoint E)}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    {C K : ℝ} {N : ℕ}

/-- Estimate any regular periodic traversal. Other components of the
punctured ball are allowed to have radial critical points. -/
public theorem hasBoundedTraversalWindings_of_unit_sheets (B : Set D.atlas.manifold)
    (hW : surfaceVarifoldMass W = ν (-1))
    (hs : 0 < s)
    (ha : 0 ≤ a)
    (hn : ∀ y ∈ B, ‖D.atlas.immersion y - q‖ = s → D.atlas.annularNormalHeight q y ≤ a * s)
    (hC : 0 ≤ C)
    (hcurv : ∀ y, ‖D.atlas.immersion y - q‖ = s → let i := D.atlas.chosenIdx y
      Real.sqrt (chartSecondFundamentalSq (D.atlas.G i) basis (D.atlas.sheetChart i y)) ≤ C)
    (hK : (N : ℝ) ^ 2 * (2 * Real.pi + 1) ≤ K)
    (hsmall : a + 8 * C * (K * s) ≤ 1 / 8)
    (hwin : ∀ y, ‖D.atlas.immersion y - q‖ = s → let p := D.atlas.immersion y
      ∃ (r w δ : ℝ) (m : ℕ) (V : Fin m → Measure (SurfaceVarifoldPoint E)),
        m ≤ N ∧ HasUniformSheetEstimates S W θ p w r δ V ∧ 0 < w ∧ δ ≤ 1/2 ∧
          4 * ((a + 8 * C * (K * s)) * s) < r / 102400 / 2) :
    D.atlas.HasBoundedTraversalWindings q s K a (8 * C * (K * s)) B := by
  let b := 8 * C * (K * s)
  have hK0 := (by positivity : 0 ≤ (N : ℝ)^2 * (2 * Real.pi + 1)).trans hK
  have hb : 0 ≤ b := by unfold b; positivity
  change a + b ≤ 1 / 8 at hsmall
  refine ⟨hn, fun γ U hγ hp hi hbij hmem hr ↦ ?_⟩
  have hv (t) : deriv (D.atlas.immersion ∘ γ) t ≠ 0 := by
    let B : Plane →L[ℝ] E := mfderiv IP 𝓘(ℝ, E) D.atlas.immersion (γ t)
    let H : ℝ →L[ℝ] Plane := mfderiv IR IP γ t
    have hd : deriv (D.atlas.immersion ∘ γ) t = B (H 1) := by
      have hc := mfderiv_comp t (D.atlas.contMDiff_immersion.mdifferentiableAt (by simp))
        (hγ.mdifferentiableAt (by simp))
      rw [mfderiv_eq_fderiv] at hc
      exact DFunLike.congr_fun hc (1 : ℝ)
    intro hz
    have hu : H 1 = H 0 := D.atlas.injective_mfderiv_immersion (γ t)
      (show B (H 1) = B (H 0) from hd.symm.trans (hz.trans (by simp)))
    exact one_ne_zero (show (1 : ℝ) = 0 from hi t hu)
  have hl := D.length_le_of_unit_sheets hW hγ Real.two_pi_pos.le hbij.injOn
    (fun t _ ↦ hv t) hs hr ha (fun t _ ↦ hn _ (hmem t) (hr t)) hC (fun t _ ↦ hcurv _ (hr t))
    hK hsmall (fun t _ ↦ hwin _ (hr t))
  obtain ⟨P, hP, ⟨e⟩⟩ := D.atlas.exists_sliceProjection (γ 0)
  have hv' := ((contMDiff_iff_contDiff.mp
    (D.atlas.contMDiff_immersion.comp hγ)).continuous_deriv (by simp)).norm
  have ht (t) : ‖Pᗮ.starProjection -
      (TauCeti.normalSubspace IP D.atlas.immersion (γ t)).starProjection‖ ≤ b := by
    obtain ⟨n, hn'⟩ := existsUnique_sub_zsmul_mem_Ioc Real.two_pi_pos t 0
    rw [zero_add] at hn'
    let u := t - n • (2 * Real.pi)
    have hu : u ∈ Ioc 0 (2 * Real.pi) := hn'.1
    have h : γ u = γ t := (hp.zsmul n).sub_eq t
    rw [← h, congrArg (fun U : Submodule ℝ E ↦ U.starProjection) hP, norm_sub_rev]
    refine (D.atlas.normalProjection_sub_le_length hγ hu.1.le
      (fun t' _ ↦ hcurv _ (hr t'))).trans ?_
    exact mul_le_mul_of_nonneg_left
      ((intervalIntegral.integral_mono_interval le_rfl hu.1.le hu.2
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (hv'.intervalIntegrable _ _)).trans hl)
      (by positivity)
  have hh : (a + b)^2 + b^2 ≤ 1/2 := by
    linarith only [pow_le_pow_left₀ (add_nonneg ha hb) hsmall 2,
      pow_le_pow_left₀ hb (show b ≤ 1/8 by linarith) 2]
  obtain ⟨k, hk⟩ := exists_hasSliceWinding_of_normal_height e D.atlas.contMDiff_immersion
    D.atlas.injective_mfderiv_immersion hγ hp Real.two_pi_pos hi hbij hs hr hh
    (fun t ↦ hn _ (hmem t) (hr t)) ht
  exact ⟨hl, P, e, k, hP, hk⟩

/-- The length bound forces small tilt everywhere on each level component.
Together with the normal-height bound it gives winding and ray counts over
the actual initial tangent plane, without a separate tilt hypothesis. -/
public theorem exists_winding_of_unit_sheets
    (hW : surfaceVarifoldMass W = ν (-1))
    (hs : 0 < s) (hcomp : IsCompact (D.atlas.immersion ⁻¹' sphere q s))
    (ha : 0 ≤ a)
    (hn : ∀ y, ‖D.atlas.immersion y - q‖ = s → D.atlas.annularNormalHeight q y ≤ a * s)
    (hC : 0 ≤ C)
    (hcurv : ∀ y, ‖D.atlas.immersion y - q‖ = s → let i := D.atlas.chosenIdx y
      Real.sqrt (chartSecondFundamentalSq (D.atlas.G i) basis (D.atlas.sheetChart i y)) ≤ C)
    (hK : (N : ℝ) ^ 2 * (2 * Real.pi + 1) ≤ K)
    (hsmall : a + 8 * C * (K * s) ≤ 1 / 8)
    (hwin : ∀ y, ‖D.atlas.immersion y - q‖ = s → let p := D.atlas.immersion y
      ∃ (r w δ : ℝ) (m : ℕ) (V : Fin m → Measure (SurfaceVarifoldPoint E)),
        m ≤ N ∧ HasUniformSheetEstimates S W θ p w r δ V ∧ 0 < w ∧ δ ≤ 1/2 ∧
          4 * ((a + 8 * C * (K * s)) * s) < r / 102400 / 2) :
    let L := {y // atlasRadialSq D.atlas q y = s ^ 2 / 2}
    let b := 8 * C * (K * s)
    Finite (ConnectedComponents L) ∧ ∀ c : ConnectedComponents L,
      ∃ (γ : ℝ → D.atlas.manifold) (P : Submodule ℝ E) (e : P ≃ₗᵢ[ℝ] ℂ) (k : ℤ),
        ContMDiff IR IP ∞ γ ∧ Pᗮ = TauCeti.normalSubspace IP D.atlas.immersion (γ 0) ∧
        (∫ t in (0 : ℝ)..(2 * Real.pi), ‖deriv (D.atlas.immersion ∘ γ) t‖) ≤ K * s ∧
        HasSliceWinding D.atlas.immersion (levelComponent c) q (sliceProjection e) s
          (2 * Real.pi) (2 * ((a + b)^2 + b^2)) γ k := by
  intro L b
  have htrav' := D.hasBoundedTraversalWindings_of_unit_sheets univ hW hs ha
    (fun y _ ↦ hn y) hC hcurv hK hsmall hwin
  have hK0 := (by positivity : 0 ≤ (N : ℝ)^2 * (2 * Real.pi + 1)).trans hK
  have hb : 0 ≤ b := by unfold b; positivity
  change a + b ≤ 1 / 8 at hsmall
  have hf : ContMDiff IP IR ∞ (atlasRadialSq D.atlas q) := by
    have hu : ContMDiff IP 𝓘(ℝ, E) ∞ (fun y ↦ D.atlas.immersion y - q) :=
      D.atlas.contMDiff_immersion.sub contMDiff_const
    exact ((contDiff_norm_sq ℝ).div_const 2).contMDiff.comp hu
  have he (y) : atlasRadialSq D.atlas q y = s ^ 2 / 2 ↔ ‖D.atlas.immersion y - q‖ = s := by
    rw [atlasRadialSq, div_left_inj₀ (by norm_num : (2:ℝ) ≠ 0)]
    exact sq_eq_sq₀ (norm_nonneg _) hs.le
  have hcomp' : IsCompact {y | atlasRadialSq D.atlas q y = s ^ 2 / 2} := by
    have he' : {y | atlasRadialSq D.atlas q y = s ^ 2 / 2} = D.atlas.immersion ⁻¹' sphere q s := by
      ext y
      simp only [mem_ofPred_eq, mem_preimage, mem_sphere, dist_eq_norm, he]
    rwa [he']
  have hreg (y) (hy : atlasRadialSq D.atlas q y = s ^ 2 / 2) :
      mfderiv IP IR (atlasRadialSq D.atlas q) y ≠ 0 := by
    have hr := (he _).mp hy
    refine D.atlas.radialSq_regular_of_normal_height y ((hn y hr).trans_lt ?_)
    rw [hr]
    exact mul_lt_of_lt_one_left hs (by linarith)
  obtain ⟨hfin, htrav⟩ := exists_regular_level_traversal hf hcomp' hreg
  refine ⟨hfin, fun c ↦ ?_⟩
  obtain ⟨γ, hγ, hp, hi, hbij, hmem⟩ := htrav c
  have hr (t) : ‖D.atlas.immersion (γ t) - q‖ = s := by
    obtain ⟨z, _, hz⟩ := hmem t
    rw [← hz]
    exact (he _).mp z.property
  obtain ⟨hl, P, e, k, hP, hk⟩ :=
    htrav'.2 γ _ hγ hp hi hbij (fun _ ↦ mem_univ _) hr
  exact ⟨γ, P, e, k, hγ, hP, hl, hk⟩

end UnconditionalShrinkerAtlasData
end LeanGeometry.Ilmanen1995
