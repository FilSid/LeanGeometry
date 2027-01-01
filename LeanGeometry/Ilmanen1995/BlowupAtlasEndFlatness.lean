module

public import LeanGeometry.Ilmanen1995.BlowupAtlasLemma12
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Smoothness, Properness, and Punctured-Disc Chart Compatibility on `D.atlas`
(Ilmanen 1995, Theorem 1, Step 4)

This module proves unconditional smoothness, properness over punctured annuli, and
`C^∞` compatibility of Lemma 12 punctured-disc charts on `A.manifold` in arbitrary
finite ambient dimension `E`:

1. `atlas_immersion_comp_sheetChart_symm` & `atlas_immersion_contMDiff`:
   `A.immersion : A.manifold → E` agrees with `A.G i` in every `sheetChart i` and is
   `C^∞` with respect to `atlasChartedSpaceComplex A`.
2. `isCompact_preimage_closedAnnulus`:
   For `D : UnconditionalShrinkerAtlasData M E S W ν θ Q`, `q ∈ Q`, and
   `0 < a ≤ b < 2 * r_iso q` (where `ball q (2 * r_iso q) ∩ Q = {q}`),
   `D.atlas.immersion ⁻¹' (closedBall q b \ ball q a)` is compact in `D.atlas.manifold`.
3. `atlas_proj_contMDiff`:
   For any 2-plane `L : Submodule ℝ E` with linear isometry `iso : ↥L ≃ₗᵢ[ℝ] ℂ`,
   the projected map `y ↦ iso (L.orthogonalProjectionOnto (A.immersion y))` is `C^∞`.
4. `puncturedDiscChart_mem_maximalAtlas_of_normalForm`:
   Whenever an open embedding `φ : 𝔻* → A.manifold` onto an open end `A_end` satisfies
   the Lemma 12 branch-order normal form `P_map (φ z) = c₀ + δ * z ^ κ` (`δ > 0`, `κ ≥ 1`)
   and `P_map` has injective differential on the tangent space at every point of `A_end`,
   `PunctureFilling.puncturedDiscChart hφ_emb` belongs to the `C^∞` maximal atlas of
   `(A.manifold, atlasChartedSpaceComplex A)`.
5. `regular_immersion_fderiv_injective`:
   In every `sheetChart i` of `A`, `fderiv ℝ (A.G i) a : Plane →L[ℝ] E` is injective for
   all `a ∈ A.V i`.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "𝔻*" => Set.Elem (Metric.ball (0 : ℂ) 1 \ {0})

section SmoothAtlasMaps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- In any sheet chart `i`, `A.immersion ∘ (A.sheetChart i).symm` equals `A.G i` on `A.V i`. -/
public theorem atlas_immersion_comp_sheetChart_symm
    (A : EmbeddedShrinkerChartAtlas E) (i : A.ι) [Nonempty ↥(A.V i)]
    {z : Plane} (hz : z ∈ A.V i) :
    A.immersion ((A.sheetChart i).symm z) = A.G i z := by
  rw [A.sheetChart_symm_apply i z hz]
  rfl

/-- Every sheet parametrization `A.G i` is an immersion (injective differential) on `A.V i`. -/
public theorem regular_immersion_fderiv_injective
    (A : EmbeddedShrinkerChartAtlas E) (i : A.ι) {a : Plane} (ha : a ∈ A.V i) :
    Injective (fderiv ℝ (A.G i) a) :=
  ((A.chart i).regular.2.2 a ha).2.2.1

/-- `A.immersion : A.manifold → E` is `C^∞` for the transported `ℂ`-modeled manifold structure
`atlasChartedSpaceComplex A`. -/
public theorem atlas_immersion_contMDiff (A : EmbeddedShrinkerChartAtlas E) :
    letI : ChartedSpace ℂ A.manifold := atlasChartedSpaceComplex A
    ContMDiff IC 𝓘(ℝ, E) ∞ A.immersion := by
  let _ : ChartedSpace ℂ A.manifold := atlasChartedSpaceComplex A
  have _ : IsManifold IC ∞ A.manifold := atlasIsManifoldComplex A
  intro y
  rw [contMDiffAt_iff]
  refine ⟨?_, ?_⟩
  · exact A.continuous_immersion.continuousAt
  simp only [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ]
  let i := A.chosenIdx y
  have htarget : (chartAt ℂ y).target = complexToPlaneCLE.symm '' A.V i := by
    change ((A.sheetChart i).trans complexToPlaneCLE.symm.toHomeomorph.toOpenPartialHomeomorph).target = _
    rw [OpenPartialHomeomorph.trans_target, Homeomorph.toOpenPartialHomeomorph_target,
      A.sheetChart_target]
    ext z
    simp only [mem_inter_iff, mem_univ, mem_preimage, true_and, mem_image,
      Homeomorph.toOpenPartialHomeomorph_symm_apply]
    constructor
    · intro hz; exact ⟨complexToPlaneCLE z, hz, complexToPlaneCLE.symm_apply_apply z⟩
    · rintro ⟨p, hp, rfl⟩; simpa using hp
  have hzy : chartAt ℂ y y ∈ (chartAt ℂ y).target :=
    (chartAt ℂ y).map_source (mem_chart_source ℂ y)
  have hopen_tgt : IsOpen (chartAt ℂ y).target := (chartAt ℂ y).open_target
  have heq : (A.immersion ∘ (chartAt ℂ y).symm) =ᶠ[𝓝 (chartAt ℂ y y)]
      (A.G i ∘ complexToPlaneCLE) := by
    filter_upwards [hopen_tgt.mem_nhds hzy] with z hz
    have hmem : complexToPlaneCLE z ∈ A.V i := by
      rw [htarget] at hz
      obtain ⟨p, hp, rfl⟩ := hz
      simpa using hp
    change A.immersion ((A.sheetChart i).symm (complexToPlaneCLE z)) = A.G i (complexToPlaneCLE z)
    exact atlas_immersion_comp_sheetChart_symm A i hmem
  have hp_mem : complexToPlaneCLE (chartAt ℂ y y) ∈ A.V i := by
    rw [htarget] at hzy
    obtain ⟨p, hp, hpeq⟩ := hzy
    simpa [← hpeq] using hp
  have hG_at : ContDiffAt ℝ ∞ (A.G i) (complexToPlaneCLE (chartAt ℂ y y)) :=
    (A.smooth i).contDiffAt ((A.isOpen_V i).mem_nhds hp_mem)
  exact (hG_at.comp (chartAt ℂ y y) complexToPlaneCLE.contDiff.contDiffAt).congr_of_eventuallyEq heq

/-- For any submodule `L : Submodule ℝ E` and linear isometry `iso : ↥L ≃ₗᵢ[ℝ] ℂ`, the
projected map `y ↦ iso (L.orthogonalProjectionOnto (A.immersion y))` is `C^∞` on
`(A.manifold, atlasChartedSpaceComplex A)`. -/
public theorem atlas_proj_contMDiff
    (A : EmbeddedShrinkerChartAtlas E)
    (L : Submodule ℝ E) (iso : ↥L ≃ₗᵢ[ℝ] ℂ) :
    letI : ChartedSpace ℂ A.manifold := atlasChartedSpaceComplex A
    ContMDiff IC IC ∞ (fun y : A.manifold ↦ iso (L.orthogonalProjectionOnto (A.immersion y))) := by
  let _ : ChartedSpace ℂ A.manifold := atlasChartedSpaceComplex A
  have _ : IsManifold IC ∞ A.manifold := atlasIsManifoldComplex A
  let π : E →L[ℝ] ℂ := iso.toLinearIsometry.toContinuousLinearMap.comp L.orthogonalProjectionOnto
  have hπ : ContMDiff 𝓘(ℝ, E) IC ∞ (fun x : E ↦ π x) := π.contDiff.contMDiff
  exact hπ.comp (atlas_immersion_contMDiff A)

end SmoothAtlasMaps

section ProperAnnuli

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- **Properness over closed punctured annuli**:
For any `q ∈ Q` with double-isolating radius `r_iso q` (`ball q (2 * r_iso q) ∩ Q = {q}`) and
`0 < a ≤ b < 2 * r_iso q`, the preimage `D.atlas.immersion ⁻¹' (closedBall q b \ ball q a)` is
compact in `D.atlas.manifold`. -/
public theorem isCompact_preimage_closedAnnulus
    {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    {q : E} {r_iso a b : ℝ}
    (hQ_iso2 : Metric.ball q (2 * r_iso) ∩ Q = {q})
    (ha : 0 < a) (hb : b < 2 * r_iso) :
    IsCompact (D.atlas.immersion ⁻¹' (Metric.closedBall q b \ Metric.ball q a)) := by
  have hK_compact : IsCompact (Metric.closedBall q b \ Metric.ball q a) :=
    (isCompact_closedBall q b).of_isClosed_subset
      (Metric.isClosed_closedBall.sdiff Metric.isOpen_ball) sdiff_subset
  have hK_sub : Metric.closedBall q b \ Metric.ball q a ⊆ Qᶜ := by
    intro x ⟨hxb, hxa⟩ hxQ
    have hx_ball : x ∈ Metric.ball q (2 * r_iso) :=
      Metric.closedBall_subset_ball hb hxb
    have hxq : x = q := by
      have : x ∈ Metric.ball q (2 * r_iso) ∩ Q := ⟨hx_ball, hxQ⟩
      rw [hQ_iso2] at this
      exact mem_singleton_iff.mp this
    subst hxq
    exact hxa (Metric.mem_ball_self ha)
  exact D.isCompact_preimage _ hK_compact hK_sub

end ProperAnnuli

section SmoothPuncturedDiscCompatibility

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- If `f : ℂ → ℂ` is `C^∞` at `z₀` and has injective real differential `fderiv ℝ f z₀`, then
`f` has a `C^∞` local inverse around `f z₀`. -/
private theorem exists_smooth_local_inv_of_injective_fderiv
    {f : ℂ → ℂ} {z₀ : ℂ} (hf : ContDiffAt ℝ ∞ f z₀)
    (hinj : Injective (fderiv ℝ f z₀)) :
    ∃ (e : OpenPartialHomeomorph ℂ ℂ),
      z₀ ∈ e.source ∧
      (∀ z ∈ e.source, e z = f z) ∧
      ContDiffAt ℝ ∞ (⇑e.symm) (f z₀) := by
  have hsurj : Surjective (fderiv ℝ f z₀) :=
    LinearMap.injective_iff_surjective.mp hinj
  let L : ℂ ≃L[ℝ] ℂ :=
    (LinearEquiv.ofBijective (fderiv ℝ f z₀).toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  have hfd : HasFDerivAt f (L : ℂ →L[ℝ] ℂ) z₀ :=
    (hf.differentiableAt (by simp)).hasFDerivAt
  have hsfd : HasStrictFDerivAt f (L : ℂ →L[ℝ] ℂ) z₀ :=
    hf.hasStrictFDerivAt hfd (by simp)
  let e : OpenPartialHomeomorph ℂ ℂ := hsfd.toOpenPartialHomeomorph f
  have hmem_src : z₀ ∈ e.source := hsfd.mem_toOpenPartialHomeomorph_source
  have hinv_at : ContDiffAt ℝ ∞ (⇑e.symm) (f z₀) := by
    have hlocal : ContDiffAt ℝ ∞ (hf.localInverse hfd (by simp)) (f z₀) :=
      hf.to_localInverse hfd (by simp)
    refine hlocal.congr_of_eventuallyEq ?_
    exact Filter.EventuallyEq.refl _ _
  exact ⟨e, hmem_src, fun _ _ ↦ rfl, hinv_at⟩

/-- **Smooth compatibility of Lemma 12 punctured-disc charts** (`hφ_atlas`):
Given an open embedding `φ : 𝔻* → A.manifold` onto an open set `A_end` satisfying the exact
branch-order normal form `P_map (φ z) = c₀ + δ * z ^ κ` (`δ > 0`, `κ ≥ 1`), where
`P_map y = iso (L.orthogonalProjectionOnto (A.immersion y))` has injective differential on the
tangent plane at every point of `A_end`, `PunctureFilling.puncturedDiscChart hφ_emb` belongs to
`IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ A.manifold` for `atlasChartedSpaceComplex A`. -/
public theorem puncturedDiscChart_mem_maximalAtlas_of_normalForm
    (A : EmbeddedShrinkerChartAtlas E)
    {ι : Type*} {φ : ι → 𝔻* → A.manifold} {i : ι}
    (hφ_emb : IsOpenEmbedding (φ i))
    {L : Submodule ℝ E} (iso : ↥L ≃ₗᵢ[ℝ] ℂ)
    {c₀ : ℂ} {δ : ℝ} (hδ : 0 < δ) {κ : ℕ} (hκ : 1 ≤ κ)
    (hnorm : ∀ z : 𝔻*,
      iso (L.orthogonalProjectionOnto (A.immersion (φ i z))) = c₀ + (δ : ℂ) * (z : ℂ) ^ κ)
    (hproj_inj : ∀ z : 𝔻*,
      let y := φ i z
      let j := A.chosenIdx y
      let a := A.sheetChart j y
      Injective ((L.orthogonalProjectionOnto).comp (fderiv ℝ (A.G j) a))) :
    letI : ChartedSpace ℂ A.manifold := atlasChartedSpaceComplex A
    PunctureFilling.puncturedDiscChart hφ_emb ∈ IsManifold.maximalAtlas IC ∞ A.manifold := by
  let _ : ChartedSpace ℂ A.manifold := atlasChartedSpaceComplex A
  have _ : IsManifold IC ∞ A.manifold := atlasIsManifoldComplex A
  let c := PunctureFilling.puncturedDiscChart hφ_emb
  let P_map : A.manifold → ℂ := fun y ↦ iso (L.orthogonalProjectionOnto (A.immersion y))
  let Q_map : ℂ → ℂ := fun z ↦ c₀ + (δ : ℂ) * z ^ κ
  have hQ_smooth : ContDiff ℝ ∞ Q_map :=
    contDiff_const.add (contDiff_const.mul (contDiff_id.pow κ))
  have hQ_deriv_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, deriv Q_map z ≠ 0 := by
    intro z hz
    have hzd : HasDerivAt Q_map ((δ : ℂ) * ((κ : ℂ) * z ^ (κ - 1))) z := by
      have hpow : HasDerivAt (fun w : ℂ ↦ w ^ κ) ((κ : ℂ) * z ^ (κ - 1)) z :=
        hasDerivAt_pow κ z
      simpa [Q_map] using (hpow.const_mul (δ : ℂ)).const_add c₀
    rw [hzd.deriv]
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr hδ.ne') ?_
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hκ))
      (pow_ne_zero (κ - 1) hz.2)
  have hQ_inj_fderiv : ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, Injective (fderiv ℝ Q_map z) := by
    intro z hz
    have hzd : HasDerivAt Q_map (deriv Q_map z) z :=
      (((hasDerivAt_pow κ z).const_mul (δ : ℂ)).const_add c₀).congr_deriv (by
        have := ((hasDerivAt_pow κ z).const_mul (δ : ℂ)).const_add c₀
        simp [Q_map, this.deriv])
    have hreal : fderiv ℝ Q_map z =
        (ContinuousLinearMap.mul ℝ ℂ (deriv Q_map z)) := by
      have hcd := hzd.hasFDerivAt.restrictScalars ℝ
      ext w
      simp [hcd.fderiv, mul_comm]
    rw [hreal]
    intro w₁ w₂ hw
    have hw' : deriv Q_map z * w₁ = deriv Q_map z * w₂ := hw
    exact mul_left_cancel₀ (hQ_deriv_ne z hz) hw'
  have hP_smooth : ContMDiff IC IC ∞ P_map := atlas_proj_contMDiff A L iso
  have hP_comp_c_symm : ∀ z ∈ c.target, P_map (c.symm z) = Q_map z := by
    intro z hz
    have hz' : z ∈ Metric.ball (0 : ℂ) 1 \ {0} := by
      simpa [c, PunctureFilling.puncturedDiscChart_target] using hz
    change P_map ((PunctureFilling.puncturedDiscChart hφ_emb).symm (⟨z, hz'⟩ : 𝔻*)) = Q_map z
    rw [PunctureFilling.puncturedDiscChart_symm_apply]
    exact hnorm ⟨z, hz'⟩
  have hP_comp_c : ∀ y ∈ c.source, Q_map (c y) = P_map y := by
    intro y hy
    have hct : c y ∈ c.target := c.map_source hy
    have := hP_comp_c_symm (c y) hct
    rw [c.left_inv hy] at this
    exact this.symm
  have hfwd : ContMDiffOn IC IC ∞ c c.source := by
    intro y hy
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hz_mem : c y ∈ Metric.ball (0 : ℂ) 1 \ {0} := by
      have := c.map_source hy
      simpa [c, PunctureFilling.puncturedDiscChart_target] using this
    obtain ⟨eQ, hzeQ, hQ_eq, hQ_inv_at⟩ :=
      exists_smooth_local_inv_of_injective_fderiv
        (hQ_smooth.contDiffAt (x := c y)) (hQ_inj_fderiv (c y) hz_mem)
    have hPQ : Q_map (c y) = P_map y := hP_comp_c y hy
    have hc_eq : c =ᶠ[𝓝 y] (eQ.symm ∘ P_map) := by
      have hc_cont : ContinuousAt c y := c.continuousAt hy
      filter_upwards [c.open_source.mem_nhds hy, hc_cont.preimage_mem_nhds (eQ.open_source.mem_nhds hzeQ)]
        with y' hy'_src hy'_eQ
      have : eQ (c y') = P_map y' := by
        rw [hQ_eq (c y') hy'_eQ, hP_comp_c y' hy'_src]
      simp only [Function.comp_apply, ← this, eQ.left_inv hy'_eQ]
    have hsymm_at : ContMDiffAt IC IC ∞ (⇑eQ.symm) (P_map y) :=
      (hPQ ▸ hQ_inv_at).contMDiffAt
    exact (hsymm_at.comp y (hP_smooth y)).congr_of_eventuallyEq hc_eq
  have hinv : ContMDiffOn IC IC ∞ c.symm c.target := by
    intro z hz
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hz' : z ∈ Metric.ball (0 : ℂ) 1 \ {0} := by
      simpa [c, PunctureFilling.puncturedDiscChart_target] using hz
    let y := c.symm z
    have hyeq : y = φ i ⟨z, hz'⟩ := by
      change (PunctureFilling.puncturedDiscChart hφ_emb).symm (⟨z, hz'⟩ : 𝔻*) = φ i ⟨z, hz'⟩
      exact PunctureFilling.puncturedDiscChart_symm_apply hφ_emb ⟨z, hz'⟩
    let ch := chartAt ℂ y
    let P_loc : ℂ → ℂ := P_map ∘ ch.symm
    let w₀ : ℂ := ch y
    have hw₀_tgt : w₀ ∈ ch.target := ch.map_source (mem_chart_source ℂ y)
    have hP_loc_sm : ContDiffAt ℝ ∞ P_loc w₀ := by
      have := (contMDiffAt_iff.mp (hP_smooth y)).2
      simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        contDiffWithinAt_univ, P_loc, ch, w₀] using this
    have hP_loc_inj : Injective (fderiv ℝ P_loc w₀) := by
      let j := A.chosenIdx y
      have hheq : P_loc =ᶠ[𝓝 w₀]
          (fun w ↦ iso (L.orthogonalProjectionOnto (A.G j (complexToPlaneCLE w)))) := by
        filter_upwards [ch.open_target.mem_nhds hw₀_tgt] with w hw
        have hp_mem : complexToPlaneCLE w ∈ A.V j := by
          change w ∈ ((A.sheetChart j).trans complexToPlaneCLE.symm.toHomeomorph.toOpenPartialHomeomorph).target at hw
          rw [OpenPartialHomeomorph.trans_target, Homeomorph.toOpenPartialHomeomorph_target,
            A.sheetChart_target] at hw
          simpa using hw.2
        change P_map ((A.sheetChart j).symm (complexToPlaneCLE w)) = _
        simp only [P_map, atlas_immersion_comp_sheetChart_symm A j hp_mem]
      have hmem_a : complexToPlaneCLE w₀ ∈ A.V j := by
        change w₀ ∈ ((A.sheetChart j).trans complexToPlaneCLE.symm.toHomeomorph.toOpenPartialHomeomorph).target at hw₀_tgt
        rw [OpenPartialHomeomorph.trans_target, Homeomorph.toOpenPartialHomeomorph_target,
          A.sheetChart_target] at hw₀_tgt
        simpa using hw₀_tgt.2
      have hG_diff : DifferentiableAt ℝ (A.G j) (complexToPlaneCLE w₀) :=
        ((A.smooth j).contDiffAt ((A.isOpen_V j).mem_nhds hmem_a)).differentiableAt (by simp)
      let π : E →L[ℝ] ℂ := iso.toLinearIsometry.toContinuousLinearMap.comp L.orthogonalProjectionOnto
      have hfd_eq : fderiv ℝ P_loc w₀ =
          (π.comp (fderiv ℝ (A.G j) (complexToPlaneCLE w₀))).comp complexToPlaneCLE.toContinuousLinearMap := by
        rw [hheq.fderiv_eq]
        exact ((π.hasFDerivAt.comp _ hG_diff.hasFDerivAt).comp w₀ complexToPlaneCLE.hasFDerivAt).fderiv
      rw [hfd_eq]
      have ha_eq : complexToPlaneCLE w₀ = A.sheetChart j y := by
        change complexToPlaneCLE (complexToPlaneCLE.symm (A.sheetChart j y)) = A.sheetChart j y
        exact complexToPlaneCLE.apply_symm_apply _
      have hinj1 : Injective ((L.orthogonalProjectionOnto).comp (fderiv ℝ (A.G j) (complexToPlaneCLE w₀))) := by
        rw [ha_eq]
        have := hproj_inj ⟨z, hz'⟩
        change Injective ((L.orthogonalProjectionOnto).comp (fderiv ℝ (A.G (A.chosenIdx (φ i ⟨z, hz'⟩))) (A.sheetChart (A.chosenIdx (φ i ⟨z, hz'⟩)) (φ i ⟨z, hz'⟩)))) at this
        have hspec : ∀ (y₁ y₂ : A.manifold), y₁ = y₂ →
            Injective ((L.orthogonalProjectionOnto).comp (fderiv ℝ (A.G (A.chosenIdx y₁)) (A.sheetChart (A.chosenIdx y₁) y₁))) →
            Injective ((L.orthogonalProjectionOnto).comp (fderiv ℝ (A.G (A.chosenIdx y₂)) (A.sheetChart (A.chosenIdx y₂) y₂))) := by
          intro y₁ y₂ h h1; subst h; exact h1
        exact hspec _ _ hyeq.symm this
      intro u₁ u₂ hu
      have h1 : iso (L.orthogonalProjectionOnto (fderiv ℝ (A.G j) (complexToPlaneCLE w₀) (complexToPlaneCLE u₁))) =
          iso (L.orthogonalProjectionOnto (fderiv ℝ (A.G j) (complexToPlaneCLE w₀) (complexToPlaneCLE u₂))) := hu
      have h2 := iso.injective h1
      exact complexToPlaneCLE.injective (hinj1 h2)
    obtain ⟨eP, hw₀eP, hP_eq, hP_inv_at⟩ :=
      exists_smooth_local_inv_of_injective_fderiv hP_loc_sm hP_loc_inj
    have hch_symm_eq : ch ∘ c.symm =ᶠ[𝓝 z] (eP.symm ∘ Q_map) := by
      have hcs_cont : ContinuousAt c.symm z := c.symm.continuousAt hz
      have hch_cs_cont : ContinuousAt (ch ∘ c.symm) z :=
        (ch.continuousAt (mem_chart_source ℂ y)).comp hcs_cont
      filter_upwards [c.open_target.mem_nhds hz,
        hcs_cont.preimage_mem_nhds (ch.open_source.mem_nhds (mem_chart_source ℂ y)),
        hch_cs_cont.preimage_mem_nhds (eP.open_source.mem_nhds hw₀eP)]
        with z' hz'_tgt hz'_ch hz'_eP
      have h1 : eP (ch (c.symm z')) = Q_map z' := by
        rw [hP_eq (ch (c.symm z')) hz'_eP]
        change P_map (ch.symm (ch (c.symm z'))) = Q_map z'
        rw [ch.left_inv hz'_ch, hP_comp_c_symm z' hz'_tgt]
      change ch (c.symm z') = eP.symm (Q_map z')
      rw [← h1]
      exact (eP.left_inv hz'_eP).symm
    have hP_eq_Q : P_loc w₀ = Q_map z := by
      change P_map (ch.symm (ch y)) = Q_map z
      rw [ch.left_inv (mem_chart_source ℂ y), hP_comp_c_symm z hz]
    have hcont_diff_comp : ContDiffAt ℝ ∞ (ch ∘ c.symm) z :=
      ((hP_eq_Q ▸ hP_inv_at).comp z
        (hQ_smooth.contDiffAt (x := z))).congr_of_eventuallyEq hch_symm_eq
    rw [contMDiffAt_iff]
    exact ⟨c.symm.continuousAt hz, by
      simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        contDiffWithinAt_univ] using hcont_diff_comp⟩
  exact puncturedDiscChart_mem_maximalAtlas_of_atlas A hφ_emb hfwd hinv

end SmoothPuncturedDiscCompatibility

end LeanGeometry.Ilmanen1995
