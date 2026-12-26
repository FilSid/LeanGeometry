module

public import LeanGeometry.Ilmanen1995.BlowupAtlasEndClosure7
public import LeanGeometry.Ilmanen1995.BlowupChartAtlasOverlap
public import LeanGeometry.Ilmanen1995.EmbeddedEndAnnuliClosure2
public import LeanGeometry.Ilmanen1995.EmbeddedEndAnnuliClosure4
public import LeanGeometry.Ilmanen1995.EmbeddedEndAnnuliClosure6
public import LeanGeometry.Ilmanen1995.EmbeddedEndAnnuliClosure9
public import LeanGeometry.Ilmanen1995.EmbeddedEndAnnuliClosure10
public import LeanGeometry.Ilmanen1995.EmbeddedEndDecompositionClosure
public import LeanGeometry.Ilmanen1995.EmbeddedEndSingleSheet
public import LeanGeometry.Ilmanen1995.EmbeddedEndSinglePlaneCone
public import LeanGeometry.Ilmanen1995.GaussianBlowupNestedCuts
import all LeanGeometry.Ilmanen1995.BlowupAtlasEndClosure5
import all LeanGeometry.Ilmanen1995.BlowupAtlasEndClosure6
import all LeanGeometry.Ilmanen1995.EmbeddedEndAnnuliClosure6
import all LeanGeometry.Ilmanen1995.EmbeddedEndAnnuliClosure9
import all LeanGeometry.Ilmanen1995.EmbeddedEndDecompositionClosure
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Theorem 2 Single-Sheet End & Punctured Decomposition Closure

Proves `unconditional_hasEmbeddedPuncturedDecomposition_of_single_plane` and
`unconditional_embedded_blowup_smooth_everywhere_of_single_plane` in `dim E = 3`,
parameterized only by the single-plane spatial tangent property `hSinglePlane`.

Architecture:
1. **Rescaling & connectedness helpers**: scale invariance of `P₀.markedArea`,
   connectedness of punctured discs and annuli in `𝔻*`.
2. **Uniform tilt flatness along a single-plane tangent sequence**: combines
   `height_flatness_of_single_plane_tangent`,
   `eventually_macro_unit_components_weak_along_seq`,
   `mem_closure_interior_of_finite_closed_cover`,
   `exists_secant_sequence_of_mem_interior`, and
   `operator_tilt_le_of_height_estimate`.
3. **Connected proper local-graph covering over a planar annulus**:
   local `C^1` graph inversion, evenly covered neighborhoods, path lifting,
   homotopy invariance of lifted circle endpoints, `winding_eq_one_of_embedded_plane_lift`,
   `card_le_one_of_connected_subset_meets_all`, and the global `η`-Lipschitz
   height-difference bound.
4. **Puncture-filling approaching component decomposition & Theorem 2 assembly**:
   uses `exists_unconditional_shrinker_chart_atlas` and
   `BlowupAtlasEndClosure7.unconditional_theorem1_punctureFilling` so every
   approaching component `A_comp k` is the image of a single punctured-disc end
   `φ i_k` with exact radial formula, guaranteeing connectedness of every radial
   sub-annulus and closing `HasSingleGraphAnnuli` and `HasEmbeddedPuncturedDecomposition`.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set Topology TauCeti ProperImmersedSurfaceSlice
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold NNReal Real Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)
local notation "chartVectors" => fun (g : Plane → _) z i ↦ fderiv ℝ g z (frame i)
local notation "𝔻*" => Set.Elem (Metric.ball (0 : ℂ) 1 \ {0})

/-! ## Section 1: Rescaling, Plane Mass & Complex Annulus Connectedness Helpers -/

section BasicHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- Composition rule for `parabolicSurfaceVarifoldRescale` at the same center `q`. -/
private theorem parabolicSurfaceVarifoldRescale_mul
    (q : E) {r c : ℝ} (hr : 0 < r) (hc : 0 < c) (W : Measure (SurfaceVarifoldPoint E)) :
    parabolicSurfaceVarifoldRescale q (c * r) W =
      parabolicSurfaceVarifoldRescale (0 : E) c (parabolicSurfaceVarifoldRescale q r W) := by
  let g₁ : SurfaceVarifoldPoint E → SurfaceVarifoldPoint E := fun p ↦ (r⁻¹ • (p.1 - q), p.2)
  let g₂ : SurfaceVarifoldPoint E → SurfaceVarifoldPoint E := fun p ↦ (c⁻¹ • (p.1 - 0), p.2)
  let g : SurfaceVarifoldPoint E → SurfaceVarifoldPoint E :=
    fun p ↦ ((c * r)⁻¹ • (p.1 - q), p.2)
  have hg₁ : Measurable g₁ :=
    (((continuous_fst.sub continuous_const).const_smul r⁻¹).prodMk continuous_snd).measurable
  have hg₂ : Measurable g₂ :=
    (((continuous_fst.sub continuous_const).const_smul c⁻¹).prodMk continuous_snd).measurable
  have hcomp : g₂ ∘ g₁ = g := by
    funext ⟨x, P⟩
    ext
    · change c⁻¹ • (r⁻¹ • (x - q) - 0) = (c * r)⁻¹ • (x - q)
      rw [sub_zero, smul_smul, mul_inv_rev, mul_comm]
    · rfl
  change ENNReal.ofReal ((c * r)⁻¹ ^ 2) • Measure.map g W =
    ENNReal.ofReal (c⁻¹ ^ 2) • Measure.map g₂ (ENNReal.ofReal (r⁻¹ ^ 2) • Measure.map g₁ W)
  rw [Measure.map_smul _ hg₂.aemeasurable, Measure.map_map hg₂ hg₁, hcomp, smul_smul,
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 2
  field_simp [hr.ne', hc.ne']

/-- Pushing forward a vague limit under a fixed positive spatial rescaling `0 < c`. -/
private theorem vagueMeasureTendsto_parabolicSurfaceVarifoldRescale_mul
    {W C_W : Measure (SurfaceVarifoldPoint E)}
    {q : E} {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) {c : ℝ} (hc : 0 < c)
    (ht : VagueMeasureTendsto (fun n ↦ parabolicSurfaceVarifoldRescale q (r n) W) atTop C_W) :
    VagueMeasureTendsto (fun n ↦ parabolicSurfaceVarifoldRescale q (c * r n) W) atTop
      (parabolicSurfaceVarifoldRescale (0 : E) c C_W) := by
  intro f hfc hfk
  let g : SurfaceVarifoldPoint E → SurfaceVarifoldPoint E := fun p ↦ (c⁻¹ • (p.1 - 0), p.2)
  let e : SurfaceVarifoldPoint E ≃ₜ SurfaceVarifoldPoint E :=
    (Homeomorph.smulOfNeZero c⁻¹ (inv_ne_zero hc.ne')).prodCongr (Homeomorph.refl _)
  have he_eq : ∀ p, e p = g p := fun ⟨x, P⟩ ↦ by
    ext
    · change c⁻¹ • x = c⁻¹ • (x - 0); rw [sub_zero]
    · rfl
  have hg_cont : Continuous g := by
    simpa only [← funext he_eq] using e.continuous
  have hcomp_cont : Continuous (f ∘ g) := hfc.comp hg_cont
  have hcomp_supp : HasCompactSupport (f ∘ g) := by
    have h1 : f ∘ g = f ∘ e := funext fun p ↦ congrArg f (he_eq p).symm
    rw [h1]
    exact hfk.comp_homeomorph e
  have hscale_int : ∀ (V : Measure (SurfaceVarifoldPoint E)),
      ∫ p, f p ∂(parabolicSurfaceVarifoldRescale (0 : E) c V) =
        (c⁻¹ ^ 2) * ∫ p, (f ∘ g) p ∂V := by
    intro V
    change ∫ p, f p ∂(ENNReal.ofReal (c⁻¹ ^ 2) • Measure.map g V) = _
    rw [integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul,
      integral_map hg_cont.measurable.aemeasurable hfc.aestronglyMeasurable]
    rfl
  have hlim := (ht (f ∘ g) hcomp_cont hcomp_supp).const_mul (c⁻¹ ^ 2)
  rw [hscale_int C_W]
  refine hlim.congr' ?_
  filter_upwards with n
  rw [parabolicSurfaceVarifoldRescale_mul q (hr n) hc W, hscale_int]

/-- A single 2-plane varifold `(N₀ : ℝ≥0∞) • P₀.markedArea` is invariant under
centered positive spatial rescaling. -/
private theorem parabolicSurfaceVarifoldRescale_single_plane
    (P₀ : SurfacePlane E) (N₀ : ℕ) {c : ℝ} (hc : 0 < c) :
    parabolicSurfaceVarifoldRescale (0 : E) c ((N₀ : ℝ≥0∞) • P₀.markedArea) =
      (N₀ : ℝ≥0∞) • P₀.markedArea := by
  let g : SurfaceVarifoldPoint E → SurfaceVarifoldPoint E := fun p ↦ (c⁻¹ • (p.1 - 0), p.2)
  have hg : Measurable g :=
    (((continuous_fst.sub continuous_const).const_smul c⁻¹).prodMk continuous_snd).measurable
  have hsmul : Measurable (fun x : E ↦ c⁻¹ • x) := (continuous_id.const_smul c⁻¹).measurable
  have hpair : Measurable (fun x : E ↦ (x, P₀)) := measurable_id.prodMk measurable_const
  change ENNReal.ofReal (c⁻¹ ^ 2) • Measure.map g ((N₀ : ℝ≥0∞) • P₀.markedArea) = _
  rw [Measure.map_smul _ hg.aemeasurable, smul_comm, SurfacePlane.markedArea,
    Measure.map_map hg hpair]
  have hcomp : g ∘ (fun x : E ↦ (x, P₀)) = (fun x : E ↦ (x, P₀)) ∘ (fun x : E ↦ c⁻¹ • x) := by
    funext x; simp [g]
  rw [hcomp, ← Measure.map_map hpair hsmul, ← Measure.map_smul _ hpair.aemeasurable]
  congr 2
  ext S hS
  rw [smul_apply, smul_eq_mul, Measure.map_apply hsmul hS]
  change ENNReal.ofReal (c⁻¹ ^ 2) *
      ((μHE[2] : Measure E).restrict {x : E | P₀.val x = x}) ((fun x : E ↦ c⁻¹ • x) ⁻¹' S) =
    ((μHE[2] : Measure E).restrict {x : E | P₀.val x = x}) S
  rw [Measure.restrict_apply (hS.preimage hsmul), Measure.restrict_apply hS]
  have hpre_plane : (fun x : E ↦ c⁻¹ • x) ⁻¹' S ∩ {x : E | P₀.val x = x} =
      (fun x : E ↦ c • x) '' (S ∩ {x : E | P₀.val x = x}) := by
    ext y
    constructor
    · rintro ⟨hyS, hyP⟩
      refine ⟨c⁻¹ • y, ⟨hyS, ?_⟩, smul_inv_smul₀ hc.ne' y⟩
      change P₀.val (c⁻¹ • y) = c⁻¹ • y
      rw [map_smul]
      exact congrArg (c⁻¹ • ·) hyP
    · rintro ⟨z, ⟨hzS, hzP⟩, rfl⟩
      refine ⟨by simpa [inv_smul_smul₀ hc.ne'] using hzS, ?_⟩
      change P₀.val (c • z) = c • z
      rw [map_smul]
      exact congrArg (c • ·) hzP
  rw [hpre_plane, Measure.euclideanHausdorffMeasure_def, smul_apply, smul_apply,
    ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul, Set.image_smul,
    Measure.hausdorffMeasure_smul₀ (by positivity) hc.ne']
  have hsmul_c : (↑(‖c‖₊ ^ ((2 : ℕ) : ℝ)) : ℝ≥0∞) = ENNReal.ofReal (c ^ 2) := by
    rw [NNReal.rpow_natCast, ENNReal.coe_pow,
      ← ENNReal.ofReal_coe_nnreal, Real.nnNorm_of_nonneg hc.le, NNReal.coe_mk,
      ENNReal.ofReal_pow hc.le]
  rw [ENNReal.smul_def, smul_eq_mul, hsmul_c]
  have hmul : ENNReal.ofReal (c⁻¹ ^ 2) * ENNReal.ofReal (c ^ 2) = 1 := by
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    have h1 : c⁻¹ ^ 2 * c ^ 2 = 1 := by field_simp [hc.ne']
    rw [h1, ENNReal.ofReal_one]
  rw [mul_left_comm (ENNReal.ofReal (c⁻¹ ^ 2)), ← mul_assoc (ENNReal.ofReal (c⁻¹ ^ 2)), hmul, one_mul]

/-- Exact ball mass of `(N₀ : ℝ≥0∞) • P₀.markedArea` centered at any point `x₀` in `P₀`. -/
private theorem surfaceVarifoldMass_single_plane_ball
    (P₀ : SurfacePlane E) (N₀ : ℕ) {x₀ : E} (hx₀ : P₀.val x₀ = x₀) {s : ℝ} (hs : 0 ≤ s) :
    surfaceVarifoldMass ((N₀ : ℝ≥0∞) • P₀.markedArea) (ball x₀ s) =
      ENNReal.ofReal ((N₀ : ℝ) * Real.pi * s ^ 2) := by
  have hpair : Measurable (fun x : E ↦ (x, P₀)) := measurable_id.prodMk measurable_const
  rw [surfaceVarifoldMass, Measure.map_smul _ measurable_fst.aemeasurable,
    SurfacePlane.markedArea, Measure.map_map measurable_fst hpair]
  have hcomp : Prod.fst ∘ (fun x : E ↦ (x, P₀)) = id := rfl
  rw [hcomp, Measure.map_id, smul_apply, smul_eq_mul, P₀.area_ball_of_mem hx₀ hs]
  rw [← ENNReal.ofReal_natCast N₀, ← ENNReal.ofReal_mul (Nat.cast_nonneg N₀)]
  congr 1; ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- Locality of `HasStrongSurfaceTangent`: if `A` and `B` agree on an open
neighborhood `U₀` of `x`, then they have the same strong tangent planes at `x`. -/
private theorem hasStrongSurfaceTangent_congr_open
    {A B U₀ : Set E} {x : E} {P : SurfacePlane E}
    (hUo : IsOpen U₀) (hxU : x ∈ U₀) (heq : A ∩ U₀ = B ∩ U₀) :
    HasStrongSurfaceTangent A x P ↔ HasStrongSurfaceTangent B x P := by
  constructor
  · intro hA ε hε
    filter_upwards [hA ε hε, hUo.mem_nhds hxU] with z hzA hzU hzB
    exact hzA (by have : z ∈ A ∩ U₀ := heq ▸ ⟨hzB, hzU⟩; exact this.1)
  · intro hB ε hε
    filter_upwards [hB ε hε, hUo.mem_nhds hxU] with z hzB hzU hzA
    exact hzB (by have : z ∈ B ∩ U₀ := heq.symm ▸ ⟨hzA, hzU⟩; exact this.1)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] in
/-- An open complex annulus `{z : 𝔻* | a < ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ < b}` (`0 < a < b ≤ 1`)
is connected. -/
private theorem isConnected_complex_annulus {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) :
    IsConnected {z : 𝔻* | a < ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ < b} := by
  let S : Set (ℝ × ℝ) := Ioo a b ×ˢ (univ : Set ℝ)
  have hS_conn : IsConnected S :=
    (isConnected_Ioo hab).prod isConnected_univ
  let f : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)
  have hf_cont : Continuous f := by fun_prop
  have hf_norm : ∀ p : ℝ × ℝ, 0 < p.1 → ‖f p‖ = p.1 := fun p hp ↦ by
    simp [f, Complex.norm_exp_ofReal_mul_I, abs_of_pos hp]
  have hf_mem : ∀ p ∈ S, f p ∈ ball (0 : ℂ) 1 \ {0} := by
    intro p hp
    have hp_pos : 0 < p.1 := ha.trans hp.1.1
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, hf_norm p hp_pos]; exact hp.1.2.trans_le hb
    · intro h0
      have := hf_norm p hp_pos
      rw [h0, norm_zero] at this
      linarith
  let g : ↥S → 𝔻* := fun p ↦ ⟨f p.1, hf_mem p.1 p.2⟩
  have hg_cont : Continuous g :=
    (hf_cont.comp continuous_subtype_val).subtype_mk _
  have hconn_range : IsConnected (range g) := by
    have : ConnectedSpace ↥S := isConnected_iff_connectedSpace.mp hS_conn
    have hpre : IsConnected (univ : Set ↥S) := isConnected_univ
    simpa [image_univ] using hpre.image g hg_cont.continuousOn
  have hrange_eq : range g = {z : 𝔻* | a < ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ < b} := by
    ext z
    constructor
    · rintro ⟨⟨p, hp⟩, rfl⟩
      have hp_pos : 0 < p.1 := ha.trans hp.1.1
      change a < ‖f p‖ ∧ ‖f p‖ < b
      rw [hf_norm p hp_pos]
      exact hp.1
    · rintro ⟨hza, hzb⟩
      refine ⟨⟨(‖(z : ℂ)‖, Complex.arg (z : ℂ)), ⟨⟨hza, hzb⟩, trivial⟩⟩, ?_⟩
      ext
      exact Complex.norm_mul_exp_arg_mul_I (z : ℂ)
  rwa [hrange_eq] at hconn_range

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] in
/-- A punctured sub-disc `{z : 𝔻* | ‖(z : ℂ)‖ < b}` (`0 < b ≤ 1`) is connected. -/
private theorem isConnected_punctured_disc_sub {b : ℝ} (hb_pos : 0 < b) (hb_le : b ≤ 1) :
    IsConnected {z : 𝔻* | ‖(z : ℂ)‖ < b} := by
  let S : Set (ℝ × ℝ) := Ioo 0 b ×ˢ (univ : Set ℝ)
  have hS_conn : IsConnected S :=
    (isConnected_Ioo hb_pos).prod isConnected_univ
  let f : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)
  have hf_cont : Continuous f := by fun_prop
  have hf_norm : ∀ p : ℝ × ℝ, 0 < p.1 → ‖f p‖ = p.1 := fun p hp ↦ by
    simp [f, Complex.norm_exp_ofReal_mul_I, abs_of_pos hp]
  have hf_mem : ∀ p ∈ S, f p ∈ ball (0 : ℂ) 1 \ {0} := by
    intro p hp
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, hf_norm p hp.1.1]; exact hp.1.2.trans_le hb_le
    · intro h0
      have := hf_norm p hp.1.1
      rw [h0, norm_zero] at this
      linarith [hp.1.1]
  let g : ↥S → 𝔻* := fun p ↦ ⟨f p.1, hf_mem p.1 p.2⟩
  have hg_cont : Continuous g :=
    (hf_cont.comp continuous_subtype_val).subtype_mk _
  have hconn_range : IsConnected (range g) := by
    have : ConnectedSpace ↥S := isConnected_iff_connectedSpace.mp hS_conn
    have hpre : IsConnected (univ : Set ↥S) := isConnected_univ
    simpa [image_univ] using hpre.image g hg_cont.continuousOn
  have hrange_eq : range g = {z : 𝔻* | ‖(z : ℂ)‖ < b} := by
    ext z
    constructor
    · rintro ⟨⟨p, hp⟩, rfl⟩
      change ‖f p‖ < b
      rw [hf_norm p hp.1.1]
      exact hp.1.2
    · intro hzb
      have hz_pos : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr z.2.2
      refine ⟨⟨(‖(z : ℂ)‖, Complex.arg (z : ℂ)), ⟨⟨hz_pos, hzb⟩, trivial⟩⟩, ?_⟩
      ext
      exact Complex.norm_mul_exp_arg_mul_I (z : ℂ)
  rwa [hrange_eq] at hconn_range

end BasicHelpers

/-! ## Section 2: Uniform Tilt Flatness Along a Single-Plane Tangent Sequence -/

section TiltFlatnessMacro

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

omit [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace Plane M]
    [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Every vector in `Submodule.span ℝ (range (chartVectors G a))` equals
`fderiv ℝ G a v` for some `v : Plane`. -/
private theorem mem_span_chartVectors_iff_mem_range_fderiv
    (G : Plane → E) (a : Plane) :
    ∀ u ∈ Submodule.span ℝ (range (chartVectors G a)), ∃ v : Plane, fderiv ℝ G a v = u := by
  intro u hu
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨i, rfl⟩
    exact ⟨frame i, rfl⟩
  · exact ⟨0, map_zero _⟩
  · rintro x y _ _ ⟨v₁, rfl⟩ ⟨v₂, rfl⟩
    exact ⟨v₁ + v₂, map_add _ _ _⟩
  · rintro c x _ ⟨v, rfl⟩
    exact ⟨c • v, map_smul _ _ _⟩

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 1600000 in
/-- **Uniform pointwise tilt flatness along a single-plane tangent sequence**:
in `dim E = 3`, if `parabolicSurfaceVarifoldRescale q (r n) W → (N₀ : ℝ≥0∞) • P₀.markedArea`
vaguely with `0 < N₀` and `r n → 0⁺`, and `W` is multiplicity-smooth embedded on
`ball q r₁ \ {q}`, then for every `τ > 0` and `β ∈ (0, 1/2)`, eventually every
point `z ∈ spt ‖W‖ ∩ (ball q ((3/2) * r n) \ closedBall q ((3 * β / 4) * r n))`
has its unique strong tangent plane `Q_z` within operator norm `< τ` of `P₀`. -/
private theorem tilt_flatness_along_single_plane_seq
    {F : ℝ × M → E} {σ : ℝ → Measure M} {μ : ℝ → Measure E} {y_bu : E} {T : ℝ}
    {k_seq t_seq : ℕ → ℝ} {S : ℕ → ProperImmersedSurfaceSlice M E} {ν : ℝ → Measure E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {A_tan : Set E} {θ : E → ℝ} {τ_tan : A_tan → SurfacePlane E}
    {P_tan : ℝ → E → SurfacePlane E} {d C : ℝ} {B_fn : ℝ → ℝ}
    (hdim : Module.finrank ℝ E = 3)
    (h : HasIntegralGaussianBlowup μ y_bu T ν W A_tan θ τ_tan P_tan d)
    (hsel : HasGaussianBlowupSelection F σ y_bu T k_seq t_seq S W (ν (-1)) Λ C B_fn)
    {q : E} {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hReg_punct : ∀ p ∈ (surfaceVarifoldMass W).support ∩ (ball q r₁ \ {q}),
      IsMultiplicitySmoothEmbeddedShrinkerAt W θ p)
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hzero : Tendsto r atTop (𝓝 0))
    {P₀ : SurfacePlane E} {N₀ : ℕ} (hN₀ : 0 < N₀)
    (ht : VagueMeasureTendsto (fun n ↦ parabolicSurfaceVarifoldRescale q (r n) W) atTop
      ((N₀ : ℝ≥0∞) • P₀.markedArea))
    {τ β : ℝ} (hτ : 0 < τ) (hβ : β ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∀ᶠ n in atTop,
      ∀ z ∈ (surfaceVarifoldMass W).support ∩
        (ball q ((3 / 2) * r n) \ closedBall q ((3 * β / 4) * r n)),
        ∀ Q_z : SurfacePlane E,
          HasStrongSurfaceTangent (surfaceVarifoldMass W).support z Q_z →
          ‖Q_z.val - P₀.val‖ < τ := by
  classical
  let _ : W.Regular := h.2.1
  let _ : IsFiniteMeasureOnCompacts W := inferInstance
  have hW : IsWeakStaticSurfaceShrinker W := h.2.2.1
  have hInt : HasIntegralPlaneTangents W θ := h.2.2.2.2.2.2.1
  have hSmooth : ∀ i, ContMDiff IP 𝓘(ℝ, E) ∞ (S i).position :=
    fun i ↦ (hsel.1.2.2.2.1 i).2.2.2.2.1
  have hV : VagueMeasureTendsto (fun i ↦ (S i).varifold) atTop W := hsel.1.2.2.2.2.1
  have hDef : ∀ R, 0 < R → Tendsto (fun i ↦ (S i).defectEnergy 1 R) atTop (𝓝 0) :=
    hsel.1.unit_defect
  have hΛ : VagueMeasureTendsto (fun i ↦ (S i).curvatureEnergyMeasure) atTop Λ :=
    hsel.1.2.2.2.2.2.2.1
  have hden_ge : ∀ z ∈ (surfaceVarifoldMass W).support ∩ (ball q r₁ \ {q}),
      ∃ θ_z : ℝ, 1 ≤ θ_z ∧
        Tendsto (fun s : ℝ ↦ (surfaceVarifoldMass W).real (ball z s) / (Real.pi * s ^ 2))
          (𝓝[>] 0) (𝓝 θ_z) := by
    intro z hz
    obtain ⟨⟨m_z, hm_z, hθz⟩, hlim, _⟩ := hInt z hz.1
    exact ⟨θ z, by rw [hθz]; exact_mod_cast hm_z, hlim⟩
  by_contra hnot
  have hfreq : ∃ᶠ n in atTop,
      ∃ z ∈ (surfaceVarifoldMass W).support ∩
        (ball q ((3 / 2) * r n) \ closedBall q ((3 * β / 4) * r n)),
        ∃ Q_z : SurfacePlane E,
          HasStrongSurfaceTangent (surfaceVarifoldMass W).support z Q_z ∧
          τ ≤ ‖Q_z.val - P₀.val‖ := by
    simpa only [Filter.not_eventually, not_forall, not_lt, exists_prop] using hnot
  have hnext : ∀ N : ℕ, ∃ m : ℕ, N < m ∧
      ∃ z ∈ (surfaceVarifoldMass W).support ∩
        (ball q ((3 / 2) * r m) \ closedBall q ((3 * β / 4) * r m)),
        ∃ Q_z : SurfacePlane E,
          HasStrongSurfaceTangent (surfaceVarifoldMass W).support z Q_z ∧
          τ ≤ ‖Q_z.val - P₀.val‖ := fun N ↦ by
    obtain ⟨m, hm, hpm⟩ := (frequently_atTop.mp hfreq) (N + 1)
    exact ⟨m, by omega, hpm⟩
  let φ₁ : ℕ → ℕ := Nat.rec (Classical.choose (hnext 0))
    (fun _ prev ↦ Classical.choose (hnext prev))
  have hφ₁ : StrictMono φ₁ := strictMono_nat_of_lt_succ fun n ↦
    (Classical.choose_spec (hnext (φ₁ n))).1
  have hφ₁_ex : ∀ n, ∃ z ∈ (surfaceVarifoldMass W).support ∩
      (ball q ((3 / 2) * r (φ₁ n)) \ closedBall q ((3 * β / 4) * r (φ₁ n))),
      ∃ Q_z : SurfacePlane E,
        HasStrongSurfaceTangent (surfaceVarifoldMass W).support z Q_z ∧
        τ ≤ ‖Q_z.val - P₀.val‖ := fun n ↦ by
    cases n with
    | zero => exact (Classical.choose_spec (hnext 0)).2
    | succ n => exact (Classical.choose_spec (hnext (φ₁ n))).2
  choose z₁ hz₁ Q₁ hQ₁_tan hQ₁_ge using hφ₁_ex
  let w₁ (n : ℕ) : E := (r (φ₁ n))⁻¹ • (z₁ n - q)
  have hw₁_mem : ∀ n, w₁ n ∈ closedBall (0 : E) (3 / 2) := by
    intro n
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hr (φ₁ n)).le)]
    have hlt : ‖z₁ n - q‖ < (3 / 2) * r (φ₁ n) := by
      simpa [mem_ball, dist_eq_norm] using (hz₁ n).2.1
    calc (r (φ₁ n))⁻¹ * ‖z₁ n - q‖ ≤ (r (φ₁ n))⁻¹ * ((3 / 2) * r (φ₁ n)) :=
          mul_le_mul_of_nonneg_left hlt.le (inv_nonneg.mpr (hr (φ₁ n)).le)
      _ = 3 / 2 := by field_simp [(hr (φ₁ n)).ne']
  obtain ⟨w_inf, _, φ₂, hφ₂, hw_tend⟩ := (isCompact_closedBall (0 : E) (3 / 2)).tendsto_subseq hw₁_mem
  let φ := φ₁ ∘ φ₂
  have hφ : StrictMono φ := hφ₁.comp hφ₂
  let r' (n : ℕ) : ℝ := r (φ n)
  let z' (n : ℕ) : E := z₁ (φ₂ n)
  let Q' (n : ℕ) : SurfacePlane E := Q₁ (φ₂ n)
  have hr' : ∀ n, 0 < r' n := fun n ↦ hr (φ n)
  have hr'_zero : Tendsto r' atTop (𝓝 0) := hzero.comp hφ.tendsto_atTop
  have ht' : VagueMeasureTendsto (fun n ↦ parabolicSurfaceVarifoldRescale q (r' n) W) atTop
      ((N₀ : ℝ≥0∞) • P₀.markedArea) := ht.comp hφ.tendsto_atTop
  have hw_lb : 3 * β / 4 ≤ ‖w_inf‖ := by
    refine ge_of_tendsto hw_tend.norm (Eventually.of_forall fun n ↦ ?_)
    change 3 * β / 4 ≤ ‖(r' n)⁻¹ • (z' n - q)‖
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hr' n).le)]
    have hgt : (3 * β / 4) * r' n < ‖z' n - q‖ := by
      have : ¬ dist (z' n) q ≤ (3 * β / 4) * r' n :=
        fun hle ↦ (hz₁ (φ₂ n)).2.2 (mem_closedBall.mpr hle)
      simpa [dist_eq_norm] using lt_of_not_ge this
    calc 3 * β / 4 = (r' n)⁻¹ * ((3 * β / 4) * r' n) := by field_simp [(hr' n).ne']
      _ ≤ (r' n)⁻¹ * ‖z' n - q‖ := mul_le_mul_of_nonneg_left hgt.le (inv_nonneg.mpr (hr' n).le)
  have hlam_pos : 0 < ‖w_inf‖ := lt_of_lt_of_le (by positivity [hβ.1]) hw_lb
  let lam : ℝ := ‖w_inf‖
  let x₀ : E := lam⁻¹ • w_inf
  have hx₀_norm : ‖x₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam_pos.le), inv_mul_cancel₀ hlam_pos.ne']
  -- Show `w_inf ∈ P₀` via height flatness along `r'`.
  have hw_in_P0 : P₀.val w_inf = w_inf := by
    have hnorm_zero : ‖w_inf - P₀.val w_inf‖ = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
      rw [zero_add]
      let η_e : ℝ := min (1 / 8) (ε / 2)
      have hη_e : η_e ∈ Ioo (0 : ℝ) (1 / 4) :=
        ⟨lt_min (by norm_num) (half_pos hε), (min_le_left _ _).trans_lt (by norm_num)⟩
      have hht := height_flatness_of_single_plane_tangent hW hr₁ hden_ge hr' hr'_zero ht' hη_e hβ
      have hlim_perp : Tendsto (fun n ↦ ‖w₁ (φ₂ n) - P₀.val (w₁ (φ₂ n))‖) atTop
          (𝓝 ‖w_inf - P₀.val w_inf‖) :=
        (hw_tend.sub (P₀.val.continuous.tendsto w_inf |>.comp hw_tend)).norm
      refine le_of_tendsto hlim_perp ?_
      filter_upwards [hht] with n hht_n
      have hz_in : z' n ∈ (surfaceVarifoldMass W).support ∩
          (ball q (2 * r' n) \ closedBall q ((β / 2) * r' n)) := by
        have hzn := hz₁ (φ₂ n)
        have hr'_eq : r (φ₁ (φ₂ n)) = r' n := rfl
        have hz'_eq : z₁ (φ₂ n) = z' n := rfl
        rw [hr'_eq, hz'_eq] at hzn
        refine ⟨hzn.1, ball_subset_ball (by linarith [hr' n]) hzn.2.1, ?_⟩
        intro hcb
        exact hzn.2.2 (closedBall_subset_closedBall (by nlinarith [hβ.1, hr' n]) hcb)
      have hlt := hht_n (z' n) hz_in
      have hsub_eq : w₁ (φ₂ n) - P₀.val (w₁ (φ₂ n)) =
          (r' n)⁻¹ • ((z' n - q) - P₀.val (z' n - q)) := by
        change (r (φ₁ (φ₂ n)))⁻¹ • (z₁ (φ₂ n) - q) - P₀.val ((r (φ₁ (φ₂ n)))⁻¹ • (z₁ (φ₂ n) - q)) = _
        rw [map_smul, ← smul_sub]
        rfl
      rw [hsub_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hr' n).le)]
      have hz_lt : ‖z' n - q‖ < 2 * r' n := by
        have := mem_ball.mp hz_in.2.1
        rwa [dist_eq_norm] at this
      have hη_le : η_e ≤ ε / 2 := min_le_right _ _
      calc (r' n)⁻¹ * ‖(z' n - q) - P₀.val (z' n - q)‖
          ≤ (r' n)⁻¹ * ((η_e / 4) * ‖z' n - q‖) :=
            mul_le_mul_of_nonneg_left hlt.le (inv_nonneg.mpr (hr' n).le)
        _ ≤ (r' n)⁻¹ * ((η_e / 4) * (2 * r' n)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hz_lt.le (by linarith [hη_e.1]))
              (inv_nonneg.mpr (hr' n).le)
        _ = η_e / 2 := by field_simp [(hr' n).ne']; ring
        _ ≤ ε := by linarith
    exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)).symm
  have hx₀_in_P0 : P₀.val x₀ = x₀ := by
    dsimp only [x₀]; rw [map_smul, hw_in_P0]
  -- Rescale `r'' n := lam * r' n` so `(r'' n)⁻¹ • (z' n - q) → x₀` and tangent stays `N₀ • P₀.markedArea`.
  let r'' (n : ℕ) : ℝ := lam * r' n
  have hr'' : ∀ n, 0 < r'' n := fun n ↦ mul_pos hlam_pos (hr' n)
  have hr''_zero : Tendsto r'' atTop (𝓝 0) := by
    simpa [r''] using hr'_zero.const_mul lam
  have ht'' : VagueMeasureTendsto (fun n ↦ parabolicSurfaceVarifoldRescale q (r'' n) W) atTop
      ((N₀ : ℝ≥0∞) • P₀.markedArea) := by
    have h1 := vagueMeasureTendsto_parabolicSurfaceVarifoldRescale_mul hr' hlam_pos ht'
    rwa [parabolicSurfaceVarifoldRescale_single_plane P₀ N₀ hlam_pos] at h1
  have hu''_tend : Tendsto (fun n ↦ (r'' n)⁻¹ • (z' n - q)) atTop (𝓝 x₀) := by
    have h1 : Tendsto (fun n ↦ lam⁻¹ • w₁ (φ₂ n)) atTop (𝓝 (lam⁻¹ • w_inf)) :=
      hw_tend.const_smul lam⁻¹
    refine h1.congr fun n ↦ ?_
    change lam⁻¹ • ((r (φ₁ (φ₂ n)))⁻¹ • (z₁ (φ₂ n) - q)) = (lam * r (φ₁ (φ₂ n)))⁻¹ • (z₁ (φ₂ n) - q)
    rw [smul_smul, mul_inv_rev, mul_comm]
  -- Extract macroscopic unit-density weak-shrinker components at `(x₀, a₀ = 1/32)`.
  let a₀ : ℝ := 1 / 32
  have ha₀ : a₀ ∈ Ioo (0 : ℝ) (1 / 16) := ⟨by norm_num, by norm_num⟩
  let η_H : ℝ := (1 / 8192 : ℝ) ^ 3 / 128
  have hη_H_pos : 0 < η_H := by positivity
  have hη_H_le : η_H ≤ 1 := by dsimp only [η_H]; norm_num
  have hCW_fin : IsFiniteMeasureOnCompacts ((N₀ : ℝ≥0∞) • P₀.markedArea) := by
    refine ⟨fun K hK ↦ ?_⟩
    obtain ⟨R, hR⟩ := (hK.image continuous_fst).isBounded.subset_ball (0 : E)
    have hR' : 0 ≤ max R 0 := le_max_right R 0
    have hsub : K ⊆ Prod.fst ⁻¹' ball (0 : E) (max R 0 + 1) := fun p hp ↦
      ball_subset_ball (by linarith [le_max_left R 0]) (hR ⟨p, hp, rfl⟩)
    have hmass_eq : ((N₀ : ℝ≥0∞) • P₀.markedArea) (Prod.fst ⁻¹' ball (0 : E) (max R 0 + 1)) =
        ENNReal.ofReal ((N₀ : ℝ) * Real.pi * (max R 0 + 1) ^ 2) := by
      have h1 := surfaceVarifoldMass_single_plane_ball P₀ N₀ (x₀ := 0) (s := max R 0 + 1) (map_zero P₀.val) (by positivity)
      rwa [surfaceVarifoldMass, Measure.map_apply measurable_fst isOpen_ball.measurableSet] at h1
    exact lt_of_le_of_lt (measure_mono hsub) (hmass_eq.symm ▸ ENNReal.ofReal_lt_top)
  have hCW_reg : ((N₀ : ℝ≥0∞) • P₀.markedArea).Regular := inferInstance
  have hΛ_fin : Λ (ball q (r₁ / 2)) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono ball_subset_closedBall)
      (isCompact_closedBall q (r₁ / 2)).measure_lt_top).ne
  have hW_den_half : ∀ z ∈ (surfaceVarifoldMass W).support, z ∈ ball q (2 * (r₁ / 2)) \ {q} →
      ∃ d_z : ℝ, Tendsto (fun s : ℝ ↦ (surfaceVarifoldMass W).real (ball z s) / (Real.pi * s ^ 2))
        (𝓝[>] 0) (𝓝 d_z) := by
    intro z hz _
    obtain ⟨_, hlim, _⟩ := hInt z hz
    exact ⟨θ z, hlim⟩
  obtain ⟨δ_in, hδ_in, hev_macro⟩ := eventually_macro_unit_components_weak_along_seq
    (half_pos hr₁) hΛ_fin hr'' hr''_zero hx₀_norm ha₀ hN₀ hη_H_pos hη_H_le
    hSmooth hV hDef hΛ ht''
    (fun s hs ↦ surfaceVarifoldMass_single_plane_ball P₀ N₀ hx₀_in_P0 hs.1.le)
    hW_den_half
  -- Set height flatness tolerance `b` small enough that `256 * b ≤ τ / 4`.
  let b : ℝ := min (1 / 512) (τ / 1024)
  have hb_pos : 0 < b := lt_min (by norm_num) (by positivity)
  have hb_le : b ≤ 1 / 256 := (min_le_left _ _).trans (by norm_num)
  let c_rho : ℝ := min (a₀ * δ_in / 4) (min (1 / 8) (β / 16) / lam)
  have hc_rho_pos : 0 < c_rho :=
    lt_min (by positivity [ha₀.1, hδ_in.1]) (div_pos (lt_min (by norm_num) (by positivity [hβ.1])) hlam_pos)
  have hc_rho_le_macro : c_rho ≤ a₀ * δ_in / 4 := min_le_left _ _
  have hc_rho_lam_lt : c_rho * lam ≤ min (1 / 8) (β / 16) := by
    have h1 : c_rho ≤ min (1 / 8) (β / 16) / lam := min_le_right _ _
    exact (mul_le_mul_of_nonneg_right h1 hlam_pos.le).trans_eq (div_mul_cancel₀ _ hlam_pos.ne')
  let η_ht : ℝ := min (1 / 8) (b * c_rho * lam / 2)
  have hη_ht : η_ht ∈ Ioo (0 : ℝ) (1 / 4) :=
    ⟨lt_min (by norm_num) (by positivity), (min_le_left _ _).trans_lt (by norm_num)⟩
  have hht_ev := height_flatness_of_single_plane_tangent hW hr₁ hden_ge hr' hr'_zero ht' hη_ht hβ
  have hev_close : ∀ᶠ n in atTop, dist ((r'' n)⁻¹ • (z' n - q)) x₀ < a₀ * δ_in / 8 :=
    hu''_tend.eventually (Metric.ball_mem_nhds x₀ (by positivity [ha₀.1, hδ_in.1]))
  have hev_r_small : ∀ᶠ n in atTop,
      2 * r' n < r₁ ∧
      (‖q‖ + 2 * r' n + 2 * c_rho * r'' n) * (c_rho * r'' n) ≤ (1 / 8192 : ℝ) ^ 3 * b / 32 := by
    have h1 : ∀ᶠ n in atTop, r' n < r₁ / 2 := hr'_zero.eventually (gt_mem_nhds (half_pos hr₁))
    have h2 : Tendsto (fun n ↦ (‖q‖ + 2 * r' n + 2 * c_rho * r'' n) * (c_rho * r'' n))
        atTop (𝓝 0) := by
      have hc1 : Tendsto (fun n ↦ ‖q‖ + 2 * r' n + 2 * c_rho * r'' n) atTop (𝓝 ‖q‖) := by
        simpa using ((tendsto_const_nhds.add (hr'_zero.const_mul 2)).add (hr''_zero.const_mul (2 * c_rho)))
      simpa using hc1.mul (hr''_zero.const_mul c_rho)
    have h2_ev := h2.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < (1 / 8192 : ℝ) ^ 3 * b / 32))
    filter_upwards [h1, h2_ev] with n h1n h2n
    exact ⟨by linarith, h2n⟩
  obtain ⟨n, hmacro_n, hht_n, hclose_n, ⟨hr_r1, hdr_n⟩⟩ :=
    (hev_macro.and (hht_ev.and (hev_close.and hev_r_small))).exists
  dsimp only at hmacro_n
  obtain ⟨V_n, hsum_n, hweak_n, hub_n, hlow_n⟩ := hmacro_n
  let p_n : E := q + r'' n • x₀
  let R_in : ℝ := a₀ * r'' n * δ_in
  let ρ_n : ℝ := c_rho * r'' n
  have hρ_n_pos : 0 < ρ_n := mul_pos hc_rho_pos (hr'' n)
  have hρ_le_quarter : ρ_n ≤ R_in / 4 := by
    dsimp only [ρ_n, R_in]
    calc c_rho * r'' n ≤ (a₀ * δ_in / 4) * r'' n :=
          mul_le_mul_of_nonneg_right hc_rho_le_macro (hr'' n).le
      _ = a₀ * r'' n * δ_in / 4 := by ring
  have hρ_le_r1 : ρ_n ≤ r' n / 8 := by
    dsimp only [ρ_n, r'']
    have h1 : c_rho * lam ≤ 1 / 8 := hc_rho_lam_lt.trans (min_le_left _ _)
    calc c_rho * (lam * r' n) = (c_rho * lam) * r' n := by ring
      _ ≤ (1 / 8) * r' n := mul_le_mul_of_nonneg_right h1 (hr' n).le
      _ = r' n / 8 := by ring
  have hρ_le_β : ρ_n ≤ (β / 16) * r' n := by
    dsimp only [ρ_n, r'']
    have h1 : c_rho * lam ≤ β / 16 := hc_rho_lam_lt.trans (min_le_right _ _)
    calc c_rho * (lam * r' n) = (c_rho * lam) * r' n := by ring
      _ ≤ (β / 16) * r' n := mul_le_mul_of_nonneg_right h1 (hr' n).le
  -- `z' n` is a smooth embedded point of `W`; perturb slightly inside its chart to land in
  -- the interior of `G ⁻¹' (surfaceVarifoldMass (V_n l₀)).support` while keeping tilt `> τ / 2`.
  have hz'_in_r1 : z' n ∈ (surfaceVarifoldMass W).support ∩ (ball q r₁ \ {q}) := by
    have hzn := hz₁ (φ₂ n)
    have hr'_eq : r (φ₁ (φ₂ n)) = r' n := rfl
    have hz'_eq : z₁ (φ₂ n) = z' n := rfl
    rw [hr'_eq, hz'_eq] at hzn
    refine ⟨hzn.1, ball_subset_ball (by linarith [hr' n]) hzn.2.1, ?_⟩
    intro heq
    have hcb : z' n ∈ closedBall q ((3 * β / 4) * r' n) := by
      rw [heq]; exact mem_closedBall_self (by positivity [hβ.1, hr' n])
    exact hzn.2.2 hcb
  obtain ⟨_, U₀, V_p, _, hU₀_open, hz'_U₀, hsupp_U₀, _, _, hgr_p⟩ := hReg_punct (z' n) hz'_in_r1
  obtain ⟨U_ch, p_ch, V_ch, G_ch, _, hchart, hz'_ch, hU_sub, _, _, _, hG_sm, _, htan_ch, _, _⟩ := hgr_p
  let a₀_ch : Plane := p_ch (z' n)
  have ha₀_V : a₀_ch ∈ V_ch := (hchart.regular.1 (z' n) hz'_ch).1
  have hGa₀ : G_ch a₀_ch = z' n := (hchart.regular.1 (z' n) hz'_ch).2
  have hQ'_eq : Q' n = chartSurfacePlane G_ch a₀_ch (hchart.regular.2.2 a₀_ch ha₀_V).2.2.2 := by
    have htan_Vp : HasStrongSurfaceTangent (surfaceVarifoldMass V_p).support (G_ch a₀_ch) (Q' n) := by
      rw [hGa₀]
      exact (hasStrongSurfaceTangent_congr_open hU₀_open hz'_U₀ hsupp_U₀).mp (hQ₁_tan (φ₂ n))
    exact (htan_ch a₀_ch ha₀_V (Q' n)).mp htan_Vp
  have hdist_z'_pn : dist (z' n) p_n < R_in / 8 := by
    rw [dist_eq_norm]
    have heq : z' n - p_n = r'' n • ((r'' n)⁻¹ • (z' n - q) - x₀) := by
      dsimp only [p_n]; rw [smul_sub, smul_inv_smul₀ (hr'' n).ne']; abel
    rw [heq, norm_smul, Real.norm_of_nonneg (hr'' n).le]
    have hd : ‖(r'' n)⁻¹ • (z' n - q) - x₀‖ < a₀ * δ_in / 8 := by
      simpa [dist_eq_norm] using hclose_n
    calc r'' n * ‖(r'' n)⁻¹ • (z' n - q) - x₀‖ < r'' n * (a₀ * δ_in / 8) :=
          mul_lt_mul_of_pos_left hd (hr'' n)
      _ = R_in / 8 := by dsimp only [R_in]; ring
  -- Express tilt openness directly on `↥V_ch` via `hchart.continuous_marked`.
  have hcont_tilt : Continuous (fun a : ↥V_ch ↦ ‖(hchart.marked a).2.val - P₀.val‖) :=
    ((continuous_subtype_val.comp (continuous_snd.comp hchart.continuous_marked)).sub
      continuous_const).norm
  have hopen_tilt_sub : IsOpen {a : ↥V_ch | τ / 2 < ‖(hchart.marked a).2.val - P₀.val‖} :=
    isOpen_lt continuous_const hcont_tilt
  obtain ⟨O_tilt, hO_tilt_open, hO_tilt_eq⟩ := isOpen_induced_iff.mp hopen_tilt_sub
  have ha₀_tilt : a₀_ch ∈ O_tilt := by
    have hmem : (⟨a₀_ch, ha₀_V⟩ : ↥V_ch) ∈ Subtype.val ⁻¹' O_tilt := by
      rw [hO_tilt_eq]
      change τ / 2 < ‖(chartSurfacePlane G_ch a₀_ch (hchart.regular.2.2 a₀_ch ha₀_V).2.2.2).val - P₀.val‖
      rw [← hQ'_eq]
      linarith [hQ₁_ge (φ₂ n)]
    exact hmem
  have hG_cont_at : ContinuousAt G_ch a₀_ch :=
    (hG_sm.continuousOn.continuousAt (hchart.2.1.mem_nhds ha₀_V))
  have hG_ball_nhds : G_ch ⁻¹' ball (z' n) (min (ρ_n / 4) (R_in / 8)) ∈ 𝓝 a₀_ch :=
    hG_cont_at.preimage_mem_nhds (by
      rw [hGa₀]; exact Metric.ball_mem_nhds (z' n) (lt_min (by positivity) (by positivity [ha₀.1, hδ_in.1, hr'' n])))
  obtain ⟨ε_ch, hε_ch_pos, hε_ch_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hchart.2.1.mem_nhds ha₀_V)
      (Filter.inter_mem (hO_tilt_open.mem_nhds ha₀_tilt) hG_ball_nhds))
  -- Cover `ball a₀_ch ε_ch` by the finitely many sets `G_ch ⁻¹' spt ‖V_n l‖`.
  obtain ⟨_, R_rem, _, hsum_eq, hR_zero⟩ := hsum_n
  have hball_cov : ball a₀_ch ε_ch ⊆
      ⋃ l : Fin N₀, (G_ch ⁻¹' (surfaceVarifoldMass (V_n l)).support) ∩ closedBall a₀_ch ε_ch := by
    intro a ha
    have ha_V : a ∈ V_ch := (hε_ch_sub ha).1
    have hGa_Vp : G_ch a ∈ (surfaceVarifoldMass V_p).support ∩ U_ch := (hchart.regular.2.2 a ha_V).1
    have hGa_W : G_ch a ∈ (surfaceVarifoldMass W).support := by
      have : G_ch a ∈ (surfaceVarifoldMass V_p).support ∩ U₀ := ⟨hGa_Vp.1, hU_sub hGa_Vp.2⟩
      rw [← hsupp_U₀] at this
      exact this.1
    have hGa_ball : G_ch a ∈ ball p_n R_in := by
      have hd1 : dist (G_ch a) (z' n) < R_in / 8 :=
        lt_of_lt_of_le (mem_ball.mp (hε_ch_sub ha).2.2) (min_le_right _ _)
      rw [mem_ball]
      linarith [dist_triangle (G_ch a) (z' n) p_n, hdist_z'_pn]
    have hex_l : ∃ l : Fin N₀, G_ch a ∈ (surfaceVarifoldMass (V_n l)).support := by
      by_contra hnone
      push Not at hnone
      have hU_each : ∀ l : Fin N₀, ∃ U_l : Set E, IsOpen U_l ∧ G_ch a ∈ U_l ∧
          surfaceVarifoldMass (V_n l) U_l = 0 := fun l ↦ by
        have hnot := hnone l
        rw [Measure.mem_support_iff_forall] at hnot
        push Not at hnot
        obtain ⟨U_l, hU_mem, hU_zero⟩ := hnot
        obtain ⟨O_l, hO_sub, hO_open, hO_mem⟩ := _root_.mem_nhds_iff.mp hU_mem
        exact ⟨O_l, hO_open, hO_mem, measure_mono_null hO_sub (le_antisymm hU_zero bot_le)⟩
      choose U_l hU_open hU_mem hU_zero using hU_each
      let U_all : Set E := ball p_n R_in ∩ ⋂ l : Fin N₀, U_l l
      have hU_all_open : IsOpen U_all :=
        isOpen_ball.inter (isOpen_iInter_of_finite hU_open)
      have hU_all_mem : G_ch a ∈ U_all := ⟨hGa_ball, mem_iInter.mpr hU_mem⟩
      have hsum_apply : ∀ (t : Set (SurfaceVarifoldPoint E)),
          (∑ l : Fin N₀, V_n l) t = ∑ l : Fin N₀, V_n l t := fun t ↦ by simp
      have hW_zero : surfaceVarifoldMass W U_all = 0 := by
        rw [surfaceVarifoldMass, Measure.map_apply measurable_fst hU_all_open.measurableSet,
          ← hsum_eq, add_apply, hsum_apply]
        have hsum0 : (∑ l : Fin N₀, V_n l ((Prod.fst : SurfaceVarifoldPoint E → E) ⁻¹' U_all) : ℝ≥0∞) = 0 := by
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          have hsub : (Prod.fst : SurfaceVarifoldPoint E → E) ⁻¹' U_all ⊆ Prod.fst ⁻¹' U_l l :=
            preimage_mono (inter_subset_right.trans (iInter_subset U_l l))
          exact measure_mono_null hsub (by
            have hUl0 := hU_zero l
            rwa [surfaceVarifoldMass, Measure.map_apply measurable_fst (hU_open l).measurableSet] at hUl0)
        have hR0 : R_rem (Prod.fst ⁻¹' U_all) = 0 :=
          measure_mono_null (preimage_mono inter_subset_left) hR_zero
        rw [hsum0, hR0, add_zero]
      exact ((Measure.mem_support_iff_forall (G_ch a)).mp hGa_W U_all
        (hU_all_open.mem_nhds hU_all_mem)).ne' hW_zero
    obtain ⟨l, hl⟩ := hex_l
    exact mem_iUnion.mpr ⟨l, hl, ball_subset_closedBall ha⟩
  -- Shrink to `ε_half := ε_ch / 2` so `closedBall a₀_ch ε_half ⊆ ball a₀_ch ε_ch ⊆ V_ch`.
  let ε_half : ℝ := ε_ch / 2
  have hε_half_pos : 0 < ε_half := half_pos hε_ch_pos
  have hcb_sub_V : closedBall a₀_ch ε_half ⊆ V_ch := fun a ha ↦
    (hε_ch_sub (closedBall_subset_ball (half_lt_self hε_ch_pos) ha)).1
  have hclosed_half : ∀ l : Fin N₀,
      IsClosed ((G_ch ⁻¹' (surfaceVarifoldMass (V_n l)).support) ∩ closedBall a₀_ch ε_half) := by
    intro l
    have hcont_cb : ContinuousOn G_ch (closedBall a₀_ch ε_half) :=
      hG_sm.continuousOn.mono hcb_sub_V
    rw [inter_comm]
    exact hcont_cb.preimage_isClosed_of_isClosed isClosed_closedBall Measure.isClosed_support
  have hball_cov_half : ball a₀_ch ε_half ⊆
      ⋃ l : Fin N₀, (G_ch ⁻¹' (surfaceVarifoldMass (V_n l)).support) ∩ closedBall a₀_ch ε_half := by
    intro a ha
    have ha_big : a ∈ ball a₀_ch ε_ch := ball_subset_ball (half_le_self hε_ch_pos.le) ha
    obtain ⟨l, hl, _⟩ := mem_iUnion.mp (hball_cov ha_big)
    exact mem_iUnion.mpr ⟨l, hl, ball_subset_closedBall ha⟩
  obtain ⟨l₀, hl₀_cl⟩ := mem_closure_interior_of_finite_closed_cover isOpen_ball hclosed_half
    hball_cov_half a₀_ch (mem_ball_self hε_half_pos)
  obtain ⟨a'', ha''_ball, ha''_int⟩ :=
    (_root_.mem_closure_iff.mp hl₀_cl) (ball a₀_ch ε_half) isOpen_ball (mem_ball_self hε_half_pos)
  have ha''_big : a'' ∈ ball a₀_ch ε_ch := ball_subset_ball (half_le_self hε_ch_pos.le) ha''_ball
  have ha''_V : a'' ∈ V_ch := (hε_ch_sub ha''_big).1
  have ha''_int_supp : a'' ∈ interior (G_ch ⁻¹' (surfaceVarifoldMass (V_n l₀)).support) :=
    interior_mono inter_subset_left ha''_int
  let z'' : E := G_ch a''
  have hz''_supp : z'' ∈ (surfaceVarifoldMass (V_n l₀)).support :=
    show a'' ∈ G_ch ⁻¹' (surfaceVarifoldMass (V_n l₀)).support from interior_subset ha''_int_supp
  have hdist_z''_z' : dist z'' (z' n) < min (ρ_n / 4) (R_in / 8) := (hε_ch_sub ha''_big).2.2
  have hdist_z''_pn : dist z'' p_n < R_in / 4 := by
    have h1 : dist z'' (z' n) < R_in / 8 := lt_of_lt_of_le hdist_z''_z' (min_le_right _ _)
    linarith [dist_triangle z'' (z' n) p_n, hdist_z'_pn]
  have hcb_z''_sub : closedBall z'' ρ_n ⊆ ball p_n R_in := by
    intro w hw
    rw [mem_ball]
    have h1 : dist w z'' ≤ ρ_n := mem_closedBall.mp hw
    linarith [dist_triangle w z'' p_n, hdist_z''_pn, hρ_le_quarter]
  -- Check `SurfaceHeight.Disk` on `V_n l₀` at `z''` and every `w ∈ spt ‖V_n l₀‖ ∩ ball z'' ρ_n`.
  let H_n : ℝ := ‖q‖ + 2 * r' n + 2 * ρ_n
  have hz''_norm_le : ‖z''‖ + ρ_n ≤ H_n := by
    have h1 : ‖z' n - q‖ < (3 / 2) * r' n := by
      simpa [z', r', φ, mem_ball, dist_eq_norm] using (hz₁ (φ₂ n)).2.1
    have h2 : ‖z'' - z' n‖ < ρ_n / 4 := by
      simpa [dist_eq_norm] using lt_of_lt_of_le hdist_z''_z' (min_le_left _ _)
    have h3 : ‖z''‖ ≤ ‖q‖ + ‖z' n - q‖ + ‖z'' - z' n‖ := by
      have ha := norm_add_le q (z' n - q)
      have hb := norm_add_le (z' n) (z'' - z' n)
      simp only [add_sub_cancel] at ha hb
      linarith
    dsimp only [H_n]; linarith [hρ_n_pos, hr' n]
  have hdisk_any : ∀ w ∈ (surfaceVarifoldMass (V_n l₀)).support, w ∈ closedBall z'' ρ_n →
      SurfaceHeight.Disk (V_n l₀) (Real.pi / 3) (3 * η_H) H_n w ρ_n := by
    intro w hw hwb
    have hw_in_R : w ∈ ball p_n R_in := hcb_z''_sub hwb
    have hw_norm_le : ‖w‖ + ρ_n ≤ H_n := by
      have h1 : ‖w - z''‖ ≤ ρ_n := by simpa [dist_eq_norm] using mem_closedBall.mp hwb
      have h2 : ‖w‖ ≤ ‖z''‖ + ‖w - z''‖ := by
        have := norm_add_le z'' (w - z''); simpa only [add_sub_cancel] using this
      have h3 : ‖z' n - q‖ < (3 / 2) * r' n := by
        simpa [z', r', φ, mem_ball, dist_eq_norm] using (hz₁ (φ₂ n)).2.1
      have h4 : ‖z'' - z' n‖ < ρ_n / 4 := by
        simpa [dist_eq_norm] using lt_of_lt_of_le hdist_z''_z' (min_le_left _ _)
      have h5 : ‖z''‖ ≤ ‖q‖ + ‖z' n - q‖ + ‖z'' - z' n‖ := by
        have ha := norm_add_le q (z' n - q)
        have hb := norm_add_le (z' n) (z'' - z' n)
        simp only [add_sub_cancel] at ha hb
        linarith
      dsimp only [H_n]; linarith [hρ_n_pos, hr' n]
    refine ⟨hw, hρ_n_pos, by positivity, ⟨by positivity, by dsimp only [η_H]; norm_num⟩,
      hw_norm_le, ?_, fun s hs ↦ ?_⟩
    · obtain ⟨d_w, hd_w, hd_lim⟩ := hlow_n l₀ w hw hw_in_R
      exact ⟨d_w, by linarith, hd_lim⟩
    · have hup := hub_n l₀ w (ball_subset_closedBall hw_in_R) s
        ⟨hs.1, hs.2.trans (hρ_le_quarter.trans (div_le_self (by dsimp only [R_in]; positivity [ha₀.1, hr'' n, hδ_in.1]) (by norm_num)))⟩
      calc (surfaceVarifoldMass (V_n l₀)).real (ball w s)
          ≤ Real.pi * (1 + η_H) * s ^ 2 := hup
        _ = (3 + 3 * η_H) * (Real.pi / 3) * s ^ 2 := by ring
  -- Height flatness of `V_n l₀` on `ball z'' ρ_n` relative to `ν₀ ∈ L₀ᗮ`.
  obtain ⟨L₀, hL₀, hLP₀⟩ := P₀.property
  obtain ⟨ν₀, hν₀_orth, hν₀_norm⟩ := exists_unit_normal_of_plane_3d hdim hL₀
  have hsum_apply : ∀ (t : Set (SurfaceVarifoldPoint E)),
      (∑ l : Fin N₀, V_n l) t = ∑ l : Fin N₀, V_n l t := fun t ↦ by simp
  have hsupp_sub : ∀ y ∈ (surfaceVarifoldMass (V_n l₀)).support, y ∈ (surfaceVarifoldMass W).support := by
    intro y hy
    rw [Measure.mem_support_iff_forall] at hy ⊢
    intro U hU
    obtain ⟨O, hO_sub, hO_open, hyO⟩ := _root_.mem_nhds_iff.mp hU
    have hVO_pos : 0 < V_n l₀ (Prod.fst ⁻¹' O) := by
      have h1 := hy O (hO_open.mem_nhds hyO)
      rwa [surfaceVarifoldMass, Measure.map_apply measurable_fst hO_open.measurableSet] at h1
    have hVO_le_WO : V_n l₀ (Prod.fst ⁻¹' O) ≤ W (Prod.fst ⁻¹' O) := by
      rw [← hsum_eq, add_apply, hsum_apply]
      exact (Finset.single_le_sum (f := fun l : Fin N₀ ↦ V_n l ((Prod.fst : SurfaceVarifoldPoint E → E) ⁻¹' O))
        (fun _ _ ↦ zero_le) (Finset.mem_univ l₀)).trans le_self_add
    have hWO_pos : 0 < surfaceVarifoldMass W O := by
      rw [surfaceVarifoldMass, Measure.map_apply measurable_fst hO_open.measurableSet]
      exact hVO_pos.trans_le hVO_le_WO
    exact hWO_pos.trans_le (measure_mono hO_sub)
  have hflat_z'' : ∀ x ∈ (surfaceVarifoldMass (V_n l₀)).support, x ∈ ball z'' ρ_n →
      |⟪ν₀, x - z''⟫_ℝ| ≤ b * ρ_n := by
    intro x hx hxb
    have hx_W : x ∈ (surfaceVarifoldMass W).support := hsupp_sub x hx
    have hz''_W : z'' ∈ (surfaceVarifoldMass W).support := hsupp_sub z'' hz''_supp
    have hann_check : ∀ y : E, dist y (z' n) < 2 * ρ_n →
        y ∈ ball q (2 * r' n) \ closedBall q ((β / 2) * r' n) := by
      intro y hy
      have hy_d : ‖y - z' n‖ < 2 * ρ_n := by simpa [dist_eq_norm] using hy
      have hz'_lt : ‖z' n - q‖ < (3 / 2) * r' n := by
        simpa [z', r', φ, mem_ball, dist_eq_norm] using (hz₁ (φ₂ n)).2.1
      have hz'_gt : (3 * β / 4) * r' n < ‖z' n - q‖ := by
        have : ¬ dist (z' n) q ≤ (3 * β / 4) * r' n :=
          fun hle ↦ (hz₁ (φ₂ n)).2.2 (mem_closedBall.mpr hle)
        simpa [dist_eq_norm] using lt_of_not_ge this
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_eq_norm]
        have htri := norm_add_le (y - z' n) (z' n - q)
        rw [sub_add_sub_cancel] at htri
        linarith [hρ_le_r1]
      · intro hcb
        have hy_le : ‖y - q‖ ≤ (β / 2) * r' n := by simpa [dist_eq_norm] using mem_closedBall.mp hcb
        have htri := norm_add_le (z' n - y) (y - q)
        rw [sub_add_sub_cancel, norm_sub_rev (z' n) y] at htri
        linarith [hρ_le_β]
    have hx_ann : x ∈ (surfaceVarifoldMass W).support ∩
        (ball q (2 * r' n) \ closedBall q ((β / 2) * r' n)) := by
      refine ⟨hx_W, hann_check x ?_⟩
      have h1 : dist x z'' < ρ_n := mem_ball.mp hxb
      have h2 : dist z'' (z' n) < ρ_n / 4 := lt_of_lt_of_le hdist_z''_z' (min_le_left _ _)
      linarith [dist_triangle x z'' (z' n)]
    have hz''_ann : z'' ∈ (surfaceVarifoldMass W).support ∩
        (ball q (2 * r' n) \ closedBall q ((β / 2) * r' n)) := by
      refine ⟨hz''_W, hann_check z'' ?_⟩
      have h2 : dist z'' (z' n) < ρ_n / 4 := lt_of_lt_of_le hdist_z''_z' (min_le_left _ _)
      linarith [hρ_n_pos]
    have hinner_eq : ∀ y : E, |⟪ν₀, y - q⟫_ℝ| = ‖(y - q) - P₀.val (y - q)‖ := by
      intro y
      have hd := orthogonal_decomp_of_surfacePlane_normal hdim hL₀ hν₀_orth hν₀_norm (y - q)
      have hsub : (y - q) - P₀.val (y - q) = ⟪y - q, ν₀⟫_ℝ • ν₀ := by
        rw [← hLP₀]; exact sub_eq_of_eq_add' hd
      rw [hsub, norm_smul, Real.norm_eq_abs, hν₀_norm, mul_one, real_inner_comm]
    have hx_ht : |⟪ν₀, x - q⟫_ℝ| < (η_ht / 4) * (2 * r' n) := by
      rw [hinner_eq]
      have h1 := hht_n x hx_ann
      have h2 : ‖x - q‖ < 2 * r' n := by simpa [mem_ball, dist_eq_norm] using hx_ann.2.1
      have h3 : (η_ht / 4) * ‖x - q‖ ≤ (η_ht / 4) * (2 * r' n) :=
        mul_le_mul_of_nonneg_left h2.le (by positivity [hη_ht.1])
      linarith
    have hz''_ht : |⟪ν₀, z'' - q⟫_ℝ| < (η_ht / 4) * (2 * r' n) := by
      rw [hinner_eq]
      have h1 := hht_n z'' hz''_ann
      have h2 : ‖z'' - q‖ < 2 * r' n := by simpa [mem_ball, dist_eq_norm] using hz''_ann.2.1
      have h3 : (η_ht / 4) * ‖z'' - q‖ ≤ (η_ht / 4) * (2 * r' n) :=
        mul_le_mul_of_nonneg_left h2.le (by positivity [hη_ht.1])
      linarith
    have hsub_inner : ⟪ν₀, x - z''⟫_ℝ = ⟪ν₀, x - q⟫_ℝ - ⟪ν₀, z'' - q⟫_ℝ := by
      rw [← inner_sub_right]; congr 1; abel
    have hη_le_b : η_ht * r' n ≤ b * ρ_n := by
      have h1 : η_ht ≤ b * c_rho * lam / 2 := min_le_right _ _
      calc η_ht * r' n ≤ (b * c_rho * lam / 2) * r' n :=
            mul_le_mul_of_nonneg_right h1 (hr' n).le
        _ = (b * ρ_n) / 2 := by dsimp only [ρ_n, r'']; ring
        _ ≤ b * ρ_n := half_le_self (mul_nonneg hb_pos.le hρ_n_pos.le)
    rw [hsub_inner]
    calc |⟪ν₀, x - q⟫_ℝ - ⟪ν₀, z'' - q⟫_ℝ|
        ≤ |⟪ν₀, x - q⟫_ℝ| + |⟪ν₀, z'' - q⟫_ℝ| := abs_sub _ _
      _ ≤ (η_ht / 4) * (2 * r' n) + (η_ht / 4) * (2 * r' n) := by linarith
      _ = η_ht * r' n := by ring
      _ ≤ b * ρ_n := hη_le_b
  -- Apply `operator_tilt_le_of_height_estimate` at `z''`!
  let Q'' : SurfacePlane E := chartSurfacePlane G_ch a'' (hchart.regular.2.2 a'' ha''_V).2.2.2
  let L'' : Submodule ℝ E := Submodule.span ℝ (range (chartVectors G_ch a''))
  have hL''_dim : Module.finrank ℝ L'' = 2 := by
    simpa only [Fintype.card_fin] using finrank_span_eq_card (hchart.regular.2.2 a'' ha''_V).2.2.2
  have hL''_proj : L''.starProjection = Q''.val := rfl
  have hG_diff_a'' : DifferentiableAt ℝ G_ch a'' :=
    (hG_sm.contDiffAt (hchart.2.1.mem_nhds ha''_V)).differentiableAt (by simp)
  have hcone_z'' : ∀ u ∈ L'', ∃ (x : ℕ → E) (t : ℕ → ℝ),
      (∀ k, x k ∈ (surfaceVarifoldMass (V_n l₀)).support) ∧ (∀ k, 0 < t k) ∧
      Tendsto t atTop (𝓝 0) ∧
      Tendsto (fun k ↦ (t k)⁻¹ • (x k - z'')) atTop (𝓝 u) := by
    intro u hu
    obtain ⟨v, rfl⟩ := mem_span_chartVectors_iff_mem_range_fderiv G_ch a'' u hu
    exact exists_secant_sequence_of_mem_interior hG_diff_a'' ha''_int_supp v
  have htilt_le := operator_tilt_le_of_height_estimate hdim (hweak_n l₀)
    (hdisk_any z'' hz''_supp (mem_closedBall_self hρ_n_pos.le))
    hcb_z''_sub
    (fun w hw hwb ↦ hdisk_any w hw (ball_subset_closedBall hwb))
    (s := 1 / 8192) (by norm_num) le_rfl (by dsimp only [η_H]; norm_num)
    hb_pos hb_le (by dsimp only [H_n, ρ_n]; simpa [mul_assoc] using hdr_n)
    hL₀ hL''_dim hLP₀ hL''_proj hν₀_orth hν₀_norm hflat_z'' hcone_z''
  have hop_le : ‖Q''.val - P₀.val‖ ≤ 256 * b :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ by
      simpa only [sub_apply] using htilt_le x
  have hQ''_gt : τ / 2 < ‖Q''.val - P₀.val‖ := by
    have hmem : (⟨a'', ha''_V⟩ : ↥V_ch) ∈ Subtype.val ⁻¹' O_tilt := (hε_ch_sub ha''_big).2.1
    rw [hO_tilt_eq] at hmem
    exact hmem
  have hb_tau : 256 * b ≤ τ / 4 := by
    have h1 : b ≤ τ / 1024 := min_le_right _ _
    linarith
  linarith

end TiltFlatnessMacro

/-! ## Section 3: Connected Proper Local-Graph Covering Over a Planar Annulus -/

section PlanarAnnulusCovering

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Local `C^1` graph inversion over `L₀` from tilt flatness**:
in `dim E = 3`, if `IsProjectedSurfaceChart A U p V G` around `z ∈ A ∩ U` has
tangent plane `Q_z` within `τ_tilt < 1 / 4` of `L₀.starProjection` where
`τ_tilt / (1 - τ_tilt) ≤ η / 2`, then near `z`, `A` is locally the graph of a
`C^1` function `u_z : L₀ → ℝ` with `‖fderiv ℝ u_z x‖ ≤ η / 2`. -/
private theorem local_graph_of_tilt_flat
    (hdim : Module.finrank ℝ E = 3)
    {L₀ : Submodule ℝ E} (hL₀ : Module.finrank ℝ L₀ = 2)
    {ν₀ : E} (hν₀_orth : ν₀ ∈ L₀ᗮ) (hν₀_norm : ‖ν₀‖ = 1)
    (q : E) {A U : Set E} {p : E →L[ℝ] Plane} {V : Set Plane} {G : Plane → E}
    (hchart : IsProjectedSurfaceChart A U p V G)
    {z : E} (hz : z ∈ A ∩ U)
    {η τ_tilt : ℝ} (hη : 0 < η) (hτ_pos : 0 < τ_tilt) (hτ_lt : τ_tilt < 1 / 4)
    (hτ_eta : τ_tilt / (1 - τ_tilt) ≤ η / 2)
    (htilt : ∀ a (ha : a ∈ V),
      ‖(chartSurfacePlane G a (hchart.regular.2.2 a ha).2.2.2).val - L₀.starProjection‖ < τ_tilt) :
    let projL : E → L₀ := fun w ↦ ⟨L₀.starProjection (w - q), L₀.starProjection_apply_mem _⟩
    ∃ (ε_z δ_z : ℝ) (u_z : L₀ → ℝ),
      0 < ε_z ∧ 0 < δ_z ∧
      u_z (projL z) = ⟪z - q, ν₀⟫_ℝ ∧
      (∀ x ∈ ball (projL z) ε_z, q + (x : E) + u_z x • ν₀ ∈ A ∩ U) ∧
      (∀ x ∈ ball (projL z) ε_z, DifferentiableAt ℝ u_z x ∧ ‖fderiv ℝ u_z x‖ ≤ η / 2) ∧
      (∀ w ∈ A ∩ ball z δ_z, projL w ∈ ball (projL z) ε_z ∧ w = q + (projL w : E) + u_z (projL w) • ν₀) := by
  intro projL
  let a₀ : Plane := p z
  have ha₀_V : a₀ ∈ V := (hchart.regular.1 z hz).1
  have hGa₀ : G a₀ = z := (hchart.regular.1 z hz).2
  let orthL : E →L[ℝ] L₀ := L₀.orthogonalProjectionOnto
  let ψ : Plane → L₀ := fun a ↦ orthL (G a - q)
  have hψ_eq : ∀ a, ψ a = projL (G a) := fun _ ↦ Subtype.ext rfl
  have hG_cd : ContDiffAt ℝ 1 G a₀ := hchart.2.2.2.2.contDiffAt (hchart.2.1.mem_nhds ha₀_V)
  have hψ_cd : ContDiffAt ℝ 1 ψ a₀ :=
    orthL.contDiff.contDiffAt.comp a₀ (hG_cd.sub contDiffAt_const)
  have hψ_fderiv : HasStrictFDerivAt ψ (orthL.comp (fderiv ℝ G a₀)) a₀ := by
    have h1 : HasStrictFDerivAt (fun a ↦ G a - q) (fderiv ℝ G a₀) a₀ :=
      (hG_cd.hasStrictFDerivAt (hG_cd.differentiableAt (by norm_num)).hasFDerivAt (by norm_num)).sub_const q
    exact orthL.hasStrictFDerivAt.comp a₀ h1
  -- Show `orthL ∘L fderiv ℝ G a₀ : Plane →L[ℝ] L₀` is injective, hence a linear equivalence.
  have hinj_df : Injective (orthL.comp (fderiv ℝ G a₀)) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    let w : E := fderiv ℝ G a₀ v
    have hw_L : w ∈ Submodule.span ℝ (range (chartVectors G a₀)) := by
      have hv_eq : v = v.1 • frame 0 + v.2 • frame 1 := by ext <;> simp
      change fderiv ℝ G a₀ v ∈ _
      rw [hv_eq, map_add, map_smul, map_smul]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    have hL_proj : (chartSurfacePlane G a₀ (hchart.regular.2.2 a₀ ha₀_V).2.2.2).val w = w :=
      Submodule.starProjection_eq_self_iff.mpr hw_L
    have hL0_zero : L₀.starProjection w = 0 := congrArg Subtype.val hv
    have hle : ‖w‖ ≤ τ_tilt * ‖w‖ := by
      have h1 : w = ((chartSurfacePlane G a₀ (hchart.regular.2.2 a₀ ha₀_V).2.2.2).val -
          L₀.starProjection) w := by
        simp [hL_proj, hL0_zero]
      calc ‖w‖ = ‖((chartSurfacePlane G a₀ (hchart.regular.2.2 a₀ ha₀_V).2.2.2).val -
              L₀.starProjection) w‖ := congrArg norm h1
        _ ≤ ‖(chartSurfacePlane G a₀ (hchart.regular.2.2 a₀ ha₀_V).2.2.2).val -
              L₀.starProjection‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ w
        _ ≤ τ_tilt * ‖w‖ := mul_le_mul_of_nonneg_right (htilt a₀ ha₀_V).le (norm_nonneg w)
    have hw0 : w = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg w])
    exact (hchart.regular.2.2 a₀ ha₀_V).2.2.1 (by rwa [map_zero])
  have hfin_eq : Module.finrank ℝ Plane = Module.finrank ℝ L₀ := by
    rw [hL₀]; simp
  let e_lin : Plane ≃ₗ[ℝ] L₀ :=
    LinearEquiv.ofBijective (orthL.comp (fderiv ℝ G a₀)).toLinearMap
      ⟨hinj_df, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hinj_df⟩
  let e_clm : Plane ≃L[ℝ] L₀ := e_lin.toContinuousLinearEquiv
  have hstrict_e : HasStrictFDerivAt ψ (e_clm : Plane →L[ℝ] L₀) a₀ := hψ_fderiv
  let e_loc : OpenPartialHomeomorph Plane L₀ := hstrict_e.toOpenPartialHomeomorph ψ
  have ha₀_src : a₀ ∈ e_loc.source := hstrict_e.mem_toOpenPartialHomeomorph_source
  have he_a₀ : e_loc a₀ = projL z := by
    change ψ a₀ = projL z; rw [hψ_eq, hGa₀]
  have hπz_tgt : projL z ∈ e_loc.target := he_a₀ ▸ e_loc.map_source ha₀_src
  -- Choose `ε_z > 0` so `ball (projL z) ε_z ⊆ e_loc.target` and `e_loc.symm '' ball (projL z) ε_z ⊆ V`.
  have hsymm_cont : ContinuousAt e_loc.symm (projL z) := e_loc.continuousOn_symm.continuousAt
    (e_loc.open_target.mem_nhds hπz_tgt)
  have hsymm_a₀ : e_loc.symm (projL z) = a₀ := by
    rw [← he_a₀]; exact e_loc.left_inv ha₀_src
  have hV_nhds : e_loc.symm ⁻¹' V ∈ 𝓝 (projL z) :=
    hsymm_cont.preimage_mem_nhds (by rw [hsymm_a₀]; exact hchart.2.1.mem_nhds ha₀_V)
  obtain ⟨ε_z, hε_z_pos, hε_z_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (e_loc.open_target.mem_nhds hπz_tgt) hV_nhds)
  -- Choose `δ_z > 0` so `ball z δ_z ⊆ U` and `p '' ball z δ_z ⊆ e_loc.source ∩ e_loc ⁻¹' ball (projL z) ε_z`.
  have hp_nhds : p ⁻¹' (e_loc.source ∩ ψ ⁻¹' ball (projL z) ε_z) ∈ 𝓝 z := by
    have h1 : e_loc.source ∩ ψ ⁻¹' ball (projL z) ε_z ∈ 𝓝 a₀ :=
      Filter.inter_mem (e_loc.open_source.mem_nhds ha₀_src)
        (hψ_cd.continuousAt.preimage_mem_nhds (by rw [hψ_eq, hGa₀]; exact Metric.ball_mem_nhds _ hε_z_pos))
    exact p.continuous.continuousAt.preimage_mem_nhds h1
  obtain ⟨δ_z, hδ_z_pos, hδ_z_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hchart.1.mem_nhds hz.2) hp_nhds)
  -- Define `u_z x := ⟪G (e_loc.symm x) - q, ν₀⟫_ℝ`.
  let u_z : L₀ → ℝ := fun x ↦ ⟪G (e_loc.symm x) - q, ν₀⟫_ℝ
  have hgraph_eq : ∀ x ∈ ball (projL z) ε_z, q + (x : E) + u_z x • ν₀ = G (e_loc.symm x) := by
    intro x hx
    have hx_tgt : x ∈ e_loc.target := (hε_z_sub hx).1
    have hπG : L₀.starProjection (G (e_loc.symm x) - q) = (x : E) := by
      have h1 : ψ (e_loc.symm x) = x := e_loc.right_inv hx_tgt
      exact congrArg Subtype.val h1
    have hd := orthogonal_decomp_of_surfacePlane_normal hdim hL₀ hν₀_orth hν₀_norm
      (G (e_loc.symm x) - q)
    rw [hπG] at hd
    change q + (x : E) + ⟪G (e_loc.symm x) - q, ν₀⟫_ℝ • ν₀ = G (e_loc.symm x)
    rw [add_assoc, ← hd, add_sub_cancel]
  refine ⟨ε_z, δ_z, u_z, hε_z_pos, hδ_z_pos, ?_, ?_, ?_, ?_⟩
  · dsimp only [u_z]; rw [hsymm_a₀, hGa₀]
  · intro x hx
    rw [hgraph_eq x hx]
    exact (hchart.regular.2.2 (e_loc.symm x) (hε_z_sub hx).2).1
  · intro x hx
    have hx_tgt : x ∈ e_loc.target := (hε_z_sub hx).1
    have hx_V : e_loc.symm x ∈ V := (hε_z_sub hx).2
    have hx_src : e_loc.symm x ∈ e_loc.source := e_loc.map_target hx_tgt
    have hG_cd_x : ContDiffAt ℝ 1 G (e_loc.symm x) :=
      hchart.2.2.2.2.contDiffAt (hchart.2.1.mem_nhds hx_V)
    have hG_fd_x : HasFDerivAt G (fderiv ℝ G (e_loc.symm x)) (e_loc.symm x) :=
      (hG_cd_x.differentiableAt (by norm_num)).hasFDerivAt
    have hψ_fderiv_x : HasStrictFDerivAt ψ (orthL.comp (fderiv ℝ G (e_loc.symm x))) (e_loc.symm x) :=
      orthL.hasStrictFDerivAt.comp (e_loc.symm x) ((hG_cd_x.hasStrictFDerivAt hG_fd_x (by norm_num)).sub_const q)
    -- Show `orthL ∘L fderiv ℝ G (e_loc.symm x)` is invertible at `e_loc.symm x` as well.
    have hinj_x : Injective (orthL.comp (fderiv ℝ G (e_loc.symm x))) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      let w : E := fderiv ℝ G (e_loc.symm x) v
      have hw_L : w ∈ Submodule.span ℝ (range (chartVectors G (e_loc.symm x))) := by
        have hv_eq : v = v.1 • frame 0 + v.2 • frame 1 := by ext <;> simp
        change fderiv ℝ G (e_loc.symm x) v ∈ _
        rw [hv_eq, map_add, map_smul, map_smul]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
      have hL_proj : (chartSurfacePlane G (e_loc.symm x) (hchart.regular.2.2 _ hx_V).2.2.2).val w = w :=
        Submodule.starProjection_eq_self_iff.mpr hw_L
      have hL0_zero : L₀.starProjection w = 0 := congrArg Subtype.val hv
      have hle : ‖w‖ ≤ τ_tilt * ‖w‖ := by
        have h1 : w = ((chartSurfacePlane G (e_loc.symm x) (hchart.regular.2.2 _ hx_V).2.2.2).val -
            L₀.starProjection) w := by simp [hL_proj, hL0_zero]
        calc ‖w‖ = ‖((chartSurfacePlane G (e_loc.symm x) (hchart.regular.2.2 _ hx_V).2.2.2).val -
                L₀.starProjection) w‖ := congrArg norm h1
          _ ≤ ‖(chartSurfacePlane G (e_loc.symm x) (hchart.regular.2.2 _ hx_V).2.2.2).val -
                L₀.starProjection‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ w
          _ ≤ τ_tilt * ‖w‖ := mul_le_mul_of_nonneg_right (htilt _ hx_V).le (norm_nonneg w)
      have hw0 : w = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg w])
      exact (hchart.regular.2.2 _ hx_V).2.2.1 (by rwa [map_zero])
    let e_x_lin : Plane ≃ₗ[ℝ] L₀ :=
      LinearEquiv.ofBijective (orthL.comp (fderiv ℝ G (e_loc.symm x))).toLinearMap
        ⟨hinj_x, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hinj_x⟩
    let e_x_clm : Plane ≃L[ℝ] L₀ := e_x_lin.toContinuousLinearEquiv
    have hsymm_hasfd : HasFDerivAt e_loc.symm (e_x_clm.symm : L₀ →L[ℝ] Plane) x := by
      refine HasFDerivAt.of_local_left_inverse
        (e_loc.continuousOn_symm.continuousAt (e_loc.open_target.mem_nhds hx_tgt))
        (hψ_fderiv_x.hasFDerivAt) ?_
      filter_upwards [e_loc.open_target.mem_nhds hx_tgt] with y hy
      exact e_loc.right_inv hy
    have hcomp_hasfd : HasFDerivAt (fun y ↦ G (e_loc.symm y) - q)
        ((fderiv ℝ G (e_loc.symm x)).comp (e_x_clm.symm : L₀ →L[ℝ] Plane)) x :=
      (hG_fd_x.sub_const q).comp x hsymm_hasfd
    have hu_hasfd : HasFDerivAt u_z
        ((innerSL ℝ ν₀).comp ((fderiv ℝ G (e_loc.symm x)).comp (e_x_clm.symm : L₀ →L[ℝ] Plane))) x := by
      have h1 : u_z = fun y ↦ innerSL ℝ ν₀ (G (e_loc.symm y) - q) := by
        funext y; dsimp only [u_z]; rw [innerSL_apply_apply, real_inner_comm]
      rw [h1]
      exact (innerSL ℝ ν₀).hasFDerivAt.comp x hcomp_hasfd
    refine ⟨hu_hasfd.differentiableAt, ?_⟩
    rw [hu_hasfd.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    let w : E := fderiv ℝ G (e_loc.symm x) (e_x_clm.symm v)
    have hw_L : w ∈ Submodule.span ℝ (range (chartVectors G (e_loc.symm x))) := by
      let v' : Plane := e_x_clm.symm v
      have hv_eq : v' = v'.1 • frame 0 + v'.2 • frame 1 := by ext <;> simp
      change fderiv ℝ G (e_loc.symm x) v' ∈ _
      rw [hv_eq, map_add, map_smul, map_smul]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    have hL_proj : (chartSurfacePlane G (e_loc.symm x) (hchart.regular.2.2 _ hx_V).2.2.2).val w = w :=
      Submodule.starProjection_eq_self_iff.mpr hw_L
    have hproj_w : L₀.starProjection w = (v : E) := by
      have h1 : e_x_clm (e_x_clm.symm v) = v := e_x_clm.apply_symm_apply v
      exact congrArg Subtype.val h1
    have hdiff_le : ‖w - (v : E)‖ ≤ τ_tilt * ‖w‖ := by
      have h1 : w - (v : E) =
          ((chartSurfacePlane G (e_loc.symm x) (hchart.regular.2.2 _ hx_V).2.2.2).val -
            L₀.starProjection) w := by
        simp [hL_proj, hproj_w]
      rw [h1]
      exact (ContinuousLinearMap.le_opNorm _ w).trans
        (mul_le_mul_of_nonneg_right (htilt _ hx_V).le (norm_nonneg w))
    have hw_norm_le : (1 - τ_tilt) * ‖w‖ ≤ ‖v‖ := by
      have htri : ‖w‖ - ‖(v : E)‖ ≤ ‖w - (v : E)‖ := norm_sub_norm_le w (v : E)
      have hv_coe : ‖(v : E)‖ = ‖v‖ := rfl
      rw [hv_coe] at htri
      linarith
    have hval_le : |⟪ν₀, w⟫_ℝ| ≤ ‖w - (v : E)‖ := by
      have hd := orthogonal_decomp_of_surfacePlane_normal hdim hL₀ hν₀_orth hν₀_norm w
      rw [hproj_w] at hd
      have hsub : w - (v : E) = ⟪w, ν₀⟫_ℝ • ν₀ := sub_eq_of_eq_add' hd
      rw [hsub, norm_smul, Real.norm_eq_abs, hν₀_norm, mul_one, real_inner_comm]
    change ‖⟪ν₀, w⟫_ℝ‖ ≤ (η / 2) * ‖v‖
    rw [Real.norm_eq_abs]
    have h1_sub_pos : 0 < 1 - τ_tilt := by linarith
    have hw_le' : ‖w‖ ≤ ‖v‖ / (1 - τ_tilt) := (le_div_iff₀ h1_sub_pos).mpr (by linarith)
    calc |⟪ν₀, w⟫_ℝ| ≤ ‖w - (v : E)‖ := hval_le
      _ ≤ τ_tilt * ‖w‖ := hdiff_le
      _ ≤ τ_tilt * (‖v‖ / (1 - τ_tilt)) := mul_le_mul_of_nonneg_left hw_le' hτ_pos.le
      _ = (τ_tilt / (1 - τ_tilt)) * ‖v‖ := by ring
      _ ≤ (η / 2) * ‖v‖ := mul_le_mul_of_nonneg_right hτ_eta (norm_nonneg v)
  · intro w ⟨hwA, hwb⟩
    have hwU : w ∈ U := (hδ_z_sub hwb).1
    have hpw_src : p w ∈ e_loc.source := (hδ_z_sub hwb).2.1
    have hGpw : G (p w) = w := (hchart.regular.1 w ⟨hwA, hwU⟩).2
    have hπw_mem : projL w ∈ ball (projL z) ε_z := by
      have h1 : ψ (p w) ∈ ball (projL z) ε_z := (hδ_z_sub hwb).2.2
      rwa [hψ_eq, hGpw] at h1
    refine ⟨hπw_mem, ?_⟩
    rw [hgraph_eq (projL w) hπw_mem]
    have hsymm_eq : e_loc.symm (projL w) = p w := by
      have h1 : e_loc (p w) = projL w := by change ψ (p w) = projL w; rw [hψ_eq, hGpw]
      rw [← h1]
      exact e_loc.left_inv hpw_src
    rw [hsymm_eq, hGpw]

/-- **Covering-space local trivialization** from properness + local `η/2`-Lipschitz graphs:
if `S_mid ⊆ E` is proper over an open set `Ω ⊆ L₀` under `projL z = L₀.starProjection (z - q)`
and every `z ∈ S_mid` has a local `C^1` graph `u_z`, then every `x ∈ Ω` has a finite
fiber `F_x` and an evenly covered ball `ball x ε_x ⊆ Ω`. -/
private theorem evenly_covered_of_proper_local_graph
    {L₀ : Submodule ℝ E} {ν₀ : E} (hν₀_orth : ν₀ ∈ L₀ᗮ) (hν₀_norm : ‖ν₀‖ = 1) (q : E)
    {S_mid : Set E} {Ω : Set L₀} {η : ℝ}
    (hΩ_open : IsOpen Ω)
    (hproper : ∀ K : Set L₀, IsCompact K → K ⊆ Ω →
      IsCompact (S_mid ∩ (fun w : E ↦ (⟨L₀.starProjection (w - q), L₀.starProjection_apply_mem _⟩ : L₀)) ⁻¹' K))
    (hloc : ∀ z ∈ S_mid,
      let projL : E → L₀ := fun w ↦ ⟨L₀.starProjection (w - q), L₀.starProjection_apply_mem _⟩
      ∃ (ε_z δ_z : ℝ) (u_z : L₀ → ℝ),
        0 < ε_z ∧ 0 < δ_z ∧ ball (projL z) ε_z ⊆ Ω ∧
        u_z (projL z) = ⟪z - q, ν₀⟫_ℝ ∧
        (∀ x ∈ ball (projL z) ε_z, q + (x : E) + u_z x • ν₀ ∈ S_mid) ∧
        (∀ x ∈ ball (projL z) ε_z, DifferentiableAt ℝ u_z x ∧ ‖fderiv ℝ u_z x‖ ≤ η / 2) ∧
        (∀ w ∈ S_mid ∩ ball z δ_z, projL w ∈ ball (projL z) ε_z ∧ w = q + (projL w : E) + u_z (projL w) • ν₀)) :
    let projL : E → L₀ := fun w ↦ ⟨L₀.starProjection (w - q), L₀.starProjection_apply_mem _⟩
    ∀ x ∈ Ω,
      (S_mid ∩ projL ⁻¹' {x}).Finite ∧
      ∃ ε_x > 0, ball x ε_x ⊆ Ω ∧
        ∃ (s : E → L₀ → E),
          (∀ z ∈ S_mid ∩ projL ⁻¹' {x},
            s z x = z ∧
            ContinuousOn (s z) (ball x ε_x) ∧
            (∀ y ∈ ball x ε_x, s z y ∈ S_mid ∧ projL (s z y) = y) ∧
            (∀ y ∈ ball x ε_x, DifferentiableAt ℝ (fun y' ↦ ⟪s z y' - q, ν₀⟫_ℝ) y ∧
              ‖fderiv ℝ (fun y' ↦ ⟪s z y' - q, ν₀⟫_ℝ) y‖ ≤ η / 2)) ∧
          (∀ z₁ ∈ S_mid ∩ projL ⁻¹' {x}, ∀ z₂ ∈ S_mid ∩ projL ⁻¹' {x}, z₁ ≠ z₂ →
            ∀ y ∈ ball x ε_x, s z₁ y ≠ s z₂ y) ∧
          (∀ w ∈ S_mid, projL w ∈ ball x ε_x →
            ∃ z ∈ S_mid ∩ projL ⁻¹' {x}, w = s z (projL w)) := by
  classical
  intro projL x hx
  have hπ_cont : Continuous projL :=
    (L₀.orthogonalProjectionOnto.continuous.comp (continuous_id.sub continuous_const))
  let F_x : Set E := S_mid ∩ projL ⁻¹' {x}
  have hFx_comp : IsCompact F_x := hproper {x} isCompact_singleton (singleton_subset_iff.mpr hx)
  have hFx_disc : ∀ z ∈ F_x, ∃ δ > 0, F_x ∩ ball z δ = {z} := by
    intro z ⟨hzS, hzx⟩
    obtain ⟨ε_z, δ_z, u_z, _, hδ_z, _, _, _, _, huniq⟩ := hloc z hzS
    refine ⟨δ_z, hδ_z, ?_⟩
    ext w
    constructor
    · rintro ⟨⟨hwS, hwx⟩, hwb⟩
      have h1 : w = q + (projL w : E) + u_z (projL w) • ν₀ := (huniq w ⟨hwS, hwb⟩).2
      have hπ_eq : projL w = projL z := hwx.trans hzx.symm
      have h2 : z = q + (projL z : E) + u_z (projL z) • ν₀ := (huniq z ⟨hzS, mem_ball_self hδ_z⟩).2
      exact mem_singleton_iff.mpr (by rw [h1, h2, hπ_eq])
    · rintro rfl
      exact ⟨⟨hzS, hzx⟩, mem_ball_self hδ_z⟩
  have hFx_fin : F_x.Finite := by
    choose δ_f hδ_f_pos hδ_f_eq using fun z : ↥F_x ↦ hFx_disc z.1 z.2
    obtain ⟨t, ht⟩ := hFx_comp.elim_finite_subcover
      (fun z : ↥F_x ↦ ball z.1 (δ_f z)) (fun _ ↦ isOpen_ball)
      (fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (hδ_f_pos ⟨z, hz⟩)⟩)
    have hsub : F_x ⊆ (t.image Subtype.val : Set E) := by
      intro w hw
      obtain ⟨z, hz_t, hwb⟩ := mem_iUnion₂.mp (ht hw)
      have hweq : w = z.1 := mem_singleton_iff.mp (hδ_f_eq z ▸ ⟨hw, hwb⟩)
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨z, hz_t, hweq.symm⟩)
    exact (t.image Subtype.val).finite_toSet.subset hsub
  refine ⟨hFx_fin, ?_⟩
  obtain ⟨r_Ω, hr_Ω, hball_Ω⟩ := Metric.isOpen_iff.mp hΩ_open x hx
  let ε₀ : ℝ := r_Ω / 2
  have hε₀_pos : 0 < ε₀ := half_pos hr_Ω
  have hcb_Ω : closedBall x ε₀ ⊆ Ω := (closedBall_subset_ball (half_lt_self hr_Ω)).trans hball_Ω
  let F_fin : Finset E := hFx_fin.toFinset
  have hF_mem : ∀ z, z ∈ F_fin ↔ z ∈ F_x := fun z ↦ hFx_fin.mem_toFinset
  choose ε_g δ_g u_g hε_g hδ_g hΩ_g hu_z_g hmem_g hdiff_g huniq_g using fun z : ↥F_x ↦ hloc z.1 z.2.1
  have hsep : ∃ δ > 0, (∀ z : ↥F_x, δ ≤ δ_g z) ∧
      ∀ z₁ ∈ F_x, ∀ z₂ ∈ F_x, z₁ ≠ z₂ → 2 * δ ≤ dist z₁ z₂ := by
    by_cases hne : F_fin.Nonempty
    · let d₁ : ℝ := F_fin.inf' hne fun z ↦ if h : z ∈ F_x then δ_g ⟨z, h⟩ else 1
      have hd₁_pos : 0 < d₁ := by
        rw [Finset.lt_inf'_iff]; intro z hz
        have hzx : z ∈ F_x := (hF_mem z).mp hz
        simp only [dite_eq_left hzx]; exact hδ_g ⟨z, hzx⟩
      let pairs := (F_fin ×ˢ F_fin).filter fun p ↦ p.1 ≠ p.2
      by_cases hp : pairs.Nonempty
      · let d₂ : ℝ := pairs.inf' hp fun p ↦ dist p.1 p.2 / 2
        have hd₂_pos : 0 < d₂ := by
          rw [Finset.lt_inf'_iff]; intro p hp_mem
          have hne_p : p.1 ≠ p.2 := (Finset.mem_filter.mp hp_mem).2
          exact half_pos (dist_pos.mpr hne_p)
        refine ⟨min d₁ d₂, lt_min hd₁_pos hd₂_pos, fun z ↦ ?_, fun z₁ h₁ z₂ h₂ hne' ↦ ?_⟩
        · have hle := Finset.inf'_le (f := fun w ↦ if h : w ∈ F_x then δ_g ⟨w, h⟩ else 1)
            ((hF_mem z.1).mpr z.2)
          simp only [dite_eq_left z.2] at hle
          exact (min_le_left _ _).trans hle
        · have hmem_p : (z₁, z₂) ∈ pairs :=
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(hF_mem z₁).mpr h₁, (hF_mem z₂).mpr h₂⟩, hne'⟩
          have hle := Finset.inf'_le (f := fun p : E × E ↦ dist p.1 p.2 / 2) hmem_p
          linarith [min_le_right d₁ d₂]
      · refine ⟨d₁, hd₁_pos, fun z ↦ ?_, fun z₁ h₁ z₂ h₂ hne' ↦ ?_⟩
        · have hle := Finset.inf'_le (f := fun w ↦ if h : w ∈ F_x then δ_g ⟨w, h⟩ else 1)
            ((hF_mem z.1).mpr z.2)
          simp only [dite_eq_left z.2] at hle; exact hle
        · exfalso
          exact hp ⟨(z₁, z₂), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨(hF_mem z₁).mpr h₁, (hF_mem z₂).mpr h₂⟩, hne'⟩⟩
    · refine ⟨1, zero_lt_one, fun z ↦ (hne ⟨z.1, (hF_mem z.1).mpr z.2⟩).elim,
        fun z₁ h₁ ↦ (hne ⟨z₁, (hF_mem z₁).mpr h₁⟩).elim⟩
  obtain ⟨δ, hδ_pos, hδ_le_g, hδ_sep⟩ := hsep
  have hcov_ball : ∃ ε₁ > 0, ε₁ ≤ ε₀ ∧
      S_mid ∩ projL ⁻¹' ball x ε₁ ⊆ ⋃ z ∈ F_x, ball z δ := by
    let K_bad : Set E := (S_mid ∩ projL ⁻¹' closedBall x ε₀) \ ⋃ z ∈ F_x, ball z δ
    have hK_comp : IsCompact K_bad :=
      (hproper (closedBall x ε₀) (isCompact_closedBall x ε₀) hcb_Ω).diff
        (isOpen_biUnion fun _ _ ↦ isOpen_ball)
    have hπK_closed : IsClosed (projL '' K_bad) := (hK_comp.image hπ_cont).isClosed
    have hx_not : x ∉ projL '' K_bad := by
      rintro ⟨w, ⟨⟨hwS, _⟩, hw_not⟩, hπw⟩
      have hwF : w ∈ F_x := ⟨hwS, hπw⟩
      exact hw_not (mem_biUnion hwF (mem_ball_self hδ_pos))
    obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.mp hπK_closed.isOpen_compl x hx_not
    refine ⟨min r₁ ε₀, lt_min hr₁ hε₀_pos, min_le_right _ _, fun w ⟨hwS, hwb⟩ ↦ ?_⟩
    by_contra hnot
    have hw_cb : projL w ∈ closedBall x ε₀ :=
      ball_subset_closedBall (ball_subset_ball (min_le_right _ _) hwb)
    have hw_in_K : w ∈ K_bad := ⟨⟨hwS, hw_cb⟩, hnot⟩
    exact hr₁_sub (ball_subset_ball (min_le_left _ _) hwb) ⟨w, hw_in_K, rfl⟩
  obtain ⟨ε₁, hε₁_pos, hε₁_le, hε₁_cov⟩ := hcov_ball
  let s : E → L₀ → E := fun z y ↦
    if h : z ∈ F_x then q + (y : E) + u_g ⟨z, h⟩ y • ν₀ else z
  have hε_small : ∃ ε_x > 0, ε_x ≤ ε₁ ∧
      ∀ z : ↥F_x, ε_x ≤ ε_g z ∧ ∀ y ∈ ball x ε_x, s z.1 y ∈ ball z.1 δ := by
    by_cases hne : F_fin.Nonempty
    · have hpt : ∀ z : ↥F_x, ∃ r_z > 0, r_z ≤ ε_g z ∧ ∀ y ∈ ball x r_z, s z.1 y ∈ ball z.1 δ := by
        intro z
        have hπz : projL z.1 = x := z.2.2
        have hu_cont : ContinuousOn (u_g z) (ball x (ε_g z)) := fun y hy ↦ by
          have hy' : y ∈ ball (projL z.1) (ε_g z) := by rwa [hπz]
          exact (hdiff_g z y hy').1.continuousAt.continuousWithinAt
        have hs_cont : ContinuousAt (s z.1) x := by
          have heq : s z.1 = fun y : L₀ ↦ q + (y : E) + u_g z y • ν₀ := by
            funext y; simp [s, dite_eq_left z.2]
          rw [heq]
          have h1 : ContinuousAt (u_g z) x := hu_cont.continuousAt (Metric.ball_mem_nhds x (hε_g z))
          exact (continuousAt_const.add continuous_subtype_val.continuousAt).add
            (h1.smul continuousAt_const)
        have hsz_x : s z.1 x = z.1 := by
          simp only [s, dite_eq_left z.2]
          have h1 : z.1 = q + (projL z.1 : E) + u_g z (projL z.1) • ν₀ :=
            (huniq_g z z.1 ⟨z.2.1, mem_ball_self (hδ_g z)⟩).2
          rw [hπz] at h1
          exact h1.symm
        obtain ⟨r_z, hr_z, hr_sub⟩ := Metric.mem_nhds_iff.mp
          (Filter.inter_mem (Metric.ball_mem_nhds x (hε_g z))
            (hs_cont.preimage_mem_nhds (by rw [hsz_x]; exact Metric.ball_mem_nhds z.1 hδ_pos)))
        exact ⟨min r_z (ε_g z), lt_min hr_z (hε_g z), min_le_right _ _,
          fun y hy ↦ (hr_sub (ball_subset_ball (min_le_left _ _) hy)).2⟩
      choose r_z hr_z_pos hr_z_le hr_z_ball using hpt
      let ε_min : ℝ := F_fin.inf' hne fun z ↦ if h : z ∈ F_x then r_z ⟨z, h⟩ else 1
      have hε_min_pos : 0 < ε_min := by
        rw [Finset.lt_inf'_iff]; intro z hz
        have hzx : z ∈ F_x := (hF_mem z).mp hz
        simp only [dite_eq_left hzx]; exact hr_z_pos ⟨z, hzx⟩
      refine ⟨min ε₁ ε_min, lt_min hε₁_pos hε_min_pos, min_le_left _ _, fun z ↦ ?_⟩
      have hle_z : ε_min ≤ r_z z := by
        have h1 := Finset.inf'_le (f := fun w ↦ if h : w ∈ F_x then r_z ⟨w, h⟩ else 1)
          ((hF_mem z.1).mpr z.2)
        simpa only [dite_eq_left z.2] using h1
      exact ⟨((min_le_right _ _).trans hle_z).trans (hr_z_le z),
        fun y hy ↦ hr_z_ball z y (ball_subset_ball ((min_le_right _ _).trans hle_z) hy)⟩
    · exact ⟨ε₁, hε₁_pos, le_rfl, fun z ↦ (hne ⟨z.1, (hF_mem z.1).mpr z.2⟩).elim⟩
  obtain ⟨ε_x, hε_x_pos, hε_x_le, hε_x_spec⟩ := hε_small
  have hproj_ν0 : L₀.starProjection ν₀ = 0 :=
    congrArg Subtype.val (L₀.orthogonalProjectionOnto_apply_of_mem_orthogonal hν₀_orth)
  refine ⟨ε_x, hε_x_pos, (ball_subset_ball (hε_x_le.trans hε₁_le)).trans
    (ball_subset_closedBall.trans hcb_Ω), s, ?_, ?_, ?_⟩
  · intro z hz
    have hπz : projL z = x := hz.2
    have hε_le_g : ε_x ≤ ε_g ⟨z, hz⟩ := (hε_x_spec ⟨z, hz⟩).1
    have hs_eq : ∀ y : L₀, s z y = q + (y : E) + u_g ⟨z, hz⟩ y • ν₀ := fun y ↦ by
      dsimp only [s]; rw [dite_eq_left hz]
    have hsz_x : s z x = z := by
      rw [hs_eq x]
      have h1 : z = q + (projL z : E) + u_g ⟨z, hz⟩ (projL z) • ν₀ :=
        (huniq_g ⟨z, hz⟩ z ⟨hz.1, mem_ball_self (hδ_g ⟨z, hz⟩)⟩).2
      rw [hπz] at h1
      exact h1.symm
    have hinner_eq : ∀ y : L₀, ⟪s z y - q, ν₀⟫_ℝ = u_g ⟨z, hz⟩ y := by
      intro y
      rw [hs_eq y]
      have hsub : q + (y : E) + u_g ⟨z, hz⟩ y • ν₀ - q = (y : E) + u_g ⟨z, hz⟩ y • ν₀ := by abel
      rw [hsub, inner_add_left, (Submodule.mem_orthogonal L₀ ν₀).mp hν₀_orth _ y.property,
        zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq, hν₀_norm, one_pow, mul_one]
    have hu_cont : ContinuousOn (u_g ⟨z, hz⟩) (ball x ε_x) := fun y hy ↦ by
      have hy' : y ∈ ball (projL z) (ε_g ⟨z, hz⟩) := by
        rw [hπz]; exact ball_subset_ball hε_le_g hy
      exact (hdiff_g ⟨z, hz⟩ y hy').1.continuousAt.continuousWithinAt
    refine ⟨hsz_x, ?_, ?_, ?_⟩
    · have h1 : s z = fun y : L₀ ↦ q + (y : E) + u_g ⟨z, hz⟩ y • ν₀ := funext hs_eq
      rw [h1]
      exact (continuousOn_const.add continuous_subtype_val.continuousOn).add
        (hu_cont.smul continuousOn_const)
    · intro y hy
      have hy_g : y ∈ ball (projL z) (ε_g ⟨z, hz⟩) := by
        rw [hπz]; exact ball_subset_ball hε_le_g hy
      refine ⟨by rw [hs_eq y]; exact hmem_g ⟨z, hz⟩ y hy_g, ?_⟩
      ext
      change L₀.starProjection (s z y - q) = (y : E)
      rw [hs_eq y]
      have hsub : q + (y : E) + u_g ⟨z, hz⟩ y • ν₀ - q = (y : E) + u_g ⟨z, hz⟩ y • ν₀ := by abel
      rw [hsub, map_add, map_smul, hproj_ν0, smul_zero, add_zero,
        Submodule.starProjection_eq_self_iff.mpr y.property]
    · intro y hy
      have hfun : (fun y' : L₀ ↦ ⟪s z y' - q, ν₀⟫_ℝ) = u_g ⟨z, hz⟩ := funext hinner_eq
      rw [hfun]
      have hy' : y ∈ ball (projL z) (ε_g ⟨z, hz⟩) := by
        rw [hπz]; exact ball_subset_ball hε_le_g hy
      exact hdiff_g ⟨z, hz⟩ y hy'
  · intro z₁ h₁ z₂ h₂ hne y hy heq
    have h1b : s z₁ y ∈ ball z₁ δ := (hε_x_spec ⟨z₁, h₁⟩).2 y hy
    have h2b : s z₂ y ∈ ball z₂ δ := (hε_x_spec ⟨z₂, h₂⟩).2 y hy
    rw [heq] at h1b
    have htri := dist_triangle z₁ (s z₂ y) z₂
    rw [dist_comm z₁ (s z₂ y)] at htri
    have hd1 : dist (s z₂ y) z₁ < δ := mem_ball.mp h1b
    have hd2 : dist (s z₂ y) z₂ < δ := mem_ball.mp h2b
    linarith [hδ_sep z₁ h₁ z₂ h₂ hne]
  · intro w hwS hwb
    have hcov := hε₁_cov ⟨hwS, ball_subset_ball hε_x_le hwb⟩
    obtain ⟨z, hzF, hwbz⟩ := mem_iUnion₂.mp hcov
    refine ⟨z, hzF, ?_⟩
    have hwbz' : w ∈ ball z (δ_g ⟨z, hzF⟩) := ball_subset_ball (hδ_le_g ⟨z, hzF⟩) hwbz
    have h1 := (huniq_g ⟨z, hzF⟩ w ⟨hwS, hwbz'⟩).2
    simpa only [s, dite_eq_left hzF] using h1

/-- **Uniqueness of continuous path lifts** when `projL` is locally injective on `S_mid`. -/
private theorem path_lifting_unique
    {L₀ : Submodule ℝ E} {q : E} {S_mid : Set E}
    (hloc_inj : ∀ z ∈ S_mid, ∃ δ > 0,
      Set.InjOn (fun w : E ↦ (⟨L₀.starProjection (w - q), L₀.starProjection_apply_mem _⟩ : L₀))
        (S_mid ∩ ball z δ))
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → L₀}
    {Γ₁ Γ₂ : ℝ → E}
    (hΓ₁_cont : ContinuousOn Γ₁ (Icc a b)) (hΓ₂_cont : ContinuousOn Γ₂ (Icc a b))
    (hΓ₁_lift : ∀ t ∈ Icc a b, Γ₁ t ∈ S_mid ∧
      (⟨L₀.starProjection (Γ₁ t - q), L₀.starProjection_apply_mem _⟩ : L₀) = γ t)
    (hΓ₂_lift : ∀ t ∈ Icc a b, Γ₂ t ∈ S_mid ∧
      (⟨L₀.starProjection (Γ₂ t - q), L₀.starProjection_apply_mem _⟩ : L₀) = γ t)
    (hinit : Γ₁ a = Γ₂ a) :
    ∀ t ∈ Icc a b, Γ₁ t = Γ₂ t := by
  let A : Set ↥(Icc a b) := {t | Γ₁ t.1 = Γ₂ t.1}
  have hΓ₁_c : Continuous (fun t : ↥(Icc a b) ↦ Γ₁ t.1) :=
    hΓ₁_cont.comp_continuous continuous_subtype_val fun t ↦ t.2
  have hΓ₂_c : Continuous (fun t : ↥(Icc a b) ↦ Γ₂ t.1) :=
    hΓ₂_cont.comp_continuous continuous_subtype_val fun t ↦ t.2
  have hA_closed : IsClosed A := isClosed_eq hΓ₁_c hΓ₂_c
  have hA_open : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    obtain ⟨δ, hδ, hinj⟩ := hloc_inj (Γ₁ t.1) (hΓ₁_lift t.1 t.2).1
    have h1 : (fun u : ↥(Icc a b) ↦ Γ₁ u.1) ⁻¹' ball (Γ₁ t.1) δ ∈ 𝓝 t :=
      hΓ₁_c.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hδ)
    have h2 : (fun u : ↥(Icc a b) ↦ Γ₂ u.1) ⁻¹' ball (Γ₁ t.1) δ ∈ 𝓝 t :=
      hΓ₂_c.continuousAt.preimage_mem_nhds (by rw [← ht]; exact Metric.ball_mem_nhds _ hδ)
    filter_upwards [h1, h2] with u hu1 hu2
    exact hinj ⟨(hΓ₁_lift u.1 u.2).1, hu1⟩ ⟨(hΓ₂_lift u.1 u.2).1, hu2⟩
      ((hΓ₁_lift u.1 u.2).2.trans (hΓ₂_lift u.1 u.2).2.symm)
  have : PreconnectedSpace ↥(Icc a b) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hA_eq : A = univ := IsClopen.eq_univ ⟨hA_closed, hA_open⟩
    ⟨⟨a, left_mem_Icc.mpr hab⟩, hinit⟩
  intro t ht
  have : (⟨t, ht⟩ : ↥(Icc a b)) ∈ A := hA_eq ▸ trivial
  exact this

/-- **Existence of continuous path lifts** for an evenly covered map `projL : S_mid → Ω`. -/
private theorem path_lifting_exists
    {L₀ : Submodule ℝ E} {q : E} {S_mid : Set E} {Ω : Set L₀}
    (heven : let projL : E → L₀ := fun w ↦ ⟨L₀.starProjection (w - q), L₀.starProjection_apply_mem _⟩
      ∀ x ∈ Ω, ∃ ε_x > 0, ∃ s : E → L₀ → E,
        (∀ z ∈ S_mid ∩ projL ⁻¹' {x},
          s z x = z ∧ ContinuousOn (s z) (ball x ε_x) ∧
          (∀ y ∈ ball x ε_x, s z y ∈ S_mid ∧ projL (s z y) = y)) ∧
        (∀ w ∈ S_mid, projL w ∈ ball x ε_x → ∃ z ∈ S_mid ∩ projL ⁻¹' {x}, w = s z (projL w)))
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → L₀} (hγ_cont : ContinuousOn γ (Icc a b))
    (hγ_mem : ∀ t ∈ Icc a b, γ t ∈ Ω)
    {z₀ : E} (hz₀_S : z₀ ∈ S_mid)
    (hz₀_π : (⟨L₀.starProjection (z₀ - q), L₀.starProjection_apply_mem _⟩ : L₀) = γ a) :
    ∃ Γ : ℝ → E,
      ContinuousOn Γ (Icc a b) ∧ Γ a = z₀ ∧
      ∀ t ∈ Icc a b, Γ t ∈ S_mid ∧
        (⟨L₀.starProjection (Γ t - q), L₀.starProjection_apply_mem _⟩ : L₀) = γ t := by
  classical
  let projL : E → L₀ := fun w ↦ ⟨L₀.starProjection (w - q), L₀.starProjection_apply_mem _⟩
  by_cases heq : a = b
  · subst heq
    refine ⟨fun _ ↦ z₀, continuousOn_const, rfl, fun t ht ↦ ?_⟩
    have hta : t = a := le_antisymm ht.2 ht.1
    subst hta
    exact ⟨hz₀_S, hz₀_π⟩
  have hlt : a < b := lt_of_le_of_ne hab heq
  choose ε_e hε_e s_e hs_e hs_cov using fun x : ↥Ω ↦ heven x.1 x.2
  have hγ_uc : UniformContinuousOn γ (Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hγ_cont
  have hK_img : IsCompact (γ '' Icc a b) := isCompact_Icc.image_of_continuousOn hγ_cont
  obtain ⟨r_L, hr_L_pos, hr_L_cov⟩ := lebesgue_number_lemma_of_metric hK_img
    (c := fun x : ↥Ω ↦ ball x.1 (ε_e x)) (fun _ ↦ isOpen_ball)
    (fun y ⟨t, ht, hy⟩ ↦ mem_iUnion.mpr ⟨⟨y, hy ▸ hγ_mem t ht⟩, mem_ball_self (hε_e _)⟩)
  obtain ⟨δ_t, hδ_t_pos, hδ_t⟩ := Metric.uniformContinuousOn_iff.mp hγ_uc r_L hr_L_pos
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ_t)
  let M_step : ℕ := N + 1
  have hM_pos : (0 : ℝ) < (M_step : ℝ) := by positivity
  have hstep_lt : (b - a) / (M_step : ℝ) < δ_t := by
    rw [div_lt_iff₀ hM_pos]
    have h1 : (b - a) / δ_t < (M_step : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ N)
    have h2 := (div_lt_iff₀ hδ_t_pos).mp h1
    linarith
  let t_pt (k : ℕ) : ℝ := a + (k : ℝ) * ((b - a) / (M_step : ℝ))
  have ht_pt_0 : t_pt 0 = a := by simp [t_pt]
  have ht_pt_M : t_pt M_step = b := by
    dsimp only [t_pt]; field_simp [hM_pos.ne']; ring
  have ht_pt_mono : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → t_pt k₁ ≤ t_pt k₂ := fun k₁ k₂ hle ↦ by
    dsimp only [t_pt]
    have hstep_nn : 0 ≤ (b - a) / (M_step : ℝ) := div_nonneg (sub_nonneg.mpr hab) hM_pos.le
    have hcast : (k₁ : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hle
    nlinarith
  have ht_pt_mem : ∀ k ≤ M_step, t_pt k ∈ Icc a b := fun k hk ↦
    ⟨ht_pt_0 ▸ ht_pt_mono 0 k (Nat.zero_le k), ht_pt_M ▸ ht_pt_mono k M_step hk⟩
  have hind : ∀ k : ℕ, k ≤ M_step →
      ∃ Γ : ℝ → E, ContinuousOn Γ (Icc a (t_pt k)) ∧ Γ a = z₀ ∧
        ∀ t ∈ Icc a (t_pt k), Γ t ∈ S_mid ∧ projL (Γ t) = γ t := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [ht_pt_0]
      refine ⟨fun _ ↦ z₀, continuousOn_const, rfl, fun t ht ↦ ?_⟩
      have hta : t = a := le_antisymm ht.2 ht.1
      subst hta; exact ⟨hz₀_S, hz₀_π⟩
    | succ k ih =>
      intro hk_le
      obtain ⟨Γ_prev, hΓ_cont, hΓ_0, hΓ_lift⟩ := ih (Nat.le_of_succ_le hk_le)
      let t_k := t_pt k
      let t_k1 := t_pt (k + 1)
      have htk_mem : t_k ∈ Icc a b := ht_pt_mem k (Nat.le_of_succ_le hk_le)
      have htk1_mem : t_k1 ∈ Icc a b := ht_pt_mem (k + 1) hk_le
      have htk_le : t_k ≤ t_k1 := ht_pt_mono k (k + 1) (Nat.le_succ k)
      obtain ⟨x_c, hx_c_sub⟩ := hr_L_cov (γ t_k) ⟨t_k, htk_mem, rfl⟩
      have hsub_ball : ∀ t ∈ Icc t_k t_k1, γ t ∈ ball x_c.1 (ε_e x_c) := by
        intro t ht
        have ht_ab : t ∈ Icc a b := ⟨htk_mem.1.trans ht.1, ht.2.trans htk1_mem.2⟩
        have hdt : dist t t_k < δ_t := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          have hdiff : t_k1 - t_k = (b - a) / (M_step : ℝ) := by
            dsimp only [t_k1, t_k, t_pt]; push_cast; ring
          linarith [ht.2]
        exact hx_c_sub (mem_ball.mpr (hδ_t t ht_ab t_k htk_mem hdt))
      have hΓ_tk := hΓ_lift t_k ⟨htk_mem.1, le_rfl⟩
      have hΓ_tk_ball : projL (Γ_prev t_k) ∈ ball x_c.1 (ε_e x_c) := by
        rw [hΓ_tk.2]; exact hsub_ball t_k ⟨le_rfl, htk_le⟩
      obtain ⟨z_k, hz_k_F, hΓ_tk_eq⟩ := hs_cov x_c (Γ_prev t_k) hΓ_tk.1 hΓ_tk_ball
      change Γ_prev t_k = s_e x_c z_k (projL (Γ_prev t_k)) at hΓ_tk_eq
      rw [hΓ_tk.2] at hΓ_tk_eq
      let Γ_new : ℝ → E := fun t ↦ if t ≤ t_k then Γ_prev t else s_e x_c z_k (γ t)
      have hΓ_new_left : ∀ t ∈ Icc a t_k, Γ_new t = Γ_prev t := fun t ht ↦ by simp [Γ_new, ht.2]
      have hΓ_new_right : ∀ t ∈ Icc t_k t_k1, Γ_new t = s_e x_c z_k (γ t) := by
        intro t ht
        by_cases hle : t ≤ t_k
        · have hteq : t = t_k := le_antisymm hle ht.1
          subst hteq; simp only [Γ_new, le_rfl, ↓reduceIte, hΓ_tk_eq]
        · simp only [Γ_new, hle, ↓reduceIte]
      have hcont_left : ContinuousOn Γ_new (Icc a t_k) := hΓ_cont.congr hΓ_new_left
      have hcont_right : ContinuousOn Γ_new (Icc t_k t_k1) := by
        have hsub_Icc : Icc t_k t_k1 ⊆ Icc a b := fun t ht ↦ ⟨htk_mem.1.trans ht.1, ht.2.trans htk1_mem.2⟩
        refine ((hs_e x_c z_k hz_k_F).2.1.comp (hγ_cont.mono hsub_Icc)
          (fun t ht ↦ hsub_ball t ht)).congr hΓ_new_right
      have hunion : Icc a t_k1 = Icc a t_k ∪ Icc t_k t_k1 :=
        (Icc_union_Icc_eq_Icc htk_mem.1 htk_le).symm
      have hcont_new : ContinuousOn Γ_new (Icc a t_k1) := by
        rw [hunion]
        exact hcont_left.union_of_isClosed hcont_right isClosed_Icc isClosed_Icc
      refine ⟨Γ_new, hcont_new, by rw [hΓ_new_left a ⟨le_rfl, htk_mem.1⟩, hΓ_0], fun t ht ↦ ?_⟩
      by_cases hle : t ≤ t_k
      · rw [hΓ_new_left t ⟨ht.1, hle⟩]; exact hΓ_lift t ⟨ht.1, hle⟩
      · have ht_r : t ∈ Icc t_k t_k1 := ⟨le_of_not_ge hle, ht.2⟩
        rw [hΓ_new_right t ht_r]
        exact (hs_e x_c z_k hz_k_F).2.2 (γ t) (hsub_ball t ht_r)
  simpa only [ht_pt_M] using hind M_step le_rfl

/-- **Homotopy invariance of lifted circle endpoints**:
given an evenly covered map `projL : S_mid → Ω` over an open set `Ω ⊆ L₀` and a continuous
homotopy `H : ℝ × ℝ → L₀` on `Icc s_a s_b ×ˢ Icc 0 T` into `Ω`, the lifted endpoint
`s ↦ Γ_s T` (where `Γ_s` lifts `t ↦ H (s, t)` starting at a continuous lift `Γ_init s`
of `s ↦ H (s, 0)`) is continuous on `Icc s_a s_b`. -/
private theorem continuousOn_homotopy_lift_endpoint
    {L₀ : Submodule ℝ E} {q : E} {S_mid : Set E} {Ω : Set L₀}
    (hloc_inj : ∀ z ∈ S_mid, ∃ δ > 0,
      Set.InjOn (fun w : E ↦ (⟨L₀.starProjection (w - q), L₀.starProjection_apply_mem _⟩ : L₀))
        (S_mid ∩ ball z δ))
    (heven : let projL : E → L₀ := fun w ↦ ⟨L₀.starProjection (w - q), L₀.starProjection_apply_mem _⟩
      ∀ x ∈ Ω, ∃ ε_x > 0, ∃ s : E → L₀ → E,
        (∀ z ∈ S_mid ∩ projL ⁻¹' {x},
          s z x = z ∧ ContinuousOn (s z) (ball x ε_x) ∧
          (∀ y ∈ ball x ε_x, s z y ∈ S_mid ∧ projL (s z y) = y)) ∧
        (∀ z₁ ∈ S_mid ∩ projL ⁻¹' {x}, ∀ z₂ ∈ S_mid ∩ projL ⁻¹' {x}, z₁ ≠ z₂ →
          ∀ y ∈ ball x ε_x, s z₁ y ≠ s z₂ y) ∧
        (∀ w ∈ S_mid, projL w ∈ ball x ε_x → ∃ z ∈ S_mid ∩ projL ⁻¹' {x}, w = s z (projL w)))
    {s_a s_b T : ℝ} (_hs_ab : s_a ≤ s_b) (hT : 0 ≤ T)
    {H : ℝ × ℝ → L₀} (hH_cont : ContinuousOn H (Icc s_a s_b ×ˢ Icc 0 T))
    (hH_mem : ∀ p ∈ Icc s_a s_b ×ˢ Icc 0 T, H p ∈ Ω)
    {Γ_init : ℝ → E} (hΓi_cont : ContinuousOn Γ_init (Icc s_a s_b))
    (_hΓi_lift : ∀ s ∈ Icc s_a s_b, Γ_init s ∈ S_mid ∧
      (⟨L₀.starProjection (Γ_init s - q), L₀.starProjection_apply_mem _⟩ : L₀) = H (s, 0))
    {Γ : ℝ → ℝ → E}
    (hΓ_cont : ∀ s ∈ Icc s_a s_b, ContinuousOn (Γ s) (Icc 0 T))
    (hΓ_0 : ∀ s ∈ Icc s_a s_b, Γ s 0 = Γ_init s)
    (hΓ_lift : ∀ s ∈ Icc s_a s_b, ∀ t ∈ Icc 0 T, Γ s t ∈ S_mid ∧
      (⟨L₀.starProjection (Γ s t - q), L₀.starProjection_apply_mem _⟩ : L₀) = H (s, t)) :
    ContinuousOn (fun s ↦ Γ s T) (Icc s_a s_b) := by
  classical
  let projL : E → L₀ := fun w ↦ ⟨L₀.starProjection (w - q), L₀.starProjection_apply_mem _⟩
  choose ε_e hε_e s_e hs_e hs_disj hs_cov using fun x : ↥Ω ↦ heven x.1 x.2
  intro s₀ hs₀
  -- Compactness of `{s₀} × Icc 0 T`: uniform continuity of `H` on `Icc s_a s_b ×ˢ Icc 0 T`.
  have hK_H : IsCompact (H '' (Icc s_a s_b ×ˢ Icc 0 T)) :=
    (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hH_cont
  obtain ⟨r_L, hr_L_pos, hr_L_cov⟩ := lebesgue_number_lemma_of_metric hK_H
    (c := fun x : ↥Ω ↦ ball x.1 (ε_e x)) (fun _ ↦ isOpen_ball)
    (fun y ⟨p, hp, hy⟩ ↦ mem_iUnion.mpr ⟨⟨y, hy ▸ hH_mem p hp⟩, mem_ball_self (hε_e _)⟩)
  have hH_uc : UniformContinuousOn H (Icc s_a s_b ×ˢ Icc 0 T) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hH_cont
  obtain ⟨δ_H, hδ_H_pos, hδ_H⟩ := Metric.uniformContinuousOn_iff.mp hH_uc r_L hr_L_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (T / δ_H)
  let M_step : ℕ := N + 1
  have hM_pos : (0 : ℝ) < (M_step : ℝ) := by positivity
  have hstep_lt : T / (M_step : ℝ) < δ_H := by
    rw [div_lt_iff₀ hM_pos]
    have h1 : T / δ_H < (M_step : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ N)
    have h2 := (div_lt_iff₀ hδ_H_pos).mp h1
    linarith
  let t_pt (k : ℕ) : ℝ := (k : ℝ) * (T / (M_step : ℝ))
  have ht_pt_0 : t_pt 0 = 0 := by simp [t_pt]
  have ht_pt_M : t_pt M_step = T := by
    dsimp only [t_pt]; field_simp [hM_pos.ne']
  have ht_pt_mem : ∀ k ≤ M_step, t_pt k ∈ Icc 0 T := fun k hk ↦ by
    refine ⟨mul_nonneg (Nat.cast_nonneg k) (div_nonneg hT hM_pos.le), ?_⟩
    calc (k : ℝ) * (T / (M_step : ℝ)) ≤ (M_step : ℝ) * (T / (M_step : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (div_nonneg hT hM_pos.le)
      _ = T := by field_simp [hM_pos.ne']
  -- By induction on `k ≤ M_step`, `s ↦ Γ s (t_pt k)` is `ContinuousWithinAt` at `s₀` on `Icc s_a s_b`!
  have hind : ∀ k : ℕ, k ≤ M_step →
      ContinuousWithinAt (fun s ↦ Γ s (t_pt k)) (Icc s_a s_b) s₀ := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [ht_pt_0]
      exact (hΓi_cont s₀ hs₀).congr (fun s hs ↦ hΓ_0 s hs) (hΓ_0 s₀ hs₀)
    | succ k ih =>
      intro hk_le
      have hcont_k := ih (Nat.le_of_succ_le hk_le)
      let t_k := t_pt k
      let t_k1 := t_pt (k + 1)
      have htk_mem : t_k ∈ Icc 0 T := ht_pt_mem k (Nat.le_of_succ_le hk_le)
      have htk1_mem : t_k1 ∈ Icc 0 T := ht_pt_mem (k + 1) hk_le
      have htk_le : t_k ≤ t_k1 := by
        dsimp only [t_k, t_k1, t_pt]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (div_nonneg hT hM_pos.le)
      obtain ⟨x_c, hx_c_sub⟩ := hr_L_cov (H (s₀, t_k)) ⟨(s₀, t_k), ⟨hs₀, htk_mem⟩, rfl⟩
      have hball_box : ∀ s ∈ Icc s_a s_b, dist s s₀ < δ_H →
          ∀ t ∈ Icc t_k t_k1, H (s, t) ∈ ball x_c.1 (ε_e x_c) := by
        intro s hs hds t ht
        have ht_T : t ∈ Icc 0 T := ⟨htk_mem.1.trans ht.1, ht.2.trans htk1_mem.2⟩
        have hdt : dist t t_k < δ_H := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          have hdiff : t_k1 - t_k = T / (M_step : ℝ) := by
            dsimp only [t_k1, t_k, t_pt]; push_cast; ring
          linarith [ht.2]
        have hdp : dist (s, t) (s₀, t_k) < δ_H := max_lt hds hdt
        exact hx_c_sub (mem_ball.mpr (hδ_H (s, t) ⟨hs, ht_T⟩ (s₀, t_k) ⟨hs₀, htk_mem⟩ hdp))
      have hΓ_s0_tk := hΓ_lift s₀ hs₀ t_k htk_mem
      have hΓ_s0_ball : projL (Γ s₀ t_k) ∈ ball x_c.1 (ε_e x_c) := by
        change (⟨L₀.starProjection (Γ s₀ t_k - q), L₀.starProjection_apply_mem _⟩ : L₀) ∈ _
        rw [hΓ_s0_tk.2]
        exact hball_box s₀ hs₀ (by simpa using hδ_H_pos) t_k ⟨le_rfl, htk_le⟩
      obtain ⟨z_k, hz_k_F, hΓ_s0_eq⟩ := hs_cov x_c (Γ s₀ t_k) hΓ_s0_tk.1 hΓ_s0_ball
      change Γ s₀ t_k = s_e x_c z_k (⟨L₀.starProjection (Γ s₀ t_k - q), L₀.starProjection_apply_mem _⟩) at hΓ_s0_eq
      rw [hΓ_s0_tk.2] at hΓ_s0_eq
      -- On a small neighborhood of `s₀` in `Icc s_a s_b`, `Γ s t_k` stays in `ball (Γ s₀ t_k) δ_0`,
      -- so `Γ s t_k = s_e x_c z_k (H (s, t_k))`, and by `path_lifting_unique` on `Icc t_k t_k1`,
      -- `Γ s t_k1 = s_e x_c z_k (H (s, t_k1))`!
      obtain ⟨δ_inj, hδ_inj, hinj_0⟩ := hloc_inj (Γ s₀ t_k) hΓ_s0_tk.1
      have hs_k_cont : ContinuousWithinAt (fun s ↦ s_e x_c z_k (H (s, t_k))) (Icc s_a s_b) s₀ := by
        have h1 : ContinuousWithinAt (fun s ↦ H (s, t_k)) (Icc s_a s_b) s₀ :=
          ContinuousWithinAt.comp (f := fun s : ℝ ↦ (s, t_k)) (hH_cont (s₀, t_k) ⟨hs₀, htk_mem⟩)
            (continuousWithinAt_id.prodMk continuousWithinAt_const)
            (fun s hs ↦ ⟨hs, htk_mem⟩)
        exact ContinuousAt.comp_continuousWithinAt (g := s_e x_c z_k) (f := fun s ↦ H (s, t_k))
          ((hs_e x_c z_k hz_k_F).2.1.continuousAt
            (isOpen_ball.mem_nhds (hball_box s₀ hs₀ (by simpa using hδ_H_pos) t_k ⟨le_rfl, htk_le⟩))) h1
      have hev_s : ∀ᶠ s in 𝓝[Icc s_a s_b] s₀,
          dist s s₀ < δ_H ∧ Γ s t_k ∈ ball (Γ s₀ t_k) δ_inj ∧
          s_e x_c z_k (H (s, t_k)) ∈ ball (Γ s₀ t_k) δ_inj := by
        have h1 : ∀ᶠ s in 𝓝[Icc s_a s_b] s₀, dist s s₀ < δ_H :=
          nhdsWithin_le_nhds (Metric.ball_mem_nhds s₀ hδ_H_pos)
        have h2 : ∀ᶠ s in 𝓝[Icc s_a s_b] s₀, Γ s t_k ∈ ball (Γ s₀ t_k) δ_inj :=
          hcont_k.preimage_mem_nhdsWithin (Metric.ball_mem_nhds _ hδ_inj)
        have h3 : ∀ᶠ s in 𝓝[Icc s_a s_b] s₀, s_e x_c z_k (H (s, t_k)) ∈ ball (Γ s₀ t_k) δ_inj :=
          hs_k_cont.preimage_mem_nhdsWithin (by rw [← hΓ_s0_eq]; exact Metric.ball_mem_nhds _ hδ_inj)
        exact h1.and (h2.and h3)
      have hcont_rhs : ContinuousWithinAt (fun s ↦ s_e x_c z_k (H (s, t_k1))) (Icc s_a s_b) s₀ := by
        have h1 : ContinuousWithinAt (fun s ↦ H (s, t_k1)) (Icc s_a s_b) s₀ :=
          ContinuousWithinAt.comp (f := fun s : ℝ ↦ (s, t_k1)) (hH_cont (s₀, t_k1) ⟨hs₀, htk1_mem⟩)
            (continuousWithinAt_id.prodMk continuousWithinAt_const)
            (fun s hs ↦ ⟨hs, htk1_mem⟩)
        exact ContinuousAt.comp_continuousWithinAt (g := s_e x_c z_k) (f := fun s ↦ H (s, t_k1))
          ((hs_e x_c z_k hz_k_F).2.1.continuousAt
            (isOpen_ball.mem_nhds (hball_box s₀ hs₀ (by simpa using hδ_H_pos) t_k1 ⟨htk_le, le_rfl⟩))) h1
      refine hcont_rhs.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [hev_s, self_mem_nhdsWithin] with s ⟨hds, hΓb, hsb⟩ hs
        have hΓ_eq_tk : Γ s t_k = s_e x_c z_k (H (s, t_k)) := by
          have h1 := hΓ_lift s hs t_k htk_mem
          have h2 := (hs_e x_c z_k hz_k_F).2.2 (H (s, t_k)) (hball_box s hs hds t_k ⟨le_rfl, htk_le⟩)
          exact hinj_0 ⟨h1.1, hΓb⟩ ⟨h2.1, hsb⟩ (h1.2.trans h2.2.symm)
        have hlift_uniq := path_lifting_unique hloc_inj htk_le
          ((hΓ_cont s hs).mono (fun t ht ↦ ⟨htk_mem.1.trans ht.1, ht.2.trans htk1_mem.2⟩))
          ((hs_e x_c z_k hz_k_F).2.1.comp
            (hH_cont.comp (continuousOn_const.prodMk continuousOn_id)
              (fun t ht ↦ ⟨hs, htk_mem.1.trans ht.1, ht.2.trans htk1_mem.2⟩))
            (fun t ht ↦ hball_box s hs hds t ht))
          (fun t ht ↦ hΓ_lift s hs t ⟨htk_mem.1.trans ht.1, ht.2.trans htk1_mem.2⟩)
          (fun t ht ↦ (hs_e x_c z_k hz_k_F).2.2 (H (s, t)) (hball_box s hs hds t ht))
          hΓ_eq_tk
        exact hlift_uniq t_k1 ⟨htk_le, le_rfl⟩
      · have hlift_uniq := path_lifting_unique hloc_inj htk_le
          ((hΓ_cont s₀ hs₀).mono (fun t ht ↦ ⟨htk_mem.1.trans ht.1, ht.2.trans htk1_mem.2⟩))
          ((hs_e x_c z_k hz_k_F).2.1.comp
            (hH_cont.comp (continuousOn_const.prodMk continuousOn_id)
              (fun t ht ↦ ⟨hs₀, htk_mem.1.trans ht.1, ht.2.trans htk1_mem.2⟩))
            (fun t ht ↦ hball_box s₀ hs₀ (by simpa using hδ_H_pos) t ht))
          (fun t ht ↦ hΓ_lift s₀ hs₀ t ⟨htk_mem.1.trans ht.1, ht.2.trans htk1_mem.2⟩)
          (fun t ht ↦ (hs_e x_c z_k hz_k_F).2.2 (H (s₀, t))
            (hball_box s₀ hs₀ (by simpa using hδ_H_pos) t ht))
          hΓ_s0_eq
        exact hlift_uniq t_k1 ⟨htk_le, le_rfl⟩
  simpa only [ht_pt_M] using hind M_step le_rfl

set_option maxHeartbeats 1600000 in
/-- **Single-sheet collapse and `η`-Lipschitz height-difference bound on an embedded
annulus in `ℝ³`**:
Given a proper local `η / 2`-Lipschitz graph covering `projL : S_mid → Ω_plan` over the
planar annulus `Ω_plan = {x : L₀ | r_min < ‖x‖ ∧ ‖x‖ < r_max}`, a connected subset
`A_mid ⊆ S_mid` that meets every connected component of `S_mid`, and height flatness on
`S_target ⊆ S_mid`, proves that `projL` is globally injective on `S_mid` and
`|⟪z₁ - z₂, ν₀⟫_ℝ| ≤ η * ‖L₀.starProjection (z₁ - z₂)‖` for all `z₁, z₂ ∈ S_target`. -/
private theorem annulus_covering_single_sheet_lip
    (hdim : Module.finrank ℝ E = 3)
    {L₀ : Submodule ℝ E} (hL₀ : Module.finrank ℝ L₀ = 2)
    {ν₀ : E} (hν₀_orth : ν₀ ∈ L₀ᗮ) (hν₀_norm : ‖ν₀‖ = 1) (q : E)
    {r β η : ℝ} (hr : 0 < r) (hβ : β ∈ Ioo (0 : ℝ) (1 / 2)) (hη : η ∈ Ioo (0 : ℝ) (1 / 4))
    {S_mid A_mid S_target : Set E}
    (hA_conn : IsConnected A_mid) (hA_sub : A_mid ⊆ S_mid) (hS_sub : S_target ⊆ S_mid)
    (hA_ring : ∀ z ∈ S_mid, ‖L₀.starProjection (z - q)‖ = r → z ∈ A_mid)
    (hS_proj : ∀ z ∈ S_target, (7 * β / 8) * r < ‖L₀.starProjection (z - q)‖ ∧
      ‖L₀.starProjection (z - q)‖ < r)
    (hS_ht : ∀ z ∈ S_target, |⟪z - q, ν₀⟫_ℝ| ≤ (η * β / 16) * r)
    (hproper : ∀ K : Set L₀, IsCompact K →
      K ⊆ {x : L₀ | (3 * β / 4) * r < ‖x‖ ∧ ‖x‖ < (3 / 2) * r} →
      IsCompact (S_mid ∩ (fun w : E ↦ (⟨L₀.starProjection (w - q), L₀.starProjection_apply_mem _⟩ : L₀)) ⁻¹' K))
    (hloc : ∀ z ∈ S_mid,
      let projL : E → L₀ := fun w ↦ ⟨L₀.starProjection (w - q), L₀.starProjection_apply_mem _⟩
      ∃ (ε_z δ_z : ℝ) (u_z : L₀ → ℝ),
        0 < ε_z ∧ 0 < δ_z ∧
        ball (projL z) ε_z ⊆ {x : L₀ | (3 * β / 4) * r < ‖x‖ ∧ ‖x‖ < (3 / 2) * r} ∧
        u_z (projL z) = ⟪z - q, ν₀⟫_ℝ ∧
        (∀ x ∈ ball (projL z) ε_z, q + (x : E) + u_z x • ν₀ ∈ S_mid) ∧
        (∀ x ∈ ball (projL z) ε_z, DifferentiableAt ℝ u_z x ∧ ‖fderiv ℝ u_z x‖ ≤ η / 2) ∧
        (∀ w ∈ S_mid ∩ ball z δ_z, projL w ∈ ball (projL z) ε_z ∧ w = q + (projL w : E) + u_z (projL w) • ν₀)) :
    ∀ z₁ ∈ S_target, ∀ z₂ ∈ S_target,
      |⟪z₁ - z₂, ν₀⟫_ℝ| ≤ η * ‖L₀.starProjection (z₁ - z₂)‖ := by
  classical
  let r_min : ℝ := (3 * β / 4) * r
  let r_max : ℝ := (3 / 2) * r
  have hr_min_pos : 0 < r_min := by dsimp only [r_min]; positivity [hβ.1]
  have hr_lt_max : r < r_max := by dsimp only [r_max]; linarith
  have hmin_lt_r : r_min < r := by dsimp only [r_min]; nlinarith [hβ.2]
  let projL : E → L₀ := fun w ↦ ⟨L₀.starProjection (w - q), L₀.starProjection_apply_mem _⟩
  have hπ_cont : Continuous projL :=
    L₀.orthogonalProjectionOnto.continuous.comp (continuous_id.sub continuous_const)
  let Ω : Set L₀ := {x : L₀ | r_min < ‖x‖ ∧ ‖x‖ < r_max}
  have hΩ_open : IsOpen Ω :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  let b : OrthonormalBasis (Fin 2) ℝ L₀ :=
    stdOrthonormalBasis ℝ L₀ |>.reindex (finCongr hL₀)
  -- Polar map `(ρ, φ) ↦ ρ • (cos φ • b 0 + sin φ • b 1) ∈ L₀`.
  let pol (ρ φ : ℝ) : L₀ := ρ • (Real.cos φ • b 0 + Real.sin φ • b 1)
  have hpol_norm : ∀ ρ φ : ℝ, 0 ≤ ρ → ‖pol ρ φ‖ = ρ := fun ρ φ hρ ↦ by
    dsimp only [pol]
    rw [norm_smul, Real.norm_of_nonneg hρ]
    have hunit : ‖Real.cos φ • b 0 + Real.sin φ • b 1‖ = 1 := by
      have hsq : ‖Real.cos φ • b 0 + Real.sin φ • b 1‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, b.orthonormal.1 0, b.orthonormal.1 1,
          mul_one, mul_one, real_inner_smul_left, real_inner_smul_right,
          b.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)]
        simp only [Real.norm_eq_abs, sq_abs, mul_zero, add_zero]
        exact Real.cos_sq_add_sin_sq φ
      nlinarith [norm_nonneg (Real.cos φ • b 0 + Real.sin φ • b 1)]
    rw [hunit, mul_one]
  have hpol_mem : ∀ ρ φ : ℝ, r_min < ρ → ρ < r_max → pol ρ φ ∈ Ω := fun ρ φ h1 h2 ↦ by
    change r_min < ‖pol ρ φ‖ ∧ ‖pol ρ φ‖ < r_max
    rw [hpol_norm ρ φ (hr_min_pos.trans h1).le]
    exact ⟨h1, h2⟩
  have hpol_cont : Continuous (fun p : ℝ × ℝ ↦ pol p.1 p.2) := by
    dsimp only [pol]; fun_prop
  have hΩ_conn : IsConnected Ω := by
    have hS_conn : IsConnected (Ioo r_min r_max ×ˢ (univ : Set ℝ)) :=
      (isConnected_Ioo (hmin_lt_r.trans hr_lt_max)).prod isConnected_univ
    have hImg : IsConnected ((fun p : ℝ × ℝ ↦ pol p.1 p.2) '' (Ioo r_min r_max ×ˢ univ)) :=
      hS_conn.image _ hpol_cont.continuousOn
    have heq : (fun p : ℝ × ℝ ↦ pol p.1 p.2) '' (Ioo r_min r_max ×ˢ univ) = Ω := by
      ext x
      constructor
      · rintro ⟨⟨ρ, φ⟩, ⟨⟨h1, h2⟩, _⟩, rfl⟩; exact hpol_mem ρ φ h1 h2
      · intro ⟨h1, h2⟩
        have hx_pos : 0 < ‖x‖ := hr_min_pos.trans h1
        let c₀ : ℝ := ⟪x, b 0⟫_ℝ / ‖x‖
        let c₁ : ℝ := ⟪x, b 1⟫_ℝ / ‖x‖
        let z_c : ℂ := ⟨c₀, c₁⟩
        have hnorm_z : ‖z_c‖ = 1 := by
          have hsq : ‖x‖ ^ 2 = ⟪x, b 0⟫_ℝ ^ 2 + ⟪x, b 1⟫_ℝ ^ 2 := by
            have hsum := b.sum_sq_inner_right x
            simpa [Fin.sum_univ_two, real_inner_comm] using hsum.symm
          have hnorm_sq : ‖z_c‖ ^ 2 = 1 := by
            rw [Complex.sq_norm, Complex.normSq_apply]
            change c₀ * c₀ + c₁ * c₁ = 1
            dsimp only [c₀, c₁]
            field_simp [hx_pos.ne']
            linarith
          nlinarith [norm_nonneg z_c]
        let φ := Complex.arg z_c
        refine ⟨(‖x‖, φ), ⟨⟨h1, h2⟩, trivial⟩, ?_⟩
        have hcos : Real.cos φ = c₀ := by
          have h1 := Complex.cos_arg (show z_c ≠ 0 from fun h0 ↦ by simp [h0] at hnorm_z)
          simpa [φ, hnorm_z, z_c] using h1
        have hsin : Real.sin φ = c₁ := by
          have h1 := Complex.sin_arg z_c
          simpa [φ, hnorm_z, z_c] using h1
        have hrepr := b.sum_repr' x
        rw [Fin.sum_univ_two] at hrepr
        dsimp only [pol]
        rw [hcos, hsin, smul_add, smul_smul, smul_smul]
        dsimp only [c₀, c₁]
        rw [mul_div_cancel₀ _ hx_pos.ne', mul_div_cancel₀ _ hx_pos.ne',
          real_inner_comm (b 0) x, real_inner_comm (b 1) x]
        exact hrepr
    rwa [heq] at hImg
  -- Local injectivity and evenly covered neighborhoods of `projL : S_mid → Ω`.
  have hloc_inj : ∀ z ∈ S_mid, ∃ δ > 0, Set.InjOn projL (S_mid ∩ ball z δ) := by
    intro z hz
    obtain ⟨_, δ_z, u_z, _, hδ_z, _, _, _, _, huniq⟩ := hloc z hz
    refine ⟨δ_z, hδ_z, fun w₁ h₁ w₂ h₂ hπ_eq ↦ ?_⟩
    have h1 : w₁ = q + (projL w₁ : E) + u_z (projL w₁) • ν₀ := (huniq w₁ h₁).2
    have h2 : w₂ = q + (projL w₂ : E) + u_z (projL w₂) • ν₀ := (huniq w₂ h₂).2
    rw [h1, h2, hπ_eq]
  have heven_full := evenly_covered_of_proper_local_graph hν₀_orth hν₀_norm q hΩ_open hproper hloc
  have heven_ex : ∀ x ∈ Ω, ∃ ε_x > 0, ∃ s : E → L₀ → E,
      (∀ z ∈ S_mid ∩ projL ⁻¹' {x},
        s z x = z ∧ ContinuousOn (s z) (ball x ε_x) ∧
        (∀ y ∈ ball x ε_x, s z y ∈ S_mid ∧ projL (s z y) = y)) ∧
      (∀ w ∈ S_mid, projL w ∈ ball x ε_x → ∃ z ∈ S_mid ∩ projL ⁻¹' {x}, w = s z (projL w)) := by
    intro x hx
    obtain ⟨_, ε_x, hε_x, _, s, hs1, _, hs3⟩ := heven_full x hx
    exact ⟨ε_x, hε_x, s, fun z hz ↦ ⟨(hs1 z hz).1, (hs1 z hz).2.1, (hs1 z hz).2.2.1⟩, hs3⟩
  have heven_hom : ∀ x ∈ Ω, ∃ ε_x > 0, ∃ s : E → L₀ → E,
      (∀ z ∈ S_mid ∩ projL ⁻¹' {x},
        s z x = z ∧ ContinuousOn (s z) (ball x ε_x) ∧
        (∀ y ∈ ball x ε_x, s z y ∈ S_mid ∧ projL (s z y) = y)) ∧
      (∀ z₁ ∈ S_mid ∩ projL ⁻¹' {x}, ∀ z₂ ∈ S_mid ∩ projL ⁻¹' {x}, z₁ ≠ z₂ →
        ∀ y ∈ ball x ε_x, s z₁ y ≠ s z₂ y) ∧
      (∀ w ∈ S_mid, projL w ∈ ball x ε_x → ∃ z ∈ S_mid ∩ projL ⁻¹' {x}, w = s z (projL w)) := by
    intro x hx
    obtain ⟨_, ε_x, hε_x, _, s, hs1, hs2, hs3⟩ := heven_full x hx
    exact ⟨ε_x, hε_x, s, fun z hz ↦ ⟨(hs1 z hz).1, (hs1 z hz).2.1, (hs1 z hz).2.2.1⟩, hs2, hs3⟩
  -- Step 1: Prove `S_mid` is CONNECTED using `card_le_one_of_connected_subset_meets_all`!
  -- First, for any connected component `C` of `S_mid`, `projL '' C = Ω` (clopen in connected `Ω`).
  have hS_mid_conn : IsConnected S_mid := by
    have hcomp_surj : ∀ z ∈ S_mid, projL '' connectedComponentIn S_mid z = Ω := by
      intro z hz
      let C := connectedComponentIn S_mid z
      have hC_sub : C ⊆ S_mid := connectedComponentIn_subset S_mid z
      have hC_nonempty : (projL '' C).Nonempty := ⟨projL z, z, mem_connectedComponentIn hz, rfl⟩
      have hπC_sub : projL '' C ⊆ Ω := by
        rintro _ ⟨w, hwC, rfl⟩
        obtain ⟨ε_w, _, _, hε_w, _, hΩ_w, _, _, _, _⟩ := hloc w (hC_sub hwC)
        exact hΩ_w (mem_ball_self hε_w)
      have hC_open_in : ∀ w ∈ C, ∃ δ > 0, S_mid ∩ ball w δ ⊆ C := by
        intro w hwC
        obtain ⟨ε_w, δ_w, u_w, hε_w, hδ_w, _, _, hmem_w, hdiff_w, huniq_w⟩ := hloc w (hC_sub hwC)
        have hu_cont : ContinuousOn u_w (ball (projL w) ε_w) := fun y hy ↦
          (hdiff_w y hy).1.continuousAt.continuousWithinAt
        let g_w : L₀ → E := fun y ↦ q + (y : E) + u_w y • ν₀
        have hg_cont : ContinuousOn g_w (ball (projL w) ε_w) :=
          (continuousOn_const.add continuous_subtype_val.continuousOn).add
            (hu_cont.smul continuousOn_const)
        have himg_conn : IsConnected (g_w '' ball (projL w) ε_w) :=
          (convex_ball (projL w) ε_w).isConnected (nonempty_ball.mpr hε_w) |>.image g_w hg_cont
        have himg_sub : g_w '' ball (projL w) ε_w ⊆ S_mid := by
          rintro _ ⟨y, hy, rfl⟩; exact hmem_w y hy
        have hw_in_img : w ∈ g_w '' ball (projL w) ε_w :=
          ⟨projL w, mem_ball_self hε_w, (huniq_w w ⟨hC_sub hwC, mem_ball_self hδ_w⟩).2.symm⟩
        have himg_in_C : g_w '' ball (projL w) ε_w ⊆ C := by
          have h1 : g_w '' ball (projL w) ε_w ⊆ connectedComponentIn S_mid w :=
            himg_conn.isPreconnected.subset_connectedComponentIn hw_in_img himg_sub
          have heq : connectedComponentIn S_mid z = connectedComponentIn S_mid w :=
            connectedComponentIn_eq hwC
          change g_w '' ball (projL w) ε_w ⊆ connectedComponentIn S_mid z
          rwa [heq]
        exact ⟨δ_w, hδ_w, fun w' hw' ↦ himg_in_C ⟨projL w', (huniq_w w' hw').1, (huniq_w w' hw').2.symm⟩⟩
      -- `projL '' C` is open in `Ω`.
      have hπC_open : IsOpen (projL '' C) := by
        rw [isOpen_iff_mem_nhds]
        rintro _ ⟨w, hwC, rfl⟩
        obtain ⟨ε_w, δ_w, u_w, hε_w, hδ_w, _, _, hmem_w, hdiff_w, huniq_w⟩ := hloc w (hC_sub hwC)
        have hu_cont : ContinuousOn u_w (ball (projL w) ε_w) := fun y hy ↦
          (hdiff_w y hy).1.continuousAt.continuousWithinAt
        let g_w : L₀ → E := fun y ↦ q + (y : E) + u_w y • ν₀
        have hg_cont : ContinuousOn g_w (ball (projL w) ε_w) :=
          (continuousOn_const.add continuous_subtype_val.continuousOn).add
            (hu_cont.smul continuousOn_const)
        have himg_conn : IsConnected (g_w '' ball (projL w) ε_w) :=
          (convex_ball (projL w) ε_w).isConnected (nonempty_ball.mpr hε_w) |>.image g_w hg_cont
        have himg_sub : g_w '' ball (projL w) ε_w ⊆ S_mid := by
          rintro _ ⟨y, hy, rfl⟩; exact hmem_w y hy
        have hw_in_img : w ∈ g_w '' ball (projL w) ε_w :=
          ⟨projL w, mem_ball_self hε_w, (huniq_w w ⟨hC_sub hwC, mem_ball_self hδ_w⟩).2.symm⟩
        have himg_in_C : g_w '' ball (projL w) ε_w ⊆ C := by
          have h1 : g_w '' ball (projL w) ε_w ⊆ connectedComponentIn S_mid w :=
            himg_conn.isPreconnected.subset_connectedComponentIn hw_in_img himg_sub
          have heq : connectedComponentIn S_mid z = connectedComponentIn S_mid w :=
            connectedComponentIn_eq hwC
          change g_w '' ball (projL w) ε_w ⊆ connectedComponentIn S_mid z
          rwa [heq]
        have hproj_ν0 : L₀.starProjection ν₀ = 0 :=
          congrArg Subtype.val (L₀.orthogonalProjectionOnto_apply_of_mem_orthogonal hν₀_orth)
        refine Filter.mem_of_superset (Metric.ball_mem_nhds (projL w) hε_w) fun y hy ↦ ?_
        refine ⟨g_w y, himg_in_C ⟨y, hy, rfl⟩, ?_⟩
        ext
        change L₀.starProjection (q + (y : E) + u_w y • ν₀ - q) = (y : E)
        have hsub : q + (y : E) + u_w y • ν₀ - q = (y : E) + u_w y • ν₀ := by abel
        rw [hsub, map_add, map_smul, hproj_ν0, smul_zero, add_zero,
          Submodule.starProjection_eq_self_iff.mpr y.property]
      -- `Ω \ projL '' C` is also open in `Ω` (every fiber over `x ∈ Ω \ projL '' C` has all sheets outside `C`).
      have hπC_compl_open : IsOpen (Ω \ projL '' C) := by
        rw [isOpen_iff_mem_nhds]
        intro x ⟨hxΩ, hxnot⟩
        obtain ⟨_, ε_x, hε_x, hball_Ω, s, hs1, _, hs3⟩ := heven_full x hxΩ
        refine Filter.mem_of_superset (Metric.ball_mem_nhds x hε_x) fun y hy ↦ ⟨hball_Ω hy, ?_⟩
        rintro ⟨w, hwC, hπw⟩
        have hπw_ball : projL w ∈ ball x ε_x := hπw.symm ▸ hy
        obtain ⟨z_f, hz_f, hwf⟩ := hs3 w (hC_sub hwC) hπw_ball
        have himg_conn : IsConnected (s z_f '' ball x ε_x) :=
          (convex_ball x ε_x).isConnected (nonempty_ball.mpr hε_x) |>.image (s z_f) (hs1 z_f hz_f).2.1
        have himg_sub : s z_f '' ball x ε_x ⊆ S_mid := by
          rintro _ ⟨y', hy', rfl⟩; exact ((hs1 z_f hz_f).2.2.1 y' hy').1
        have hw_in : w ∈ s z_f '' ball x ε_x := ⟨projL w, hπw_ball, hwf.symm⟩
        have h1 : s z_f '' ball x ε_x ⊆ connectedComponentIn S_mid w :=
          himg_conn.isPreconnected.subset_connectedComponentIn hw_in himg_sub
        have heq : connectedComponentIn S_mid z = connectedComponentIn S_mid w :=
          connectedComponentIn_eq hwC
        exact hxnot ⟨z_f, (heq.symm ▸ h1) ⟨x, mem_ball_self hε_x, (hs1 z_f hz_f).1⟩, hz_f.2⟩
      by_contra hne
      have hdiff_ne : (Ω \ projL '' C).Nonempty := by
        rcases Set.eq_empty_or_nonempty (Ω \ projL '' C) with hemp | hne'
        · exfalso; exact hne (Subset.antisymm hπC_sub (sdiff_eq_empty.mp hemp))
        · exact hne'
      obtain ⟨x, _, hx1, hx2⟩ := hΩ_conn.isPreconnected (projL '' C) (Ω \ projL '' C) hπC_open hπC_compl_open
        (fun y hy ↦ by
          by_cases h : y ∈ projL '' C
          · exact Or.inl h
          · exact Or.inr ⟨hy, h⟩)
        (hC_nonempty.mono fun y (hy : y ∈ projL '' C) ↦ ⟨hπC_sub hy, hy⟩)
        (hdiff_ne.mono fun y (hy : y ∈ Ω \ projL '' C) ↦ ⟨hy.1, hy⟩)
      exact hx2.2 hx1
    -- Every connected component of `S_mid` meets `A_mid` (pick any point over `pol r 0 ∈ Ω`)!
    have hS_ne : S_mid.Nonempty := hA_conn.nonempty.mono hA_sub
    obtain ⟨z_a, hz_a⟩ := hA_conn.nonempty
    refine ⟨hS_ne, ?_⟩
    -- Show `S_mid = connectedComponentIn S_mid z_a` using `card_le_one_of_connected_subset_meets_all`!
    by_contra hnot_pre
    -- If `S_mid` is not preconnected, there is `z_b ∈ S_mid \ connectedComponentIn S_mid z_a`.
    have hex_b : ∃ z_b ∈ S_mid, z_b ∉ connectedComponentIn S_mid z_a := by
      by_contra hall
      push Not at hall
      have hC_eq : connectedComponentIn S_mid z_a = S_mid :=
        Subset.antisymm (connectedComponentIn_subset S_mid z_a) (fun w hw ↦ hall w hw)
      exact hnot_pre (hC_eq ▸ isPreconnected_connectedComponentIn)
    obtain ⟨z_b, hz_b, hzb_not⟩ := hex_b
    let C₀ := connectedComponentIn S_mid z_a
    let C₁ := S_mid \ C₀
    -- Both `C₀` and `C₁` are open in `S_mid`, disjoint, cover `S_mid`, and BOTH meet `A_mid`!
    have hcomp_open : ∀ w ∈ S_mid, ∃ δ > 0, S_mid ∩ ball w δ ⊆ connectedComponentIn S_mid w := by
      intro w hw
      obtain ⟨ε_w, δ_w, u_w, hε_w, hδ_w, _, _, hmem_w, hdiff_w, huniq_w⟩ := hloc w hw
      have hu_cont : ContinuousOn u_w (ball (projL w) ε_w) := fun y hy ↦
        (hdiff_w y hy).1.continuousAt.continuousWithinAt
      let g_w : L₀ → E := fun y ↦ q + (y : E) + u_w y • ν₀
      have hg_cont : ContinuousOn g_w (ball (projL w) ε_w) :=
        (continuousOn_const.add continuous_subtype_val.continuousOn).add
          (hu_cont.smul continuousOn_const)
      have himg_conn : IsConnected (g_w '' ball (projL w) ε_w) :=
        (convex_ball (projL w) ε_w).isConnected (nonempty_ball.mpr hε_w) |>.image g_w hg_cont
      have himg_sub : g_w '' ball (projL w) ε_w ⊆ S_mid := by
        rintro _ ⟨y, hy, rfl⟩; exact hmem_w y hy
      have hw_in_img : w ∈ g_w '' ball (projL w) ε_w :=
        ⟨projL w, mem_ball_self hε_w, (huniq_w w ⟨hw, mem_ball_self hδ_w⟩).2.symm⟩
      have himg_in_C := himg_conn.isPreconnected.subset_connectedComponentIn hw_in_img himg_sub
      exact ⟨δ_w, hδ_w, fun w' hw' ↦ himg_in_C ⟨projL w', (huniq_w w' hw').1, (huniq_w w' hw').2.symm⟩⟩
    let G : Fin 2 → Set ↥S_mid := ![Subtype.val ⁻¹' C₀, Subtype.val ⁻¹' C₁]
    have hG_open : ∀ j : Fin 2, IsOpen (G j) := by
      intro j
      fin_cases j
      · rw [isOpen_iff_mem_nhds]
        rintro ⟨w, hwS⟩ hwC
        obtain ⟨δ, hδ, hsub⟩ := hcomp_open w hwS
        have hsub' : {u : ↥S_mid | u.1 ∈ ball w δ} ⊆ G 0 := by
          rintro ⟨u, huS⟩ hub
          have h1 : u ∈ connectedComponentIn S_mid w := hsub ⟨huS, hub⟩
          have heq : connectedComponentIn S_mid z_a = connectedComponentIn S_mid w :=
            connectedComponentIn_eq hwC
          change u ∈ connectedComponentIn S_mid z_a
          rwa [heq]
        exact Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds
          (Metric.ball_mem_nhds w hδ)) hsub'
      · rw [isOpen_iff_mem_nhds]
        rintro ⟨w, hwS⟩ ⟨_, hw_not⟩
        obtain ⟨δ, hδ, hsub⟩ := hcomp_open w hwS
        have hsub' : {u : ↥S_mid | u.1 ∈ ball w δ} ⊆ G 1 := by
          rintro ⟨u, huS⟩ hub
          refine ⟨huS, fun huC0 ↦ hw_not ?_⟩
          have huCw : u ∈ connectedComponentIn S_mid w := hsub ⟨huS, hub⟩
          have heq : connectedComponentIn S_mid w = connectedComponentIn S_mid z_a :=
            (connectedComponentIn_eq huCw).trans (connectedComponentIn_eq huC0).symm
          exact show w ∈ connectedComponentIn S_mid z_a from heq ▸ mem_connectedComponentIn hwS
        exact Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds
          (Metric.ball_mem_nhds w hδ)) hsub'
    have hG_disj : Pairwise fun i j : Fin 2 ↦ Disjoint (G i) (G j) := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact Set.disjoint_left.mpr fun _ h0 h1 ↦ h1.2 h0
      · exact Set.disjoint_left.mpr fun _ h1 h0 ↦ h1.2 h0
      · exact (hij rfl).elim
    have hG_meet : ∀ j : Fin 2, ((Subtype.val ⁻¹' A_mid : Set ↥S_mid) ∩ G j).Nonempty := by
      intro j
      fin_cases j
      · exact ⟨⟨z_a, hA_sub hz_a⟩, hz_a, mem_connectedComponentIn (hA_sub hz_a)⟩
      · have hmem_r : pol r 0 ∈ projL '' connectedComponentIn S_mid z_b := by
          rw [hcomp_surj z_b hz_b]; exact hpol_mem r 0 hmin_lt_r hr_lt_max
        obtain ⟨w_b, hwb_C, hπwb⟩ := hmem_r
        have hwb_S : w_b ∈ S_mid := connectedComponentIn_subset S_mid z_b hwb_C
        have hwb_A : w_b ∈ A_mid := hA_ring w_b hwb_S (by
          change ‖(projL w_b : E)‖ = r
          rw [hπwb]
          exact hpol_norm r 0 hr.le)
        have hwb_not0 : w_b ∉ C₀ := fun h0 ↦ hzb_not (by
          have heq : connectedComponentIn S_mid z_b = connectedComponentIn S_mid z_a :=
            (connectedComponentIn_eq hwb_C).trans (connectedComponentIn_eq h0).symm
          exact heq ▸ mem_connectedComponentIn hz_b)
        exact ⟨⟨w_b, hwb_S⟩, hwb_A, hwb_S, hwb_not0⟩
    have hA_sub_conn : IsConnected (Subtype.val ⁻¹' A_mid : Set ↥S_mid) := by
      refine ⟨⟨⟨z_a, hA_sub hz_a⟩, hz_a⟩, ?_⟩
      refine (Topology.IsInducing.subtypeVal.isPreconnected_image).mp ?_
      rw [Subtype.image_preimage_coe, inter_eq_right.mpr hA_sub]
      exact hA_conn.isPreconnected
    have hle1 := card_le_one_of_connected_subset_meets_all (S_ann := (univ : Set ↥S_mid))
      hA_sub_conn (subset_univ _)
      (fun u _ ↦ by
        by_cases h : u.1 ∈ C₀
        · exact mem_iUnion.mpr ⟨0, h⟩
        · exact mem_iUnion.mpr ⟨1, u.2, h⟩)
      hG_open hG_disj hG_meet
    omega
  -- Step 2: Lift the circle `φ ↦ pol r φ` starting at a basepoint `z₀ ∈ F_{pol r 0}`,
  -- deduce closed loop `κ' = 1` via `winding_eq_one_of_embedded_plane_lift`!
  have hx_base_mem : pol r 0 ∈ Ω := hpol_mem r 0 hmin_lt_r hr_lt_max
  obtain ⟨z_any, hz_any⟩ := hS_mid_conn.nonempty
  -- `projL '' S_mid = Ω` since `S_mid` is connected and we can pick a basepoint over `pol r 0`.
  have hF0_ne : (S_mid ∩ projL ⁻¹' {pol r 0}).Nonempty := by
    obtain ⟨w, hwA⟩ := hA_conn.nonempty
    -- Actually, reuse `hS_mid_conn`: `projL '' S_mid` is nonempty clopen in `Ω` (same proof as above),
    -- or even simpler, lift a path from `projL z_any` to `pol r 0`? We already have `path_lifting_exists`!
    -- Even better: `projL z_any = pol ρ_0 φ_0` for some `ρ_0 ∈ (r_min, r_max), φ_0 ∈ ℝ`;
    -- lift the linear path in `(ρ, φ)` from `(ρ_0, φ_0)` to `(r, 0)`!
    have hπz_mem : projL z_any ∈ Ω := by
      obtain ⟨ε_w, _, _, hε_w, _, hΩ_w, _, _, _, _⟩ := hloc z_any hz_any
      exact hΩ_w (mem_ball_self hε_w)
    have hx_pos : 0 < ‖projL z_any‖ := hr_min_pos.trans hπz_mem.1
    let c₀ : ℝ := ⟪projL z_any, b 0⟫_ℝ / ‖projL z_any‖
    let c₁ : ℝ := ⟪projL z_any, b 1⟫_ℝ / ‖projL z_any‖
    let z_c : ℂ := ⟨c₀, c₁⟩
    have hnorm_z : ‖z_c‖ = 1 := by
      have hsq : ‖projL z_any‖ ^ 2 = ⟪projL z_any, b 0⟫_ℝ ^ 2 + ⟪projL z_any, b 1⟫_ℝ ^ 2 := by
        have hsum := b.sum_sq_inner_right (projL z_any)
        simpa [Fin.sum_univ_two, real_inner_comm] using hsum.symm
      have hnorm_sq : ‖z_c‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        change c₀ * c₀ + c₁ * c₁ = 1
        dsimp only [c₀, c₁]; field_simp [hx_pos.ne']; linarith
      nlinarith [norm_nonneg z_c]
    let φ₀ := Complex.arg z_c
    have hpol_z : pol ‖projL z_any‖ φ₀ = projL z_any := by
      have hcos : Real.cos φ₀ = c₀ := by
        have h1 := Complex.cos_arg (show z_c ≠ 0 from fun h0 ↦ by simp [h0] at hnorm_z)
        simpa [φ₀, hnorm_z, z_c] using h1
      have hsin : Real.sin φ₀ = c₁ := by
        have h1 := Complex.sin_arg z_c
        simpa [φ₀, hnorm_z, z_c] using h1
      have hrepr := b.sum_repr' (projL z_any)
      rw [Fin.sum_univ_two] at hrepr
      dsimp only [pol]
      rw [hcos, hsin, smul_add, smul_smul, smul_smul]
      dsimp only [c₀, c₁]
      rw [mul_div_cancel₀ _ hx_pos.ne', mul_div_cancel₀ _ hx_pos.ne',
        real_inner_comm (b 0) (projL z_any), real_inner_comm (b 1) (projL z_any)]
      exact hrepr
    let γ_init (t : ℝ) : L₀ := pol ((1 - t) * ‖projL z_any‖ + t * r) ((1 - t) * φ₀)
    have hγ_init_cont : ContinuousOn γ_init (Icc 0 1) :=
      (hpol_cont.comp ((continuous_const.sub continuous_id).mul continuous_const |>.add
        (continuous_id.mul continuous_const) |>.prodMk
        ((continuous_const.sub continuous_id).mul continuous_const))).continuousOn
    have hγ_init_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ_init t ∈ Ω := fun t ht ↦ by
      have hlo : r_min < (1 - t) * ‖projL z_any‖ + t * r := by
        by_cases ht0 : t = 0
        · subst ht0; simpa using hπz_mem.1
        · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_pos.mpr hπz_mem.1).le,
            mul_pos (lt_of_le_of_ne ht.1 (Ne.symm ht0)) (sub_pos.mpr hmin_lt_r)]
      have hhi : (1 - t) * ‖projL z_any‖ + t * r < r_max := by
        by_cases ht0 : t = 0
        · subst ht0; simpa using hπz_mem.2
        · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_pos.mpr hπz_mem.2).le,
            mul_pos (lt_of_le_of_ne ht.1 (Ne.symm ht0)) (sub_pos.mpr hr_lt_max)]
      exact hpol_mem _ _ hlo hhi
    obtain ⟨Γ_0, _, _, hΓ_0_lift⟩ := path_lifting_exists heven_ex zero_le_one hγ_init_cont hγ_init_mem
      hz_any (by
        change projL z_any = γ_init 0
        simpa [γ_init] using hpol_z.symm)
    exact ⟨Γ_0 1, (hΓ_0_lift 1 ⟨zero_le_one, le_rfl⟩).1, by
      have h1 : projL (Γ_0 1) = γ_init 1 := (hΓ_0_lift 1 ⟨zero_le_one, le_rfl⟩).2
      simpa [γ_init] using h1⟩
  obtain ⟨z₀, hz₀_S, hz₀_π⟩ := hF0_ne
  have hF0_fin : (S_mid ∩ projL ⁻¹' {pol r 0}).Finite := (heven_full (pol r 0) hx_base_mem).1
  -- Lift `φ ↦ pol r φ` on `[0, 2π * (F0_card + 1)]` to find a periodic return `κ' ≥ 1`.
  let N_fib : ℕ := hF0_fin.toFinset.card
  have hN_fib_pos : 0 < N_fib := Finset.card_pos.mpr ⟨z₀, hF0_fin.mem_toFinset.mpr ⟨hz₀_S, hz₀_π⟩⟩
  let T_big : ℝ := 2 * Real.pi * ((N_fib : ℝ) + 1)
  have hT_big_nn : 0 ≤ T_big := by positivity
  obtain ⟨Γ_big, hΓ_big_cont, hΓ_big_0, hΓ_big_lift⟩ := path_lifting_exists heven_ex hT_big_nn
    (hpol_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
    (fun φ _ ↦ hpol_mem r φ hmin_lt_r hr_lt_max) hz₀_S hz₀_π
  -- Pigeonhole on `k ∈ Fin (N_fib + 1) ↦ Γ_big (2π * k) ∈ F0`.
  have hmem_F0 : ∀ k : Fin (N_fib + 1), Γ_big (2 * Real.pi * (k : ℝ)) ∈ hF0_fin.toFinset := by
    intro k
    have hk_le : 2 * Real.pi * (k : ℝ) ≤ T_big := by
      dsimp only [T_big]
      have h1 : (k : ℝ) ≤ (N_fib : ℝ) + 1 := by exact_mod_cast k.2.le
      nlinarith [Real.pi_pos]
    have h1 := hΓ_big_lift (2 * Real.pi * (k : ℝ)) ⟨by positivity, hk_le⟩
    refine hF0_fin.mem_toFinset.mpr ⟨h1.1, ?_⟩
    change projL (Γ_big (2 * Real.pi * (k : ℝ))) = pol r 0
    have h12 : projL (Γ_big (2 * Real.pi * (k : ℝ))) = pol r (2 * Real.pi * (k : ℝ)) := h1.2
    rw [h12]
    dsimp only [pol]
    have hcos : Real.cos (2 * Real.pi * (k : ℝ)) = 1 := by
      simpa [mul_comm] using Real.cos_nat_mul_two_pi k
    have hsin : Real.sin (2 * Real.pi * (k : ℝ)) = 0 := by
      have h2k : 2 * Real.pi * (k : ℝ) = ((2 * (k : ℕ) : ℕ) : ℝ) * Real.pi := by push_cast; ring
      rw [h2k]
      exact Real.sin_nat_mul_pi (2 * (k : ℕ))
    simp [hcos, hsin]
  have hnot_inj : ¬ Injective (fun k : Fin (N_fib + 1) ↦
      (⟨Γ_big (2 * Real.pi * (k : ℝ)), hmem_F0 k⟩ : ↥hF0_fin.toFinset)) := by
    intro hinj
    have hle := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin, Fintype.card_coe] at hle
    omega
  simp only [Injective, not_forall] at hnot_inj
  obtain ⟨k₁', k₂', heq_val, hne_k'⟩ := hnot_inj
  have heq_Γ' : Γ_big (2 * Real.pi * (k₁' : ℝ)) = Γ_big (2 * Real.pi * (k₂' : ℝ)) :=
    congrArg Subtype.val heq_val
  have hex_ordered : ∃ k₁ k₂ : Fin (N_fib + 1), k₁.1 < k₂.1 ∧
      Γ_big (2 * Real.pi * (k₁ : ℝ)) = Γ_big (2 * Real.pi * (k₂ : ℝ)) := by
    rcases lt_or_gt_of_ne (fun h ↦ hne_k' (Fin.ext h)) with hlt | hgt
    · exact ⟨k₁', k₂', hlt, heq_Γ'⟩
    · exact ⟨k₂', k₁', hgt, heq_Γ'.symm⟩
  -- Without loss of generality `k₁ < k₂` so `d := k₂ - k₁ ≥ 1`.
  have hex_ret : ∃ d : ℕ, 0 < d ∧ d ≤ N_fib ∧ Γ_big (2 * Real.pi * (d : ℝ)) = z₀ := by
    obtain ⟨k₁, k₂, hlt, heq_Γ⟩ := hex_ordered
    let d : ℕ := k₂.1 - k₁.1
    have hd_pos : 0 < d := Nat.sub_pos_of_lt hlt
    have hd_le : d ≤ N_fib := by omega
    -- Compare `t ↦ Γ_big (2π * k₁ - t)` and `t ↦ Γ_big (2π * k₁ - t + 2π * d)` on `[0, 2π * k₁]`
    -- running backwards from `t = 2π * k₁` to `0`!
    let b_back : ℝ := 2 * Real.pi * (k₁.1 : ℝ)
    have hb_back_nn : 0 ≤ b_back := by positivity
    let Γ_1 (t : ℝ) : E := Γ_big (b_back - t)
    let Γ_2 (t : ℝ) : E := Γ_big (b_back - t + 2 * Real.pi * (d : ℝ))
    have hpol_shift : ∀ φ : ℝ, pol r (φ + 2 * Real.pi * (d : ℝ)) = pol r φ := fun φ ↦ by
      dsimp only [pol]
      have h1 : Real.cos (φ + 2 * Real.pi * (d : ℝ)) = Real.cos φ := by
        rw [show 2 * Real.pi * (d : ℝ) = (d : ℝ) * (2 * Real.pi) by ring]
        exact Real.cos_add_nat_mul_two_pi φ d
      have h2 : Real.sin (φ + 2 * Real.pi * (d : ℝ)) = Real.sin φ := by
        rw [show 2 * Real.pi * (d : ℝ) = (d : ℝ) * (2 * Real.pi) by ring]
        exact Real.sin_add_nat_mul_two_pi φ d
      rw [h1, h2]
    have hsub1 : ∀ t ∈ Icc 0 b_back, b_back - t ∈ Icc 0 T_big := fun t ht ↦ by
      refine ⟨by linarith [ht.2], ?_⟩
      dsimp only [b_back, T_big]
      have h1 : (k₁.1 : ℝ) ≤ (N_fib : ℝ) + 1 := by exact_mod_cast k₁.2.le
      nlinarith [Real.pi_pos, ht.1]
    have hsub2 : ∀ t ∈ Icc 0 b_back, b_back - t + 2 * Real.pi * (d : ℝ) ∈ Icc 0 T_big := fun t ht ↦ by
      refine ⟨by linarith [ht.2, show (0 : ℝ) ≤ 2 * Real.pi * (d : ℝ) by positivity], ?_⟩
      have hsum_eq : b_back + 2 * Real.pi * (d : ℝ) = 2 * Real.pi * (k₂.1 : ℝ) := by
        dsimp only [b_back, d]
        rw [Nat.cast_sub hlt.le]; ring
      dsimp only [T_big]
      have h1 : (k₂.1 : ℝ) ≤ (N_fib : ℝ) + 1 := by exact_mod_cast k₂.2.le
      nlinarith [Real.pi_pos, ht.1, hsum_eq]
    have hinit_back : Γ_1 0 = Γ_2 0 := by
      dsimp only [Γ_1, Γ_2]
      have hsum_eq : b_back - 0 + 2 * Real.pi * (d : ℝ) = 2 * Real.pi * (k₂.1 : ℝ) := by
        dsimp only [b_back, d]; rw [Nat.cast_sub hlt.le]; ring
      rw [hsum_eq, sub_zero]
      exact heq_Γ
    have huniq_back := path_lifting_unique hloc_inj hb_back_nn (γ := fun t ↦ pol r (b_back - t))
      (Γ₁ := Γ_1) (Γ₂ := Γ_2)
      (hΓ_big_cont.comp (continuousOn_const.sub continuousOn_id) hsub1)
      (hΓ_big_cont.comp ((continuousOn_const.sub continuousOn_id).add continuousOn_const) hsub2)
      (fun t ht ↦ hΓ_big_lift _ (hsub1 t ht))
      (fun t ht ↦ by
        have h1 := hΓ_big_lift _ (hsub2 t ht)
        refine ⟨h1.1, ?_⟩
        change projL (Γ_2 t) = pol r (b_back - t)
        have h12 : projL (Γ_2 t) = pol r (b_back - t + 2 * Real.pi * (d : ℝ)) := h1.2
        rw [h12, hpol_shift])
      hinit_back
    have hat_b := huniq_back b_back ⟨hb_back_nn, le_rfl⟩
    change Γ_big (b_back - b_back) = Γ_big (b_back - b_back + 2 * Real.pi * (d : ℝ)) at hat_b
    rw [sub_self, zero_add, hΓ_big_0] at hat_b
    exact ⟨d, hd_pos, hd_le, hat_b.symm⟩
  -- Let `κ` be the minimal positive return time `Nat.find hex_ret`.
  let κ : ℕ := Nat.find hex_ret
  have hκ_spec := Nat.find_spec hex_ret
  have hκ_pos : 0 < κ := hκ_spec.1
  have hκ_le : κ ≤ N_fib := hκ_spec.2.1
  have hκ_ret : Γ_big (2 * Real.pi * (κ : ℝ)) = z₀ := hκ_spec.2.2
  have hκ_min : ∀ m : ℕ, 0 < m → m < κ → Γ_big (2 * Real.pi * (m : ℝ)) ≠ z₀ := fun m hm hlt hEq ↦
    Nat.find_min hex_ret hlt ⟨hm, hlt.le.trans hκ_le, hEq⟩
  -- Build a globally `2πκ`-periodic continuous lift `Γ_per : ℝ → E` of `φ ↦ pol r φ`
  -- by wrapping `φ` modulo `2πκ` into `[0, 2πκ]`, and apply `winding_eq_one_of_embedded_plane_lift`!
  let P_per : ℝ := 2 * Real.pi * (κ : ℝ)
  have hP_pos : 0 < P_per := by dsimp only [P_per]; positivity
  have hP_le_T : P_per ≤ T_big := by
    dsimp only [P_per, T_big]
    have h1 : (κ : ℝ) ≤ (N_fib : ℝ) + 1 := by exact_mod_cast hκ_le.trans (Nat.le_succ N_fib)
    nlinarith [Real.pi_pos]
  let wrap (φ : ℝ) : ℝ := φ - P_per * ↑(Int.floor (φ / P_per))
  have hwrap_mem : ∀ φ : ℝ, wrap φ ∈ Ico 0 P_per := fun φ ↦ by
    dsimp only [wrap]
    have h1 := Int.floor_le (φ / P_per)
    have h2 := Int.lt_floor_add_one (φ / P_per)
    have h1' := (le_div_iff₀ hP_pos).mp h1
    have h2' := (div_lt_iff₀ hP_pos).mp h2
    exact ⟨by linarith, by linarith⟩
  have hwrap_per : ∀ φ : ℝ, wrap (φ + P_per) = wrap φ := fun φ ↦ by
    dsimp only [wrap]
    have h1 : (φ + P_per) / P_per = φ / P_per + 1 := by field_simp [hP_pos.ne']
    rw [h1, Int.floor_add_one]; push_cast; ring
  have hwrap_id : ∀ φ ∈ Ico 0 P_per, wrap φ = φ := fun φ hφ ↦ by
    dsimp only [wrap]
    have hfl : Int.floor (φ / P_per) = 0 :=
      Int.floor_eq_zero_iff.mpr ⟨div_nonneg hφ.1 hP_pos.le, (div_lt_one hP_pos).mpr hφ.2⟩
    simp [hfl]
  let f_ht (φ : ℝ) : ℝ := r⁻¹ * ⟪Γ_big (wrap φ) - q, ν₀⟫_ℝ
  have hf_per : ∀ φ : ℝ, f_ht (φ + 2 * Real.pi * (κ : ℝ)) = f_ht φ := fun φ ↦ by
    dsimp only [f_ht]; rw [show 2 * Real.pi * (κ : ℝ) = P_per from rfl, hwrap_per]
  have hf_cont : Continuous f_ht := by
    -- `Γ_big ∘ wrap` is continuous everywhere because `Γ_big` is continuous on `[0, P_per]`
    -- and `Γ_big P_per = z₀ = Γ_big 0`!
    have hΓ_per_cont : Continuous (fun φ ↦ Γ_big (wrap φ)) := by
      rw [continuous_iff_continuousAt]
      intro φ₀
      let n₀ : ℤ := Int.floor (φ₀ / P_per)
      by_cases hbdry : φ₀ = P_per * (n₀ : ℝ)
      · -- At a multiple of `P_per`, check left and right limits coincide with `Γ_big 0 = z₀`.
        have hval0 : Γ_big (wrap φ₀) = z₀ := by
          have hw0 : wrap φ₀ = 0 := by
            dsimp only [wrap]
            have hfl : Int.floor (φ₀ / P_per) = n₀ := rfl
            rw [hfl, hbdry, sub_self]
          rw [hw0, hΓ_big_0]
        rw [ContinuousAt, hval0, ← nhdsLT_sup_nhdsGE]
        -- Use `tendsto_nhdsWithin_Iio` and `tendsto_nhdsWithin_Ici` via `ContinuousWithinAt`.
        have hright : Tendsto (fun φ ↦ Γ_big (wrap φ)) (𝓝[≥] φ₀) (𝓝 z₀) := by
          have hev : (fun φ ↦ Γ_big (wrap φ)) =ᶠ[𝓝[≥] φ₀] fun φ ↦ Γ_big (φ - P_per * (n₀ : ℝ)) := by
            filter_upwards [Ico_mem_nhdsGE (lt_add_of_pos_right φ₀ hP_pos)] with φ hφ
            have hfl : Int.floor (φ / P_per) = n₀ := by
              rw [Int.floor_eq_iff]
              refine ⟨(le_div_iff₀ hP_pos).mpr (by linarith [hφ.1, hbdry]),
                (div_lt_iff₀ hP_pos).mpr (by linarith [hφ.2, hbdry])⟩
            simp only [wrap, hfl]
          refine Tendsto.congr' hev.symm ?_
          have h1 : Tendsto (fun φ ↦ φ - P_per * (n₀ : ℝ)) (𝓝[≥] φ₀) (𝓝[Icc 0 T_big] 0) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨by
              have hsub_t : Tendsto (fun φ : ℝ ↦ φ - P_per * (n₀ : ℝ)) (𝓝[≥] φ₀) (𝓝 (φ₀ - P_per * (n₀ : ℝ))) :=
                (continuousAt_id.sub continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
              simpa [hbdry] using hsub_t, ?_⟩
            filter_upwards [Ico_mem_nhdsGE (lt_add_of_pos_right φ₀ hP_pos)] with φ hφ
            exact ⟨by linarith [hφ.1, hbdry], by linarith [hφ.2, hbdry, hP_le_T]⟩
          rw [← hΓ_big_0]
          exact (hΓ_big_cont 0 ⟨le_rfl, hT_big_nn⟩).tendsto.comp h1
        have hleft : Tendsto (fun φ ↦ Γ_big (wrap φ)) (𝓝[<] φ₀) (𝓝 z₀) := by
          have hev : (fun φ ↦ Γ_big (wrap φ)) =ᶠ[𝓝[<] φ₀]
              fun φ ↦ Γ_big (φ - P_per * ((n₀ - 1 : ℤ) : ℝ)) := by
            filter_upwards [Ioo_mem_nhdsLT (sub_lt_self φ₀ hP_pos)] with φ hφ
            have hfl : Int.floor (φ / P_per) = n₀ - 1 := by
              rw [Int.floor_eq_iff]
              push_cast
              refine ⟨(le_div_iff₀ hP_pos).mpr (by linarith [hφ.1, hbdry]),
                (div_lt_iff₀ hP_pos).mpr (by linarith [hφ.2, hbdry])⟩
            simp only [wrap, hfl]
          refine Tendsto.congr' hev.symm ?_
          have h1 : Tendsto (fun φ ↦ φ - P_per * ((n₀ - 1 : ℤ) : ℝ)) (𝓝[<] φ₀) (𝓝[Icc 0 T_big] P_per) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨by
              have heq : φ₀ - P_per * ((n₀ - 1 : ℤ) : ℝ) = P_per := by rw [hbdry]; push_cast; ring
              have hsub_t : Tendsto (fun φ : ℝ ↦ φ - P_per * ((n₀ - 1 : ℤ) : ℝ)) (𝓝[<] φ₀)
                  (𝓝 (φ₀ - P_per * ((n₀ - 1 : ℤ) : ℝ))) :=
                (continuousAt_id.sub continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
              rw [heq] at hsub_t; exact hsub_t, ?_⟩
            filter_upwards [Ioo_mem_nhdsLT (sub_lt_self φ₀ hP_pos)] with φ hφ
            push_cast
            exact ⟨by linarith [hφ.1, hbdry], by linarith [hφ.2, hbdry, hP_le_T]⟩
          rw [← hκ_ret]
          exact (hΓ_big_cont P_per ⟨hP_pos.le, hP_le_T⟩).tendsto.comp h1
        exact tendsto_sup.mpr ⟨hleft, hright⟩
      · -- Away from multiples of `P_per`, `Int.floor (φ / P_per)` is locally constant!
        have hgt : P_per * (n₀ : ℝ) < φ₀ := by
          have hle : (n₀ : ℝ) * P_per ≤ φ₀ := (le_div_iff₀ hP_pos).mp (Int.floor_le (φ₀ / P_per))
          exact lt_of_le_of_ne (by linarith) (Ne.symm hbdry)
        have hlt_top : φ₀ < P_per * ((n₀ : ℝ) + 1) := by
          have := (div_lt_iff₀ hP_pos).mp (Int.lt_floor_add_one (φ₀ / P_per)); linarith
        have hev : (fun φ ↦ Γ_big (wrap φ)) =ᶠ[𝓝 φ₀] fun φ ↦ Γ_big (φ - P_per * (n₀ : ℝ)) := by
          filter_upwards [Ioo_mem_nhds hgt hlt_top] with φ hφ
          have hfl : Int.floor (φ / P_per) = n₀ := by
            rw [Int.floor_eq_iff]
            refine ⟨(le_div_iff₀ hP_pos).mpr (by linarith [hφ.1]),
              (div_lt_iff₀ hP_pos).mpr (by linarith [hφ.2])⟩
          simp only [wrap, hfl]
        have hmem_Ioo : φ₀ - P_per * (n₀ : ℝ) ∈ Ioo 0 P_per := ⟨by linarith, by linarith⟩
        have hΓ_at : ContinuousAt Γ_big (φ₀ - P_per * (n₀ : ℝ)) :=
          hΓ_big_cont.continuousAt (Icc_mem_nhds hmem_Ioo.1 (hmem_Ioo.2.trans_le hP_le_T))
        have hc : ContinuousAt (fun φ ↦ Γ_big (φ - P_per * (n₀ : ℝ))) φ₀ :=
          ContinuousAt.comp (g := Γ_big) (f := fun φ ↦ φ - P_per * (n₀ : ℝ))
            hΓ_at (continuousAt_id.sub continuousAt_const)
        exact hc.congr hev.symm
    exact continuous_const.mul ((hΓ_per_cont.sub continuous_const).inner continuous_const)
  have hb00_g : ⟪b 0, b 0⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 0, one_pow]
  have hb11_g : ⟪b 1, b 1⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 1, one_pow]
  have hb01_g : ⟪b 0, b 1⟫_ℝ = 0 := b.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)
  have hb10_g : ⟪b 1, b 0⟫_ℝ = 0 := b.orthonormal.2 (by decide : (1 : Fin 2) ≠ 0)
  -- Show the cylindrical lift `φ ↦ q + (cos φ • b 0 + sin φ • b 1) + f_ht φ • ν₀` is injective on `[0, 2πκ)`.
  have hf_inj : Set.InjOn
      (fun φ : ℝ ↦ q + (Real.cos φ • ((b 0 : L₀) : E) + Real.sin φ • ((b 1 : L₀) : E)) + f_ht φ • ν₀)
      (Ico (0 : ℝ) (2 * Real.pi * (κ : ℝ))) := by
    intro φ₁ h₁ φ₂ h₂ heq
    -- Multiply `heq - q` by `r` to recover `Γ_big φ₁ = Γ_big φ₂`!
    have hΓ_eq_val : ∀ φ ∈ Ico 0 P_per,
        Γ_big φ = q + r • (Real.cos φ • ((b 0 : L₀) : E) + Real.sin φ • ((b 1 : L₀) : E)) +
          (r * f_ht φ) • ν₀ := by
      intro φ hφ
      have hlift := hΓ_big_lift φ ⟨hφ.1, hφ.2.le.trans hP_le_T⟩
      have hd := orthogonal_decomp_of_surfacePlane_normal hdim hL₀ hν₀_orth hν₀_norm (Γ_big φ - q)
      have hproj : L₀.starProjection (Γ_big φ - q) = (pol r φ : E) := congrArg Subtype.val hlift.2
      rw [hproj] at hd
      have hf_eq : r * f_ht φ = ⟪Γ_big φ - q, ν₀⟫_ℝ := by
        dsimp only [f_ht]; rw [hwrap_id φ hφ, mul_inv_cancel_left₀ hr.ne']
      rw [hf_eq]
      have hsub := sub_eq_iff_eq_add'.mp hd
      simpa only [pol, Submodule.coe_smul, Submodule.coe_add, add_assoc] using hsub
    have hΓ12 : Γ_big φ₁ = Γ_big φ₂ := by
      have hsub : (Real.cos φ₁ • ((b 0 : L₀) : E) + Real.sin φ₁ • ((b 1 : L₀) : E)) + f_ht φ₁ • ν₀ =
          (Real.cos φ₂ • ((b 0 : L₀) : E) + Real.sin φ₂ • ((b 1 : L₀) : E)) + f_ht φ₂ • ν₀ := by
        have := congrArg (fun w : E ↦ w - q) heq
        simpa only [add_assoc, add_sub_cancel_left] using this
      have hsm := congrArg (fun w : E ↦ q + r • w) hsub
      rw [hΓ_eq_val φ₁ h₁, hΓ_eq_val φ₂ h₂]
      simpa only [smul_add, smul_smul, add_assoc] using hsm
    -- Also `pol r φ₁ = pol r φ₂`, so `cos φ₁ = cos φ₂` and `sin φ₁ = sin φ₂`, hence `φ₂ - φ₁ = 2π * m`!
    have hpol12 : pol r φ₁ = pol r φ₂ := by
      have h1 : projL (Γ_big φ₁) = pol r φ₁ := (hΓ_big_lift φ₁ ⟨h₁.1, h₁.2.le.trans hP_le_T⟩).2
      have h2 : projL (Γ_big φ₂) = pol r φ₂ := (hΓ_big_lift φ₂ ⟨h₂.1, h₂.2.le.trans hP_le_T⟩).2
      rw [← h1, hΓ12, h2]
    have hunit12 : Real.cos φ₁ • b 0 + Real.sin φ₁ • b 1 = Real.cos φ₂ • b 0 + Real.sin φ₂ • b 1 :=
      smul_right_injective L₀ hr.ne' hpol12
    have hcos12 : Real.cos φ₁ = Real.cos φ₂ := by
      have := congrArg (fun v : L₀ ↦ ⟪v, b 0⟫_ℝ) hunit12
      simp only [inner_add_left, real_inner_smul_left, hb00_g, hb10_g, mul_one, mul_zero, add_zero] at this
      exact this
    have hsin12 : Real.sin φ₁ = Real.sin φ₂ := by
      have := congrArg (fun v : L₀ ↦ ⟪v, b 1⟫_ℝ) hunit12
      simp only [inner_add_left, real_inner_smul_left, hb11_g, hb01_g, mul_one, mul_zero, zero_add] at this
      exact this
    have hexp12 : Complex.exp ((φ₁ : ℂ) * Complex.I) = Complex.exp ((φ₂ : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos12, hsin12]
    obtain ⟨m_int, hm_eq⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp12
    have hdiff_real : φ₁ = φ₂ + (m_int : ℝ) * (2 * Real.pi) := by
      have h1 := congrArg (fun z : ℂ ↦ (z / Complex.I).re) hm_eq
      have hL : ((φ₁ : ℂ) * Complex.I / Complex.I).re = φ₁ := by
        rw [mul_div_cancel_right₀ _ Complex.I_ne_zero, Complex.ofReal_re]
      have hR : (((φ₂ : ℂ) * Complex.I + ↑m_int * (2 * ↑Real.pi * Complex.I)) / Complex.I).re =
          φ₂ + (m_int : ℝ) * (2 * Real.pi) := by
        have heqC : ((φ₂ : ℂ) * Complex.I + ↑m_int * (2 * ↑Real.pi * Complex.I)) / Complex.I =
            ((φ₂ + (m_int : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
          push_cast; field_simp [Complex.I_ne_zero]
        rw [heqC, Complex.ofReal_re]
      rwa [hL, hR] at h1
    by_contra hne_φ
    have hcontra : ∀ (a₁ a₂ : ℝ), a₁ ∈ Ico 0 P_per → a₂ ∈ Ico 0 P_per → a₁ < a₂ →
        Γ_big a₁ = Γ_big a₂ → (∃ k_z : ℤ, a₁ = a₂ + (k_z : ℝ) * (2 * Real.pi)) → False := by
      intro a₁ a₂ ha₁ ha₂ hlt_a hΓa ⟨k_z, hka⟩
      have hk_neg : k_z < 0 := by
        have : (k_z : ℝ) * (2 * Real.pi) < 0 := by linarith
        have : (k_z : ℝ) < 0 := by nlinarith [Real.pi_pos]
        exact_mod_cast this
      let m_nat : ℕ := (-k_z).toNat
      have hm_nat_pos : 0 < m_nat := by omega
      have hm_nat_eq : (m_nat : ℝ) * (2 * Real.pi) = a₂ - a₁ := by
        have h1 : (m_nat : ℤ) = -k_z := Int.toNat_of_nonneg (by omega)
        have h2 : (m_nat : ℝ) = -(k_z : ℝ) := by exact_mod_cast h1
        rw [h2]; linarith
      have hm_nat_lt : m_nat < κ := by
        have hlt_r : (m_nat : ℝ) * (2 * Real.pi) < (κ : ℝ) * (2 * Real.pi) := by
          have : a₂ - a₁ < P_per := by linarith [ha₁.1, ha₂.2]
          dsimp only [P_per] at this; linarith
        have : (m_nat : ℝ) < (κ : ℝ) := by nlinarith [Real.pi_pos]
        exact_mod_cast this
      have hpol_m : ∀ φ : ℝ, pol r (φ + (m_nat : ℝ) * (2 * Real.pi)) = pol r φ := fun φ ↦ by
        dsimp only [pol]
        rw [Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
      have ha₁_le : a₁ ≤ T_big := ha₁.2.le.trans hP_le_T
      have ha₂_le : a₂ ≤ T_big := ha₂.2.le.trans hP_le_T
      have huniq_m := path_lifting_unique hloc_inj ha₁.1 (γ := fun t ↦ pol r (a₁ - t))
        (Γ₁ := fun t ↦ Γ_big (a₁ - t)) (Γ₂ := fun t ↦ Γ_big (a₂ - t))
        (hΓ_big_cont.comp (continuousOn_const.sub continuousOn_id)
          (fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1, ha₁_le]⟩))
        (hΓ_big_cont.comp (continuousOn_const.sub continuousOn_id)
          (fun t ht ↦ ⟨by linarith [ht.2, hlt_a], by linarith [ht.1, ha₂_le]⟩))
        (fun t ht ↦ hΓ_big_lift _ ⟨by linarith [ht.2], by linarith [ht.1, ha₁_le]⟩)
        (fun t ht ↦ by
          have h1 := hΓ_big_lift (a₂ - t) ⟨by linarith [ht.2, hlt_a], by linarith [ht.1, ha₂_le]⟩
          refine ⟨h1.1, ?_⟩
          change projL (Γ_big (a₂ - t)) = pol r (a₁ - t)
          have h12 : projL (Γ_big (a₂ - t)) = pol r (a₂ - t) := h1.2
          rw [h12, show a₂ - t = (a₁ - t) + (m_nat : ℝ) * (2 * Real.pi) by linarith, hpol_m])
        (by simpa using hΓa)
      have hat_a1 := huniq_m a₁ ⟨ha₁.1, le_rfl⟩
      rw [sub_self, hΓ_big_0, ← hm_nat_eq, mul_comm] at hat_a1
      exact hκ_min m_nat hm_nat_pos hm_nat_lt hat_a1.symm
    rcases lt_or_gt_of_ne hne_φ with hlt | hgt
    · exact hcontra φ₁ φ₂ h₁ h₂ hlt hΓ12 ⟨m_int, hdiff_real⟩
    · exact hcontra φ₂ φ₁ h₂ h₁ hgt hΓ12.symm ⟨-m_int, by push_cast; linarith⟩
  have hκ_eq_one : κ = 1 :=
    winding_eq_one_of_embedded_plane_lift L₀ b hν₀_orth hν₀_norm q hκ_pos hf_cont hf_per hf_inj
  have hloop_r : Γ_big (2 * Real.pi) = z₀ := by
    simpa [hκ_eq_one] using hκ_ret
  -- Step 3: Build a global continuous section `G_lift : Ω → S_mid` via radial + angular lifting!
  -- First, for any `ρ ∈ (r_min, r_max)`, lift the radial segment between `r` and `ρ` at angle `0`
  -- starting from `z₀`, and then lift the circle `φ ↦ pol ρ φ` on `[0, 2π]`.
  have hrad_lift : ∀ ρ ∈ Ioo r_min r_max,
      ∃ z_ρ ∈ S_mid, projL z_ρ = pol ρ 0 ∧
        (∃ Γ_r : ℝ → E, ContinuousOn Γ_r (Icc 0 1) ∧ Γ_r 0 = z₀ ∧ Γ_r 1 = z_ρ ∧
          ∀ s ∈ Icc (0 : ℝ) 1, Γ_r s ∈ S_mid ∧ projL (Γ_r s) = pol ((1 - s) * r + s * ρ) 0) ∧
        ∃ Γ_ρ : ℝ → E, ContinuousOn Γ_ρ (Icc 0 (2 * Real.pi)) ∧
          Γ_ρ 0 = z_ρ ∧ Γ_ρ (2 * Real.pi) = z_ρ ∧
          ∀ φ ∈ Icc 0 (2 * Real.pi), Γ_ρ φ ∈ S_mid ∧ projL (Γ_ρ φ) = pol ρ φ := by
    intro ρ hρ
    let γ_rad (s : ℝ) : L₀ := pol ((1 - s) * r + s * ρ) 0
    have hγ_rad_cont : ContinuousOn γ_rad (Icc 0 1) :=
      (hpol_cont.comp (by fun_prop : Continuous fun s : ℝ ↦ ((1 - s) * r + s * ρ, (0 : ℝ)))).continuousOn
    have hγ_rad_mem : ∀ s ∈ Icc (0 : ℝ) 1, γ_rad s ∈ Ω := fun s hs ↦ by
      have hlo : r_min < (1 - s) * r + s * ρ := by
        by_cases hs0 : s = 0
        · subst hs0; simpa using hmin_lt_r
        · nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (sub_pos.mpr hmin_lt_r).le,
            mul_pos (lt_of_le_of_ne hs.1 (Ne.symm hs0)) (sub_pos.mpr hρ.1)]
      have hhi : (1 - s) * r + s * ρ < r_max := by
        by_cases hs0 : s = 0
        · subst hs0; simpa using hr_lt_max
        · nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (sub_pos.mpr hr_lt_max).le,
            mul_pos (lt_of_le_of_ne hs.1 (Ne.symm hs0)) (sub_pos.mpr hρ.2)]
      exact hpol_mem _ 0 hlo hhi
    obtain ⟨Γ_rad, hΓr_cont, hΓr_0, hΓr_lift⟩ := path_lifting_exists heven_ex zero_le_one
      hγ_rad_cont hγ_rad_mem hz₀_S (by change projL z₀ = γ_rad 0; simpa [γ_rad] using hz₀_π)
    let H_hom (p : ℝ × ℝ) : L₀ := pol ((1 - p.1) * r + p.1 * ρ) p.2
    have hH_cont : ContinuousOn H_hom (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) :=
      (hpol_cont.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦
        ((1 - p.1) * r + p.1 * ρ, p.2))).continuousOn
    have hH_mem : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 (2 * Real.pi), H_hom p ∈ Ω := fun p hp ↦ by
      have hlo : r_min < (1 - p.1) * r + p.1 * ρ := by
        by_cases hs0 : p.1 = 0
        · rw [hs0]; simpa using hmin_lt_r
        · nlinarith [mul_nonneg (sub_nonneg.mpr hp.1.2) (sub_pos.mpr hmin_lt_r).le,
            mul_pos (lt_of_le_of_ne hp.1.1 (Ne.symm hs0)) (sub_pos.mpr hρ.1)]
      have hhi : (1 - p.1) * r + p.1 * ρ < r_max := by
        by_cases hs0 : p.1 = 0
        · rw [hs0]; simpa using hr_lt_max
        · nlinarith [mul_nonneg (sub_nonneg.mpr hp.1.2) (sub_pos.mpr hr_lt_max).le,
            mul_pos (lt_of_le_of_ne hp.1.1 (Ne.symm hs0)) (sub_pos.mpr hρ.2)]
      exact hpol_mem _ p.2 hlo hhi
    have hex_Γs : ∀ s : ↥(Icc (0 : ℝ) 1), ∃ Γ_s : ℝ → E,
        ContinuousOn Γ_s (Icc 0 (2 * Real.pi)) ∧ Γ_s 0 = Γ_rad s.1 ∧
        ∀ φ ∈ Icc 0 (2 * Real.pi), Γ_s φ ∈ S_mid ∧ projL (Γ_s φ) = H_hom (s.1, φ) := fun s ↦
      path_lifting_exists heven_ex (by positivity)
        (hH_cont.comp (continuousOn_const.prodMk continuousOn_id) fun φ hφ ↦ ⟨s.2, hφ⟩)
        (fun φ hφ ↦ hH_mem (s.1, φ) ⟨s.2, hφ⟩)
        (hΓr_lift s.1 s.2).1 (hΓr_lift s.1 s.2).2
    choose Γ_s hΓs_cont hΓs_0 hΓs_lift using hex_Γs
    let Γ_fam (s : ℝ) : ℝ → E := fun φ ↦ if h : s ∈ Icc (0 : ℝ) 1 then Γ_s ⟨s, h⟩ φ else z₀
    have hcont_end : ContinuousOn (fun s ↦ Γ_fam s (2 * Real.pi)) (Icc 0 1) :=
      continuousOn_homotopy_lift_endpoint hloc_inj heven_hom zero_le_one (by positivity)
        hH_cont hH_mem hΓr_cont hΓr_lift
        (fun s hs ↦ by simpa only [Γ_fam, dite_eq_left hs] using hΓs_cont ⟨s, hs⟩)
        (fun s hs ↦ by simpa only [Γ_fam, dite_eq_left hs] using hΓs_0 ⟨s, hs⟩)
        (fun s hs φ hφ ↦ by simpa only [Γ_fam, dite_eq_left hs] using hΓs_lift ⟨s, hs⟩ φ hφ)
    have h0_eq : Γ_fam 0 (2 * Real.pi) = Γ_rad 0 := by
      have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have h2pi_le : 2 * Real.pi ≤ T_big := by
        have h1 : (1 : ℝ) ≤ (N_fib : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N_fib]
        dsimp only [T_big]; nlinarith [Real.pi_pos]
      have huniq0 := path_lifting_unique hloc_inj (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        (γ := fun φ ↦ pol r φ)
        (Γ₁ := Γ_s ⟨0, h0_mem⟩) (Γ₂ := Γ_big)
        (hΓs_cont ⟨0, h0_mem⟩)
        (hΓ_big_cont.mono (fun φ hφ ↦ ⟨hφ.1, hφ.2.trans h2pi_le⟩))
        (fun φ hφ ↦ by
          have h1 := hΓs_lift ⟨0, h0_mem⟩ φ hφ
          simpa only [H_hom, sub_zero, one_mul, zero_mul, add_zero] using h1)
        (fun φ hφ ↦ hΓ_big_lift φ ⟨hφ.1, hφ.2.trans h2pi_le⟩)
        (by simp only [hΓs_0 ⟨0, h0_mem⟩, hΓr_0, hΓ_big_0])
      have h_eq0 : Γ_fam 0 (2 * Real.pi) = Γ_s ⟨0, h0_mem⟩ (2 * Real.pi) := by
        simp only [Γ_fam, dite_eq_left h0_mem]
      rw [h_eq0, huniq0 (2 * Real.pi) ⟨by positivity, le_rfl⟩, hloop_r, hΓr_0]
    have huniq_rad := path_lifting_unique hloc_inj zero_le_one (γ := γ_rad)
      hcont_end hΓr_cont
      (fun s hs ↦ by
        have h1 := hΓs_lift ⟨s, hs⟩ (2 * Real.pi) ⟨by positivity, le_rfl⟩
        refine ⟨by simpa only [Γ_fam, dite_eq_left hs] using h1.1, ?_⟩
        change projL (Γ_fam s (2 * Real.pi)) = γ_rad s
        have h2 : projL (Γ_fam s (2 * Real.pi)) = H_hom (s, 2 * Real.pi) := by
          simpa only [Γ_fam, dite_eq_left hs] using h1.2
        rw [h2]
        simp [H_hom, γ_rad, pol])
      hΓr_lift h0_eq
    have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hclosed_1 : Γ_fam 1 (2 * Real.pi) = Γ_rad 1 := huniq_rad 1 h1_mem
    refine ⟨Γ_rad 1, (hΓr_lift 1 h1_mem).1,
      by have h1 : projL (Γ_rad 1) = γ_rad 1 := (hΓr_lift 1 h1_mem).2; simpa [γ_rad] using h1,
      ⟨Γ_rad, hΓr_cont, hΓr_0, rfl, hΓr_lift⟩,
      Γ_fam 1, by simpa only [Γ_fam, dite_eq_left h1_mem] using hΓs_cont ⟨1, h1_mem⟩,
      by simpa only [Γ_fam, dite_eq_left h1_mem] using hΓs_0 ⟨1, h1_mem⟩, hclosed_1, fun φ hφ ↦ ?_⟩
    have h1 := hΓs_lift ⟨1, h1_mem⟩ φ hφ
    simpa only [Γ_fam, dite_eq_left h1_mem, H_hom, sub_self, zero_mul, one_mul, zero_add] using h1
  choose z_rad hz_rad_S hz_rad_π hrad_wit Γ_rad_c hΓrc_cont hΓrc_0 hΓrc_2pi hΓrc_lift using
    fun ρ : ↥(Ioo r_min r_max) ↦ hrad_lift ρ.1 ρ.2
  -- Define `2π`-periodic extension `Γ_ext ρ φ` for `ρ : ↥(Ioo r_min r_max)` and `φ : ℝ`.
  let wrap2pi (φ : ℝ) : ℝ := φ - (2 * Real.pi) * ↑(Int.floor (φ / (2 * Real.pi)))
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hwrap2_mem : ∀ φ : ℝ, wrap2pi φ ∈ Ico 0 (2 * Real.pi) := fun φ ↦ by
    dsimp only [wrap2pi]
    have h1 := (le_div_iff₀ h2pi_pos).mp (Int.floor_le (φ / (2 * Real.pi)))
    have h2 := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (φ / (2 * Real.pi)))
    exact ⟨by linarith, by linarith⟩
  have hwrap2_per : ∀ φ : ℝ, wrap2pi (φ + 2 * Real.pi) = wrap2pi φ := fun φ ↦ by
    dsimp only [wrap2pi]
    have h1 : (φ + 2 * Real.pi) / (2 * Real.pi) = φ / (2 * Real.pi) + 1 := by field_simp [h2pi_pos.ne']
    rw [h1, Int.floor_add_one]; push_cast; ring
  have hwrap2_id : ∀ φ ∈ Ico 0 (2 * Real.pi), wrap2pi φ = φ := fun φ hφ ↦ by
    dsimp only [wrap2pi]
    have hfl : Int.floor (φ / (2 * Real.pi)) = 0 :=
      Int.floor_eq_zero_iff.mpr ⟨div_nonneg hφ.1 h2pi_pos.le, (div_lt_one h2pi_pos).mpr hφ.2⟩
    simp [hfl]
  let Γ_ext (ρ : ↥(Ioo r_min r_max)) (φ : ℝ) : E := Γ_rad_c ρ (wrap2pi φ)
  have hΓext_cont : ∀ ρ : ↥(Ioo r_min r_max), Continuous (Γ_ext ρ) := by
    intro ρ
    rw [continuous_iff_continuousAt]
    intro φ₀
    let n₀ : ℤ := Int.floor (φ₀ / (2 * Real.pi))
    by_cases hbdry : φ₀ = 2 * Real.pi * (n₀ : ℝ)
    · have hval0 : Γ_ext ρ φ₀ = z_rad ρ := by
        have hw0 : wrap2pi φ₀ = 0 := by dsimp only [wrap2pi]; rw [hbdry]; simp [n₀]
        simp only [Γ_ext, hw0, hΓrc_0 ρ]
      rw [ContinuousAt, hval0, ← nhdsLT_sup_nhdsGE]
      have hright : Tendsto (Γ_ext ρ) (𝓝[≥] φ₀) (𝓝 (z_rad ρ)) := by
        have hev : Γ_ext ρ =ᶠ[𝓝[≥] φ₀] fun φ ↦ Γ_rad_c ρ (φ - 2 * Real.pi * (n₀ : ℝ)) := by
          filter_upwards [Ico_mem_nhdsGE (lt_add_of_pos_right φ₀ h2pi_pos)] with φ hφ
          have hfl : Int.floor (φ / (2 * Real.pi)) = n₀ := by
            rw [Int.floor_eq_iff]
            exact ⟨(le_div_iff₀ h2pi_pos).mpr (by linarith [hφ.1, hbdry]),
              (div_lt_iff₀ h2pi_pos).mpr (by linarith [hφ.2, hbdry])⟩
          simp only [Γ_ext, wrap2pi, hfl]
        refine Tendsto.congr' hev.symm ?_
        have h1 : Tendsto (fun φ ↦ φ - 2 * Real.pi * (n₀ : ℝ)) (𝓝[≥] φ₀) (𝓝[Icc 0 (2 * Real.pi)] 0) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨by
            have hsub_t : Tendsto (fun φ : ℝ ↦ φ - 2 * Real.pi * (n₀ : ℝ)) (𝓝[≥] φ₀)
                (𝓝 (φ₀ - 2 * Real.pi * (n₀ : ℝ))) :=
              (continuousAt_id.sub continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
            simpa [hbdry] using hsub_t, ?_⟩
          filter_upwards [Ico_mem_nhdsGE (lt_add_of_pos_right φ₀ h2pi_pos)] with φ hφ
          exact ⟨by linarith [hφ.1, hbdry], by linarith [hφ.2, hbdry]⟩
        rw [← hΓrc_0 ρ]
        exact (hΓrc_cont ρ 0 ⟨le_rfl, h2pi_pos.le⟩).tendsto.comp h1
      have hleft : Tendsto (Γ_ext ρ) (𝓝[<] φ₀) (𝓝 (z_rad ρ)) := by
        have hev : Γ_ext ρ =ᶠ[𝓝[<] φ₀] fun φ ↦ Γ_rad_c ρ (φ - 2 * Real.pi * ((n₀ - 1 : ℤ) : ℝ)) := by
          filter_upwards [Ioo_mem_nhdsLT (sub_lt_self φ₀ h2pi_pos)] with φ hφ
          have hfl : Int.floor (φ / (2 * Real.pi)) = n₀ - 1 := by
            rw [Int.floor_eq_iff]; push_cast
            exact ⟨(le_div_iff₀ h2pi_pos).mpr (by linarith [hφ.1, hbdry]),
              (div_lt_iff₀ h2pi_pos).mpr (by linarith [hφ.2, hbdry])⟩
          simp only [Γ_ext, wrap2pi, hfl]
        refine Tendsto.congr' hev.symm ?_
        have h1 : Tendsto (fun φ ↦ φ - 2 * Real.pi * ((n₀ - 1 : ℤ) : ℝ))
            (𝓝[<] φ₀) (𝓝[Icc 0 (2 * Real.pi)] (2 * Real.pi)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨by
            have heq : φ₀ - 2 * Real.pi * ((n₀ - 1 : ℤ) : ℝ) = 2 * Real.pi := by rw [hbdry]; push_cast; ring
            have hsub_t : Tendsto (fun φ : ℝ ↦ φ - 2 * Real.pi * ((n₀ - 1 : ℤ) : ℝ)) (𝓝[<] φ₀)
                (𝓝 (φ₀ - 2 * Real.pi * ((n₀ - 1 : ℤ) : ℝ))) :=
              (continuousAt_id.sub continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
            rw [heq] at hsub_t; exact hsub_t, ?_⟩
          filter_upwards [Ioo_mem_nhdsLT (sub_lt_self φ₀ h2pi_pos)] with φ hφ
          push_cast; exact ⟨by linarith [hφ.1, hbdry], by linarith [hφ.2, hbdry]⟩
        rw [← hΓrc_2pi ρ]
        exact (hΓrc_cont ρ (2 * Real.pi) ⟨h2pi_pos.le, le_rfl⟩).tendsto.comp h1
      exact tendsto_sup.mpr ⟨hleft, hright⟩
    · have hgt : 2 * Real.pi * (n₀ : ℝ) < φ₀ := by
        have hle : (n₀ : ℝ) * (2 * Real.pi) ≤ φ₀ := (le_div_iff₀ h2pi_pos).mp (Int.floor_le (φ₀ / (2 * Real.pi)))
        exact lt_of_le_of_ne (by linarith) (Ne.symm hbdry)
      have hlt_top : φ₀ < 2 * Real.pi * ((n₀ : ℝ) + 1) := by
        have := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (φ₀ / (2 * Real.pi))); linarith
      have hev : Γ_ext ρ =ᶠ[𝓝 φ₀] fun φ ↦ Γ_rad_c ρ (φ - 2 * Real.pi * (n₀ : ℝ)) := by
        filter_upwards [Ioo_mem_nhds hgt hlt_top] with φ hφ
        have hfl : Int.floor (φ / (2 * Real.pi)) = n₀ := by
          rw [Int.floor_eq_iff]
          exact ⟨(le_div_iff₀ h2pi_pos).mpr (by linarith [hφ.1]),
            (div_lt_iff₀ h2pi_pos).mpr (by linarith [hφ.2])⟩
        simp only [Γ_ext, wrap2pi, hfl]
      have hmem_Ioo : φ₀ - 2 * Real.pi * (n₀ : ℝ) ∈ Ioo 0 (2 * Real.pi) := ⟨by linarith, by linarith⟩
      have hΓrc_at : ContinuousAt (Γ_rad_c ρ) (φ₀ - 2 * Real.pi * (n₀ : ℝ)) :=
        (hΓrc_cont ρ).continuousAt (Icc_mem_nhds hmem_Ioo.1 hmem_Ioo.2)
      have hc : ContinuousAt (fun φ ↦ Γ_rad_c ρ (φ - 2 * Real.pi * (n₀ : ℝ))) φ₀ :=
        ContinuousAt.comp (g := Γ_rad_c ρ) (f := fun φ ↦ φ - 2 * Real.pi * (n₀ : ℝ))
          hΓrc_at (continuousAt_id.sub continuousAt_const)
      exact hc.congr hev.symm
  have hΓext_lift : ∀ (ρ : ↥(Ioo r_min r_max)) (φ : ℝ),
      Γ_ext ρ φ ∈ S_mid ∧ projL (Γ_ext ρ φ) = pol ρ.1 φ := by
    intro ρ φ
    have h1 := hΓrc_lift ρ (wrap2pi φ) ⟨(hwrap2_mem φ).1, (hwrap2_mem φ).2.le⟩
    refine ⟨h1.1, ?_⟩
    rw [h1.2]
    dsimp only [pol, wrap2pi]
    have hc : Real.cos (φ - 2 * Real.pi * ↑(Int.floor (φ / (2 * Real.pi)))) = Real.cos φ := by
      rw [sub_eq_add_neg, ← mul_neg]
      simpa [mul_comm (2 * Real.pi)] using Real.cos_add_int_mul_two_pi φ (-Int.floor (φ / (2 * Real.pi)))
    have hs : Real.sin (φ - 2 * Real.pi * ↑(Int.floor (φ / (2 * Real.pi)))) = Real.sin φ := by
      rw [sub_eq_add_neg, ← mul_neg]
      simpa [mul_comm (2 * Real.pi)] using Real.sin_add_int_mul_two_pi φ (-Int.floor (φ / (2 * Real.pi)))
    rw [hc, hs]
  have hΓext_per : ∀ (ρ : ↥(Ioo r_min r_max)) (φ : ℝ) (k : ℤ),
      Γ_ext ρ (φ + (k : ℝ) * (2 * Real.pi)) = Γ_ext ρ φ := by
    intro ρ φ k
    dsimp only [Γ_ext, wrap2pi]
    have hdiv : (φ + (k : ℝ) * (2 * Real.pi)) / (2 * Real.pi) = φ / (2 * Real.pi) + (k : ℝ) := by
      field_simp [h2pi_pos.ne']
    rw [hdiv, Int.floor_add_intCast]; push_cast; congr 1; ring
  let angle_of (x : L₀) : ℝ :=
    let a := Complex.arg (⟨⟪x, b 0⟫_ℝ / ‖x‖, ⟪x, b 1⟫_ℝ / ‖x‖⟩ : ℂ)
    if 0 ≤ a then a else a + 2 * Real.pi
  have hangle_mem : ∀ x ∈ Ω, angle_of x ∈ Ico 0 (2 * Real.pi) := fun x _ ↦ by
    dsimp only [angle_of]
    set a := Complex.arg (⟨⟪x, b 0⟫_ℝ / ‖x‖, ⟪x, b 1⟫_ℝ / ‖x‖⟩ : ℂ)
    split_ifs with h0
    · exact ⟨h0, lt_of_le_of_lt (Complex.arg_le_pi _) (by linarith [Real.pi_pos])⟩
    · have hgt := Complex.neg_pi_lt_arg (⟨⟪x, b 0⟫_ℝ / ‖x‖, ⟪x, b 1⟫_ℝ / ‖x‖⟩ : ℂ)
      exact ⟨by linarith, by linarith⟩
  have hpol_angle : ∀ x ∈ Ω, pol ‖x‖ (angle_of x) = x := by
    intro x hx
    have hx_pos : 0 < ‖x‖ := hr_min_pos.trans hx.1
    let c₀ : ℝ := ⟪x, b 0⟫_ℝ / ‖x‖
    let c₁ : ℝ := ⟪x, b 1⟫_ℝ / ‖x‖
    let z_c : ℂ := ⟨c₀, c₁⟩
    have hnorm_z : ‖z_c‖ = 1 := by
      have hsq : ‖x‖ ^ 2 = ⟪x, b 0⟫_ℝ ^ 2 + ⟪x, b 1⟫_ℝ ^ 2 := by
        have hsum := b.sum_sq_inner_right x
        simpa [Fin.sum_univ_two, real_inner_comm] using hsum.symm
      have hnorm_sq : ‖z_c‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        change c₀ * c₀ + c₁ * c₁ = 1
        dsimp only [c₀, c₁]; field_simp [hx_pos.ne']; linarith
      nlinarith [norm_nonneg z_c]
    have hcos_a : Real.cos (angle_of x) = c₀ := by
      have h1 : Real.cos (Complex.arg z_c) = c₀ := by
        have := Complex.cos_arg (show z_c ≠ 0 from fun h0 ↦ by simp [h0] at hnorm_z)
        simpa [hnorm_z, z_c] using this
      dsimp only [angle_of]
      split_ifs
      · exact h1
      · rw [Real.cos_add_two_pi]; exact h1
    have hsin_a : Real.sin (angle_of x) = c₁ := by
      have h1 : Real.sin (Complex.arg z_c) = c₁ := by
        have := Complex.sin_arg z_c
        simpa [hnorm_z, z_c] using this
      dsimp only [angle_of]
      split_ifs
      · exact h1
      · rw [Real.sin_add_two_pi]; exact h1
    have hrepr := b.sum_repr' x
    rw [Fin.sum_univ_two] at hrepr
    dsimp only [pol]
    rw [hcos_a, hsin_a, smul_add, smul_smul, smul_smul]
    dsimp only [c₀, c₁]
    rw [mul_div_cancel₀ _ hx_pos.ne', mul_div_cancel₀ _ hx_pos.ne',
      real_inner_comm (b 0) x, real_inner_comm (b 1) x]
    exact hrepr
  let G_lift (x : L₀) : E :=
    if h : x ∈ Ω then Γ_ext ⟨‖x‖, h⟩ (angle_of x) else z₀
  have hGlift_prop : ∀ x ∈ Ω, G_lift x ∈ S_mid ∧ projL (G_lift x) = x := by
    intro x hx
    simp only [G_lift, dite_eq_left hx]
    have h1 := hΓext_lift ⟨‖x‖, hx⟩ (angle_of x)
    exact ⟨h1.1, by rw [h1.2, hpol_angle x hx]⟩
  -- Local agreement of `G_lift` with `s (G_lift x₀)` on a small ball around every `x₀ ∈ Ω`!
  have hGlift_local_sec : ∀ x₀ ∈ Ω,
      ∃ ε' > 0, ball x₀ ε' ⊆ Ω ∧
        ContinuousOn G_lift (ball x₀ ε') ∧
        ∀ y ∈ ball x₀ ε',
          DifferentiableAt ℝ (fun w ↦ ⟪G_lift w - q, ν₀⟫_ℝ) y ∧
          ‖fderiv ℝ (fun w ↦ ⟪G_lift w - q, ν₀⟫_ℝ) y‖ ≤ η / 2 := by
    intro x₀ hx₀
    obtain ⟨_, ε_x, hε_x, hball_Ω, s_sec, hs1, _, _⟩ := heven_full x₀ hx₀
    have hGx₀ : G_lift x₀ ∈ S_mid ∩ projL ⁻¹' {x₀} := hGlift_prop x₀ hx₀
    let ρ_lo : ℝ := (r_min + min r ‖x₀‖) / 2
    let ρ_hi : ℝ := (r_max + max r ‖x₀‖) / 2
    have hρ_lo_gt : r_min < ρ_lo := by
      dsimp only [ρ_lo]; linarith [lt_min hmin_lt_r hx₀.1]
    have hρ_hi_lt : ρ_hi < r_max := by
      dsimp only [ρ_hi]; linarith [max_lt hr_lt_max hx₀.2]
    have hr_in_Icc : r ∈ Icc ρ_lo ρ_hi :=
      ⟨by dsimp only [ρ_lo]; linarith [min_le_left r ‖x₀‖, lt_min hmin_lt_r hx₀.1],
       by dsimp only [ρ_hi]; linarith [le_max_left r ‖x₀‖, max_lt hr_lt_max hx₀.2]⟩
    have hx₀_in_Ioo : ‖x₀‖ ∈ Ioo ρ_lo ρ_hi :=
      ⟨by dsimp only [ρ_lo]; linarith [min_le_right r ‖x₀‖, lt_min hmin_lt_r hx₀.1],
       by dsimp only [ρ_hi]; linarith [le_max_right r ‖x₀‖, max_lt hr_lt_max hx₀.2]⟩
    -- Lift `ρ ↦ pol ρ 0` on `[ρ_lo, ρ_hi]` starting from `z₀` at `r`.
    obtain ⟨Γ_up, hΓu_cont, hΓu_0, hΓu_lift⟩ := path_lifting_exists heven_ex hr_in_Icc.2
      (hpol_cont.comp (Continuous.prodMk (f := fun ρ : ℝ ↦ ρ) (g := fun _ : ℝ ↦ (0 : ℝ))
        continuous_id continuous_const)).continuousOn
      (fun ρ hρ ↦ hpol_mem ρ 0 (hρ_lo_gt.trans_le (hr_in_Icc.1.trans hρ.1)) (hρ.2.trans_lt hρ_hi_lt))
      hz₀_S hz₀_π
    obtain ⟨Γ_dn, hΓd_cont, hΓd_0, hΓd_lift⟩ := path_lifting_exists heven_ex
      (sub_nonneg.mpr hr_in_Icc.1) (γ := fun t ↦ pol (r - t) 0)
      (hpol_cont.comp (Continuous.prodMk (f := fun t : ℝ ↦ r - t) (g := fun _ : ℝ ↦ (0 : ℝ))
        (continuous_const.sub continuous_id) continuous_const)).continuousOn
      (fun t ht ↦ hpol_mem (r - t) 0 (by linarith [ht.2, hρ_lo_gt]) (by linarith [ht.1, hr_lt_max]))
      hz₀_S (by change projL z₀ = pol (r - 0) 0; simpa using hz₀_π)
    let Γ_rad_all (ρ : ℝ) : E := if r ≤ ρ then Γ_up ρ else Γ_dn (r - ρ)
    have hΓra_cont : ContinuousOn Γ_rad_all (Icc ρ_lo ρ_hi) := by
      have hunion : Icc ρ_lo ρ_hi = Icc ρ_lo r ∪ Icc r ρ_hi :=
        (Icc_union_Icc_eq_Icc hr_in_Icc.1 hr_in_Icc.2).symm
      rw [hunion]
      have hleft : ContinuousOn Γ_rad_all (Icc ρ_lo r) := by
        have hsub_dn : MapsTo (fun ρ : ℝ ↦ r - ρ) (Icc ρ_lo r) (Icc 0 (r - ρ_lo)) :=
          fun ρ hρ ↦ ⟨sub_nonneg.mpr hρ.2, by linarith [hρ.1]⟩
        refine (hΓd_cont.comp (continuousOn_const.sub continuousOn_id) hsub_dn).congr fun ρ hρ ↦ ?_
        by_cases hle : r ≤ ρ
        · have heq : ρ = r := le_antisymm hρ.2 hle
          subst heq; simp [Γ_rad_all, hΓu_0, hΓd_0]
        · simp [Γ_rad_all, hle]
      have hright : ContinuousOn Γ_rad_all (Icc r ρ_hi) :=
        hΓu_cont.congr fun ρ hρ ↦ by simp [Γ_rad_all, hρ.1]
      exact hleft.union_of_isClosed hright isClosed_Icc isClosed_Icc
    have hΓra_lift : ∀ ρ ∈ Icc ρ_lo ρ_hi, Γ_rad_all ρ ∈ S_mid ∧ projL (Γ_rad_all ρ) = pol ρ 0 := by
      intro ρ hρ
      by_cases hle : r ≤ ρ
      · simpa only [Γ_rad_all, hle, ↓reduceIte, Function.comp_apply] using hΓu_lift ρ ⟨hle, hρ.2⟩
      · have h1 := hΓd_lift (r - ρ) ⟨by linarith, by linarith [hρ.1]⟩
        simpa only [Γ_rad_all, hle, ↓reduceIte, sub_sub_cancel] using h1
    have hΓra_r : Γ_rad_all r = z₀ := by simp [Γ_rad_all, hΓu_0]
    have hz_rad_eq : ∀ ρ : ↥(Ioo r_min r_max), ρ.1 ∈ Icc ρ_lo ρ_hi → z_rad ρ = Γ_rad_all ρ.1 := by
      intro ρ hρ_Icc
      obtain ⟨Γ_r, hΓr_c, hΓr_0, hΓr_1, hΓr_l⟩ := hrad_wit ρ
      have hsub_s : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) * r + s * ρ.1 ∈ Icc ρ_lo ρ_hi := fun s hs ↦
        ⟨by nlinarith [hr_in_Icc.1, hρ_Icc.1, hs.1, hs.2],
         by nlinarith [hr_in_Icc.2, hρ_Icc.2, hs.1, hs.2]⟩
      have huniq := path_lifting_unique hloc_inj zero_le_one
        (γ := fun s ↦ pol ((1 - s) * r + s * ρ.1) 0)
        hΓr_c
        (hΓra_cont.comp (by fun_prop : Continuous fun s : ℝ ↦ (1 - s) * r + s * ρ.1).continuousOn hsub_s)
        hΓr_l
        (fun s hs ↦ hΓra_lift _ (hsub_s s hs))
        (by rw [hΓr_0]; simp [hΓra_r])
      have h1 := huniq 1 ⟨zero_le_one, le_rfl⟩
      simpa [hΓr_1] using h1
    -- Shrink `ε'` so `ball x₀ ε' ⊆ ball x₀ ε_x`, `‖y‖ ∈ Ioo ρ_lo ρ_hi`, and `ε' < r_min / 2`.
    let ε' : ℝ := min ε_x (min (min (‖x₀‖ - ρ_lo) (ρ_hi - ‖x₀‖)) (r_min / 2))
    have hε'_pos : 0 < ε' := lt_min hε_x (lt_min (lt_min (sub_pos.mpr hx₀_in_Ioo.1)
      (sub_pos.mpr hx₀_in_Ioo.2)) (half_pos hr_min_pos))
    have hε'_le_x : ε' ≤ ε_x := min_le_left _ _
    have hε'_sub_Ω : ball x₀ ε' ⊆ Ω := (ball_subset_ball hε'_le_x).trans hball_Ω
    -- Prove `G_lift y = s_sec (G_lift x₀) y` for every `y ∈ ball x₀ ε'`!
    have hGlift_eq_sec : ∀ y ∈ ball x₀ ε', G_lift y = s_sec (G_lift x₀) y := by
      intro y hy
      have hy_Ω : y ∈ Ω := hε'_sub_Ω hy
      let x_path (s : ℝ) : L₀ := (1 - s) • x₀ + s • y
      have hx_path_cont : Continuous x_path :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      have hx_path_ball : ∀ s ∈ Icc (0 : ℝ) 1, x_path s ∈ ball x₀ ε' := fun s hs ↦
        (convex_ball x₀ ε') (mem_ball_self hε'_pos) hy (sub_nonneg.mpr hs.2) hs.1 (by ring)
      have hx_path_norm : ∀ s ∈ Icc (0 : ℝ) 1, ‖x_path s‖ ∈ Icc ρ_lo ρ_hi := fun s hs ↦ by
        have hd : ‖x_path s - x₀‖ < ε' := by simpa [mem_ball, dist_eq_norm] using hx_path_ball s hs
        have h1 : ε' ≤ ‖x₀‖ - ρ_lo := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
        have h2 : ε' ≤ ρ_hi - ‖x₀‖ := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
        have htri1 := norm_sub_norm_le (x_path s) x₀
        have htri2 := norm_sub_norm_le x₀ (x_path s)
        rw [norm_sub_rev] at htri2
        exact ⟨by linarith, by linarith⟩
      -- Build continuous local angle `φ_path : ℝ → ℝ` along `x_path` starting at `angle_of x₀`!
      let toC (v : L₀) : ℂ := ⟨⟪v, b 0⟫_ℝ, ⟪v, b 1⟫_ℝ⟩
      have htoC_cont : Continuous toC :=
        (Complex.equivRealProdCLM.symm.continuous).comp
          ((continuous_id.inner continuous_const).prodMk (continuous_id.inner continuous_const))
      have htoC_norm : ∀ v : L₀, ‖toC v‖ = ‖v‖ := fun v ↦ by
        have hsq : ‖v‖ ^ 2 = ⟪v, b 0⟫_ℝ ^ 2 + ⟪v, b 1⟫_ℝ ^ 2 := by
          have hsum := b.sum_sq_inner_right v
          simpa [Fin.sum_univ_two, real_inner_comm] using hsum.symm
        have hsqC : ‖toC v‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          change ⟪v, b 0⟫_ℝ * ⟪v, b 0⟫_ℝ + ⟪v, b 1⟫_ℝ * ⟪v, b 1⟫_ℝ = ‖v‖ ^ 2
          linarith
        nlinarith [norm_nonneg (toC v), norm_nonneg v]
      have htoC_x0_ne : toC x₀ ≠ 0 := by
        intro h0
        have := htoC_norm x₀
        rw [h0, norm_zero] at this
        linarith [hr_min_pos.trans hx₀.1]
      have hre_pos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < (toC (x_path s) / toC x₀).re := by
        intro s hs
        have hd : ‖toC (x_path s) - toC x₀‖ < ‖toC x₀‖ := by
          have hsub : toC (x_path s) - toC x₀ = toC (x_path s - x₀) := by
            apply Complex.ext <;> simp [toC, inner_sub_left]
          rw [hsub, htoC_norm, htoC_norm]
          have h1 : ‖x_path s - x₀‖ < ε' := by simpa [mem_ball, dist_eq_norm] using hx_path_ball s hs
          have h2 : ε' ≤ r_min / 2 := (min_le_right _ _).trans (min_le_right _ _)
          linarith [hx₀.1]
        have hdiv : ‖toC (x_path s) / toC x₀ - 1‖ < 1 := by
          rw [div_sub_one htoC_x0_ne, norm_div]
          exact (div_lt_one (norm_pos_iff.mpr htoC_x0_ne)).mpr hd
        have hre_le : |(toC (x_path s) / toC x₀ - 1).re| < 1 :=
          (Complex.abs_re_le_norm _).trans_lt hdiv
        simp only [Complex.sub_re, Complex.one_re] at hre_le
        linarith [(abs_lt.mp hre_le).1]
      let φ_path (s : ℝ) : ℝ := angle_of x₀ + Complex.arg (toC (x_path s) / toC x₀)
      have hφ_cont : ContinuousOn φ_path (Icc 0 1) := by
        intro s hs
        have hcont_div : ContinuousAt (fun u ↦ toC (x_path u) / toC x₀) s :=
          ((htoC_cont.comp hx_path_cont).div_const (toC x₀)).continuousAt
        have harg_at : ContinuousAt Complex.arg (toC (x_path s) / toC x₀) :=
          Complex.continuousAt_arg (Or.inl (hre_pos s hs))
        have hcomp_arg : ContinuousAt (fun u ↦ Complex.arg (toC (x_path u) / toC x₀)) s :=
          ContinuousAt.comp (g := Complex.arg) (f := fun u ↦ toC (x_path u) / toC x₀) harg_at hcont_div
        exact (continuousAt_const.add hcomp_arg).continuousWithinAt
      have hb00 : ⟪b 0, b 0⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, b.orthonormal.1 0, one_pow]
      have hb11 : ⟪b 1, b 1⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, b.orthonormal.1 1, one_pow]
      have hb01 : ⟪b 0, b 1⟫_ℝ = 0 := b.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)
      have hb10 : ⟪b 1, b 0⟫_ℝ = 0 := b.orthonormal.2 (by decide : (1 : Fin 2) ≠ 0)
      have hpol_φ : ∀ s ∈ Icc (0 : ℝ) 1, pol ‖x_path s‖ (φ_path s) = x_path s := by
        intro s hs
        have hxs_Ω : x_path s ∈ Ω := hε'_sub_Ω (hx_path_ball s hs)
        have hxs_pos : 0 < ‖x_path s‖ := hr_min_pos.trans hxs_Ω.1
        have htoC_xs_ne : toC (x_path s) ≠ 0 := fun h0 ↦ by
          have := htoC_norm (x_path s); rw [h0, norm_zero] at this; linarith
        -- Compute `toC (pol ‖x_path s‖ (φ_path s)) = ‖x_path s‖ * exp(φ_path s * I) = toC (x_path s)`!
        have hexp_x0 : (‖x₀‖ : ℂ) * Complex.exp ((angle_of x₀ : ℂ) * Complex.I) = toC x₀ := by
          have h1 := hpol_angle x₀ hx₀
          have h2 : toC (pol ‖x₀‖ (angle_of x₀)) = toC x₀ := congrArg toC h1
          rw [← h2]
          apply Complex.ext
          · simp only [toC, pol, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re,
              Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im,
              inner_add_left, real_inner_smul_left, hb00, hb10]
            ring
          · simp only [toC, pol, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im,
              Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im,
              inner_add_left, real_inner_smul_left, hb11, hb01]
            ring
        have hexp_div : (‖toC (x_path s) / toC x₀‖ : ℂ) *
            Complex.exp ((Complex.arg (toC (x_path s) / toC x₀) : ℂ) * Complex.I) =
            toC (x_path s) / toC x₀ := Complex.norm_mul_exp_arg_mul_I _
        have hexp_xs : (‖x_path s‖ : ℂ) * Complex.exp ((φ_path s : ℂ) * Complex.I) = toC (x_path s) := by
          dsimp only [φ_path]
          push_cast
          rw [add_mul, Complex.exp_add]
          have hnorm_div : ‖toC (x_path s) / toC x₀‖ = ‖x_path s‖ / ‖x₀‖ := by
            rw [norm_div, htoC_norm, htoC_norm]
          rw [hnorm_div] at hexp_div
          have hmul := congrArg (· * toC x₀) hexp_div
          rw [div_mul_cancel₀ _ htoC_x0_ne] at hmul
          have hx0_ne_c : (‖x₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr_min_pos.trans hx₀.1).ne'
          calc (‖x_path s‖ : ℂ) * (Complex.exp ((angle_of x₀ : ℂ) * Complex.I) *
                Complex.exp ((Complex.arg (toC (x_path s) / toC x₀) : ℂ) * Complex.I))
              = (‖x_path s‖ : ℂ) / (‖x₀‖ : ℂ) *
                  Complex.exp ((Complex.arg (toC (x_path s) / toC x₀) : ℂ) * Complex.I) *
                  ((‖x₀‖ : ℂ) * Complex.exp ((angle_of x₀ : ℂ) * Complex.I)) := by
                field_simp [hx0_ne_c]
            _ = (‖x_path s‖ : ℂ) / (‖x₀‖ : ℂ) *
                  Complex.exp ((Complex.arg (toC (x_path s) / toC x₀) : ℂ) * Complex.I) * toC x₀ := by
                rw [hexp_x0]
            _ = toC (x_path s) := by simpa [Complex.ofReal_div] using hmul
        -- `toC` is injective on `L₀`, so comparing `toC` finishes!
        have htoC_pol : toC (pol ‖x_path s‖ (φ_path s)) = toC (x_path s) := by
          rw [← hexp_xs]
          apply Complex.ext
          · simp only [toC, pol, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re,
              Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im,
              inner_add_left, real_inner_smul_left, hb00, hb10]
            ring
          · simp only [toC, pol, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im,
              Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im,
              inner_add_left, real_inner_smul_left, hb11, hb01]
            ring
        have h0 : ⟪pol ‖x_path s‖ (φ_path s), b 0⟫_ℝ = ⟪x_path s, b 0⟫_ℝ :=
          congrArg Complex.re htoC_pol
        have h1 : ⟪pol ‖x_path s‖ (φ_path s), b 1⟫_ℝ = ⟪x_path s, b 1⟫_ℝ :=
          congrArg Complex.im htoC_pol
        have hr1 := b.sum_repr' (pol ‖x_path s‖ (φ_path s))
        have hr2 := b.sum_repr' (x_path s)
        rw [Fin.sum_univ_two, real_inner_comm _ (b 0), real_inner_comm _ (b 1), h0, h1] at hr1
        rw [Fin.sum_univ_two, real_inner_comm _ (b 0), real_inner_comm _ (b 1)] at hr2
        exact hr1.symm.trans hr2
      -- Homotopy `H_xy (s, t) := pol ‖x_path s‖ (t * φ_path s)` on `Icc 0 1 ×ˢ Icc 0 1`!
      let H_xy (p : ℝ × ℝ) : L₀ := pol ‖x_path p.1‖ (p.2 * φ_path p.1)
      have hHxy_cont : ContinuousOn H_xy (Icc 0 1 ×ˢ Icc 0 1) := by
        have hpair_cont : ContinuousOn (fun p : ℝ × ℝ ↦ (‖x_path p.1‖, p.2 * φ_path p.1))
            (Icc 0 1 ×ˢ Icc 0 1) :=
          ((hx_path_cont.comp continuous_fst).norm.continuousOn).prodMk
            (continuousOn_snd.mul (hφ_cont.comp continuousOn_fst fun p hp ↦ hp.1))
        exact hpol_cont.comp_continuousOn hpair_cont
      have hHxy_mem : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, H_xy p ∈ Ω := fun p hp ↦
        hpol_mem _ _ (hρ_lo_gt.trans_le (hx_path_norm p.1 hp.1).1)
          ((hx_path_norm p.1 hp.1).2.trans_lt hρ_hi_lt)
      let Γ_xy (s t : ℝ) : E :=
        if h : s ∈ Icc (0 : ℝ) 1 then
          Γ_ext ⟨‖x_path s‖, hε'_sub_Ω (hx_path_ball s h)⟩ (t * φ_path s)
        else z₀
      have hcont_xy : ContinuousOn (fun s ↦ Γ_xy s 1) (Icc 0 1) :=
        continuousOn_homotopy_lift_endpoint hloc_inj heven_hom zero_le_one zero_le_one
          hHxy_cont hHxy_mem
          (Γ_init := fun s ↦ Γ_rad_all ‖x_path s‖)
          (hΓra_cont.comp (hx_path_cont.norm).continuousOn hx_path_norm)
          (fun s hs ↦ by
            have h1 := hΓra_lift ‖x_path s‖ (hx_path_norm s hs)
            simpa only [H_xy, zero_mul] using h1)
          (fun s hs ↦ by
            simp only [Γ_xy, dite_eq_left hs]
            exact ((hΓext_cont _).comp (continuous_id.mul continuous_const)).continuousOn)
          (fun s hs ↦ by
            simp only [Γ_xy, dite_eq_left hs, zero_mul, Γ_ext]
            rw [hwrap2_id 0 ⟨le_rfl, h2pi_pos⟩, hΓrc_0, hz_rad_eq _ (hx_path_norm s hs)])
          (fun s hs t _ ↦ by
            simp only [Γ_xy, dite_eq_left hs]
            exact hΓext_lift _ (t * φ_path s))
      -- Compare `s ↦ Γ_xy s 1` and `s ↦ s_sec (G_lift x₀) (x_path s)` on `Icc 0 1`!
      have hinit_xy : Γ_xy 0 1 = s_sec (G_lift x₀) (x_path 0) := by
        have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
        have hx0_eq : x_path 0 = x₀ := by simp [x_path]
        have hφ0_eq : φ_path 0 = angle_of x₀ := by
          dsimp only [φ_path]; rw [hx0_eq, div_self htoC_x0_ne, Complex.arg_one, add_zero]
        simp only [Γ_xy, dite_eq_left h0_mem, one_mul, hφ0_eq, hx0_eq, (hs1 (G_lift x₀) hGx₀).1]
        simp only [G_lift, dite_eq_left hx₀]
      have huniq_xy := path_lifting_unique hloc_inj zero_le_one (γ := x_path)
        (Γ₁ := fun s ↦ Γ_xy s 1) (Γ₂ := fun s ↦ s_sec (G_lift x₀) (x_path s))
        hcont_xy
        ((hs1 (G_lift x₀) hGx₀).2.1.comp hx_path_cont.continuousOn
          (fun s hs ↦ ball_subset_ball hε'_le_x (hx_path_ball s hs)))
        (fun s hs ↦ by
          simp only [Γ_xy, dite_eq_left hs, one_mul]
          have h1 := hΓext_lift ⟨‖x_path s‖, hε'_sub_Ω (hx_path_ball s hs)⟩ (φ_path s)
          refine ⟨h1.1, ?_⟩
          change projL (Γ_ext ⟨‖x_path s‖, hε'_sub_Ω (hx_path_ball s hs)⟩ (φ_path s)) = x_path s
          rw [h1.2, hpol_φ s hs])
        (fun s hs ↦ (hs1 (G_lift x₀) hGx₀).2.2.1 (x_path s)
          (ball_subset_ball hε'_le_x (hx_path_ball s hs)))
        hinit_xy
      have hat1 := huniq_xy 1 ⟨zero_le_one, le_rfl⟩
      have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      have hx1_eq : x_path 1 = y := by simp [x_path]
      simp only [Γ_xy, dite_eq_left h1_mem, one_mul, hx1_eq] at hat1
      -- Show `φ_path 1` differs from `angle_of y` by an integer multiple of `2π`, so `Γ_ext` agrees!
      have hpol_eq_y : pol ‖y‖ (φ_path 1) = pol ‖y‖ (angle_of y) := by
        rw [← hx1_eq, hpol_φ 1 h1_mem, hx1_eq, hpol_angle y hy_Ω]
      have hy_pos : 0 < ‖y‖ := hr_min_pos.trans hy_Ω.1
      have hunit_y := smul_right_injective L₀ hy_pos.ne' hpol_eq_y
      have hcos_y : Real.cos (φ_path 1) = Real.cos (angle_of y) := by
        have := congrArg (fun v : L₀ ↦ ⟪v, b 0⟫_ℝ) hunit_y
        simp only [inner_add_left, real_inner_smul_left, hb00, hb10, mul_one, mul_zero, add_zero] at this
        exact this
      have hsin_y : Real.sin (φ_path 1) = Real.sin (angle_of y) := by
        have := congrArg (fun v : L₀ ↦ ⟪v, b 1⟫_ℝ) hunit_y
        simp only [inner_add_left, real_inner_smul_left, hb11, hb01, mul_one, mul_zero, zero_add] at this
        exact this
      have hexp_y : Complex.exp ((φ_path 1 : ℂ) * Complex.I) =
          Complex.exp ((angle_of y : ℂ) * Complex.I) := by
        rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos_y, hsin_y]
      obtain ⟨k_int, hk_eq⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_y
      have hφ1_eq : φ_path 1 = angle_of y + (k_int : ℝ) * (2 * Real.pi) := by
        have h1 := congrArg (fun z : ℂ ↦ (z / Complex.I).re) hk_eq
        have hL : ((φ_path 1 : ℂ) * Complex.I / Complex.I).re = φ_path 1 := by
          rw [mul_div_cancel_right₀ _ Complex.I_ne_zero, Complex.ofReal_re]
        have hR : (((angle_of y : ℂ) * Complex.I + ↑k_int * (2 * ↑Real.pi * Complex.I)) / Complex.I).re =
            angle_of y + (k_int : ℝ) * (2 * Real.pi) := by
          have heqC : ((angle_of y : ℂ) * Complex.I + ↑k_int * (2 * ↑Real.pi * Complex.I)) / Complex.I =
              ((angle_of y + (k_int : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
            push_cast; field_simp [Complex.I_ne_zero]
          rw [heqC, Complex.ofReal_re]
        rwa [hL, hR] at h1
      rw [← hat1]
      simp only [G_lift, dite_eq_left hy_Ω]
      rw [hφ1_eq, hΓext_per]
    refine ⟨ε', hε'_pos, hε'_sub_Ω,
      ((hs1 (G_lift x₀) hGx₀).2.1.mono (ball_subset_ball hε'_le_x)).congr hGlift_eq_sec, fun y hy ↦ ?_⟩
    have hev : (fun w ↦ ⟪G_lift w - q, ν₀⟫_ℝ) =ᶠ[𝓝 y] fun w ↦ ⟪s_sec (G_lift x₀) w - q, ν₀⟫_ℝ := by
      filter_upwards [isOpen_ball.mem_nhds hy] with w hw
      rw [hGlift_eq_sec w hw]
    have hdiff_y := (hs1 (G_lift x₀) hGx₀).2.2.2 y (ball_subset_ball hε'_le_x hy)
    exact ⟨hdiff_y.1.congr_of_eventuallyEq hev, by rw [hev.fderiv_eq]; exact hdiff_y.2⟩
  -- Step 4: `G_lift '' Ω` is nonempty, open, and closed in connected `S_mid`, so `G_lift '' Ω = S_mid`!
  have hGlift_surj : ∀ z ∈ S_mid, G_lift (projL z) = z := by
    have hGlift_cont_Ω : ContinuousOn G_lift Ω := fun x₀ hx₀ ↦ by
      obtain ⟨ε', hε', _, hc, _⟩ := hGlift_local_sec x₀ hx₀
      exact (hc.continuousAt (Metric.ball_mem_nhds x₀ hε')).continuousWithinAt
    let R_img : Set ↥S_mid := {w | G_lift (projL w.1) = w.1}
    have hR_ne : R_img.Nonempty := ⟨⟨G_lift (pol r 0), (hGlift_prop _ hx_base_mem).1⟩, by
      change G_lift (projL (G_lift (pol r 0))) = G_lift (pol r 0)
      rw [(hGlift_prop _ hx_base_mem).2]⟩
    have hR_closed : IsClosed R_img := by
      have hπ_sub_Ω : ∀ w : ↥S_mid, projL w.1 ∈ Ω := fun w ↦ by
        obtain ⟨ε_w, _, _, hε_w, _, hΩ_w, _, _, _, _⟩ := hloc w.1 w.2
        exact hΩ_w (mem_ball_self hε_w)
      have hc1 : Continuous (fun w : ↥S_mid ↦ G_lift (projL w.1)) :=
        hGlift_cont_Ω.comp_continuous (hπ_cont.comp continuous_subtype_val) hπ_sub_Ω
      exact isClosed_eq hc1 continuous_subtype_val
    have hR_open : IsOpen R_img := by
      rw [isOpen_iff_mem_nhds]
      intro w hw
      obtain ⟨δ, hδ, hinj⟩ := hloc_inj w.1 w.2
      have hπ_sub_Ω : ∀ u : ↥S_mid, projL u.1 ∈ Ω := fun u ↦ by
        obtain ⟨ε_u, _, _, hε_u, _, hΩ_u, _, _, _, _⟩ := hloc u.1 u.2
        exact hΩ_u (mem_ball_self hε_u)
      have hc1 : Continuous (fun u : ↥S_mid ↦ G_lift (projL u.1)) :=
        hGlift_cont_Ω.comp_continuous (hπ_cont.comp continuous_subtype_val) hπ_sub_Ω
      have h1 : (fun u : ↥S_mid ↦ G_lift (projL u.1)) ⁻¹' ball w.1 δ ∈ 𝓝 w :=
        hc1.continuousAt.preimage_mem_nhds (by rw [hw]; exact Metric.ball_mem_nhds w.1 hδ)
      have h2 : (fun u : ↥S_mid ↦ u.1) ⁻¹' ball w.1 δ ∈ 𝓝 w :=
        continuous_subtype_val.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds w.1 hδ)
      filter_upwards [h1, h2] with u hu1 hu2
      have hGu := hGlift_prop (projL u.1) (hπ_sub_Ω u)
      exact hinj ⟨hGu.1, hu1⟩ ⟨u.2, hu2⟩ hGu.2
    have hconn_sub : ConnectedSpace ↥S_mid := isConnected_iff_connectedSpace.mp hS_mid_conn
    have hR_eq : R_img = univ := IsClopen.eq_univ ⟨hR_closed, hR_open⟩ hR_ne
    intro z hz
    have : (⟨z, hz⟩ : ↥S_mid) ∈ R_img := hR_eq ▸ trivial
    exact this
  -- Step 5: MVT on convex segments inside `Ω` + triangle inequality if segment hits `closedBall 0 r_min`!
  let u_glob (x : L₀) : ℝ := ⟪G_lift x - q, ν₀⟫_ℝ
  have hu_glob_eq : ∀ z ∈ S_mid, u_glob (projL z) = ⟪z - q, ν₀⟫_ℝ := fun z hz ↦ by
    dsimp only [u_glob]; rw [hGlift_surj z hz]
  intro z₁ hz₁ z₂ hz₂
  have hsub_inner : ⟪z₁ - z₂, ν₀⟫_ℝ = u_glob (projL z₁) - u_glob (projL z₂) := by
    rw [hu_glob_eq z₁ (hS_sub hz₁), hu_glob_eq z₂ (hS_sub hz₂), ← inner_sub_left]
    congr 1; abel
  have hproj_norm : ‖L₀.starProjection (z₁ - z₂)‖ = ‖projL z₁ - projL z₂‖ := by
    change ‖L₀.starProjection (z₁ - z₂)‖ = ‖((projL z₁ - projL z₂ : L₀) : E)‖
    congr 1
    have h1 : (z₁ - q) - (z₂ - q) = z₁ - z₂ := by abel
    change L₀.starProjection (z₁ - z₂) = L₀.starProjection (z₁ - q) - L₀.starProjection (z₂ - q)
    rw [← map_sub, h1]
  rw [hsub_inner, hproj_norm]
  by_cases hseg : segment ℝ (projL z₁) (projL z₂) ⊆ Ω
  · -- Case 1: The straight line segment stays in `Ω`, where `‖fderiv ℝ u_glob x‖ ≤ η / 2`.
    have hdiff_seg : ∀ x ∈ segment ℝ (projL z₁) (projL z₂),
        DifferentiableAt ℝ u_glob x ∧ ‖fderiv ℝ u_glob x‖ ≤ η / 2 := by
      intro x hx
      obtain ⟨ε', hε', _, _, hdiff⟩ := hGlift_local_sec x (hseg hx)
      exact hdiff x (mem_ball_self hε')
    have hmvt := (convex_segment (projL z₁) (projL z₂)).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx ↦ (hdiff_seg x hx).1)
      (fun x hx ↦ (hdiff_seg x hx).2)
      (right_mem_segment ℝ (projL z₁) (projL z₂)) (left_mem_segment ℝ (projL z₁) (projL z₂))
    rw [Real.norm_eq_abs] at hmvt
    have hle : (η / 2) * ‖projL z₁ - projL z₂‖ ≤ η * ‖projL z₁ - projL z₂‖ :=
      mul_le_mul_of_nonneg_right (by linarith [hη.1]) (norm_nonneg _)
    exact hmvt.trans hle
  · -- Case 2: The segment exits `Ω`; since `ball 0 r_max` is convex, it must hit `closedBall 0 r_min`!
    rw [Set.not_subset] at hseg
    obtain ⟨w, hw_seg, hw_not⟩ := hseg
    rw [segment_eq_image] at hw_seg
    obtain ⟨t, ht, rfl⟩ := hw_seg
    have hnorm_lt_max : ‖(1 - t) • projL z₁ + t • projL z₂‖ < r_max := by
      have h1 : ‖projL z₁‖ < r := (hS_proj z₁ hz₁).2
      have h2 : ‖projL z₂‖ < r := (hS_proj z₂ hz₂).2
      calc ‖(1 - t) • projL z₁ + t • projL z₂‖
          ≤ ‖(1 - t) • projL z₁‖ + ‖t • projL z₂‖ := norm_add_le _ _
        _ = (1 - t) * ‖projL z₁‖ + t * ‖projL z₂‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
              Real.norm_of_nonneg ht.1]
        _ < (1 - t) * r + t * r := by
            by_cases ht0 : t = 0
            · subst ht0; simpa using h1
            · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_pos.mpr h1).le,
                mul_pos (lt_of_le_of_ne ht.1 (Ne.symm ht0)) (sub_pos.mpr h2)]
        _ = r := by ring
        _ < r_max := hr_lt_max
    have hnorm_le_min : ‖(1 - t) • projL z₁ + t • projL z₂‖ ≤ r_min := by
      by_contra hgt
      push Not at hgt
      exact hw_not ⟨hgt, hnorm_lt_max⟩
    have hdiff_lb : (β / 8) * r ≤ ‖projL z₁ - projL z₂‖ := by
      have hsub_eq : projL z₁ - ((1 - t) • projL z₁ + t • projL z₂) = t • (projL z₁ - projL z₂) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      have htri := norm_sub_norm_le (projL z₁) ((1 - t) • projL z₁ + t • projL z₂)
      rw [hsub_eq, norm_smul, Real.norm_of_nonneg ht.1] at htri
      have hle_1 : t * ‖projL z₁ - projL z₂‖ ≤ ‖projL z₁ - projL z₂‖ :=
        mul_le_of_le_one_left (norm_nonneg _) ht.2
      have h1 : (7 * β / 8) * r < ‖projL z₁‖ := (hS_proj z₁ hz₁).1
      dsimp only [r_min] at hnorm_le_min
      linarith
    have hht1 : |u_glob (projL z₁)| ≤ (η * β / 16) * r := by
      rw [hu_glob_eq z₁ (hS_sub hz₁)]; exact hS_ht z₁ hz₁
    have hht2 : |u_glob (projL z₂)| ≤ (η * β / 16) * r := by
      rw [hu_glob_eq z₂ (hS_sub hz₂)]; exact hS_ht z₂ hz₂
    calc |u_glob (projL z₁) - u_glob (projL z₂)|
        ≤ |u_glob (projL z₁)| + |u_glob (projL z₂)| := abs_sub _ _
      _ ≤ (η * β / 16) * r + (η * β / 16) * r := add_le_add hht1 hht2
      _ = η * ((β / 8) * r) := by ring
      _ ≤ η * ‖projL z₁ - projL z₂‖ := mul_le_mul_of_nonneg_left hdiff_lb hη.1.le

end PlanarAnnulusCovering

/-! ## Section 4: Puncture-Filling Approaching Components & Theorem 2 Closure -/

section PunctureFillingClosure

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

omit [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M] [Nonempty M] in
/-- Helper: given an `UnconditionalShrinkerAtlasData D`, `q ∈ Q`, and the Theorem 1
puncture-filling data `(φ, c, r_end)` with `hReg_all` on `spt ‖W‖ \ Q`, the image
`I_i := (D.atlas.immersion ∘ φ i) '' {z : 𝔻* | ‖(z : ℂ)‖ < r₀ / r_end i}` of a single
punctured-disc end is BOTH open and closed in `spt ‖W‖ ∩ (ball q r₀ \ {q})`. -/
private theorem end_image_clopen_in_punctured
    {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (hW_nu : surfaceVarifoldMass W = ν (-1))
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (hReg_all : ∀ p ∈ (surfaceVarifoldMass W).support \ Q,
      IsMultiplicitySmoothEmbeddedShrinkerAt W θ p ∧ IsSmoothEmbeddedShrinkerAt W p)
    {q : E} {r₀ : ℝ} (_hr₀_pos : 0 < r₀) (_hiso : ball q r₀ ∩ Q ⊆ {q})
    {φ_i : 𝔻* → D.atlas.manifold} (hφ_emb : IsOpenEmbedding φ_i)
    {r_end : ℝ} (hr_end_pos : 0 < r_end) (hr₀_lt : r₀ < r_end)
    (hφ_rad : ∀ z : 𝔻*, ‖D.atlas.immersion (φ_i z) - q‖ = r_end * ‖(z : ℂ)‖) :
    let I_i : Set E := (D.atlas.immersion ∘ φ_i) '' {z : 𝔻* | ‖(z : ℂ)‖ < r₀ / r_end}
    (∀ p ∈ I_i, ∃ U_p : Set E, IsOpen U_p ∧ p ∈ U_p ∧ (surfaceVarifoldMass W).support ∩ U_p ⊆ I_i) ∧
    (closure I_i ∩ (ball q r₀ \ {q}) ⊆ I_i) := by
  intro I_i
  have hsupp_eq : (surfaceVarifoldMass W).support = (ν (-1)).support := by rw [hW_nu]
  have hcont_imm : Continuous D.atlas.immersion := D.atlas.continuous_immersion
  constructor
  · -- Openness in `spt ‖W‖`: 2D Inverse Function Theorem on `proj₁ ∘ D.atlas.G j : Plane → Plane`.
    rintro p ⟨z₀, hz₀_lt, rfl⟩
    let y₀ : D.atlas.manifold := φ_i z₀
    have hp_range : D.atlas.immersion y₀ ∈ (ν (-1)).support \ Q := by
      rw [← D.range_eq]; exact ⟨y₀, rfl⟩
    have hp_reg : D.atlas.immersion y₀ ∈ (surfaceVarifoldMass W).support \ Q := by
      rwa [hsupp_eq]
    obtain ⟨_, U₀, V_p, _, hU₀_open, hp_U₀, hsupp_U₀, _, _, hgr_p⟩ := (hReg_all _ hp_reg).1
    obtain ⟨U₁, proj₁, V₁, G₁, _, hchart₁, hp_ch₁, hU₁_sub, _, _, _, _, _, _, _, _⟩ := hgr_p
    -- Obtain a chart `j` of `D.atlas` around `y₀`.
    obtain ⟨⟨j, a₀⟩, hι_a₀⟩ := Quotient.exists_rep y₀
    have hι_a₀' : D.atlas.ιMap j a₀ = y₀ := hι_a₀
    have hG_eq : ∀ a : ↥(D.atlas.V j), D.atlas.immersion (D.atlas.ιMap j a) = D.atlas.G j a.1 :=
      fun _ ↦ rfl
    have hG_a₀ : D.atlas.G j a₀.1 = D.atlas.immersion y₀ := by rw [← hι_a₀', hG_eq]
    let ψ : Plane → Plane := proj₁ ∘ D.atlas.G j
    have hG_cd : ContDiffAt ℝ 1 (D.atlas.G j) a₀.1 :=
      (D.atlas.chart j).2.2.2.2.contDiffAt ((D.atlas.chart j).2.1.mem_nhds a₀.2)
    have hG_fd : HasFDerivAt (D.atlas.G j) (fderiv ℝ (D.atlas.G j) a₀.1) a₀.1 :=
      hG_cd.differentiableAt (by norm_num) |>.hasFDerivAt
    have hψ_fderiv : HasStrictFDerivAt ψ (proj₁.comp (fderiv ℝ (D.atlas.G j) a₀.1)) a₀.1 :=
      proj₁.hasStrictFDerivAt.comp a₀.1 (hG_cd.hasStrictFDerivAt hG_fd (by norm_num))
    -- `G₁ ∘ ψ = D.atlas.G j` near `a₀.1` because `D.atlas.G j '' V j ⊆ spt ‖W‖`!
    have hG_sub_W : ∀ a ∈ D.atlas.V j, D.atlas.G j a ∈ (surfaceVarifoldMass W).support := by
      intro a ha
      have h1 : D.atlas.G j a ∈ range D.atlas.immersion :=
        ⟨D.atlas.ιMap j ⟨a, ha⟩, hG_eq ⟨a, ha⟩⟩
      rw [D.range_eq, ← hsupp_eq] at h1
      exact h1.1
    have hW_a_nhds : D.atlas.V j ∩ D.atlas.G j ⁻¹' U₁ ∈ 𝓝 a₀.1 :=
      Filter.inter_mem ((D.atlas.chart j).2.1.mem_nhds a₀.2)
        (hG_cd.continuousAt.preimage_mem_nhds (by rw [hG_a₀]; exact hchart₁.1.mem_nhds hp_ch₁.2))
    have hG1_comp : (fun a ↦ G₁ (ψ a)) =ᶠ[𝓝 a₀.1] D.atlas.G j := by
      filter_upwards [hW_a_nhds] with a ⟨haV, haU₁⟩
      have hGa_Vp : D.atlas.G j a ∈ (surfaceVarifoldMass V_p).support ∩ U₁ := by
        have h1 : D.atlas.G j a ∈ (surfaceVarifoldMass W).support ∩ U₀ := ⟨hG_sub_W a haV, hU₁_sub haU₁⟩
        rw [hsupp_U₀] at h1
        exact ⟨h1.1, haU₁⟩
      exact (hchart₁.regular.1 _ hGa_Vp).2
    have hG1_cd : ContDiffAt ℝ 1 G₁ (ψ a₀.1) := by
      have hψ_a₀_V₁ : ψ a₀.1 ∈ V₁ := by
        change proj₁ (D.atlas.G j a₀.1) ∈ V₁
        rw [hG_a₀]; exact (hchart₁.regular.1 _ hp_ch₁).1
      exact hchart₁.2.2.2.2.contDiffAt (hchart₁.2.1.mem_nhds hψ_a₀_V₁)
    have hchain : (fderiv ℝ G₁ (ψ a₀.1)).comp (proj₁.comp (fderiv ℝ (D.atlas.G j) a₀.1)) =
        fderiv ℝ (D.atlas.G j) a₀.1 := by
      have h1 : HasFDerivAt (fun a ↦ G₁ (ψ a))
          ((fderiv ℝ G₁ (ψ a₀.1)).comp (proj₁.comp (fderiv ℝ (D.atlas.G j) a₀.1))) a₀.1 :=
        (hG1_cd.differentiableAt (by norm_num)).hasFDerivAt.comp a₀.1 hψ_fderiv.hasFDerivAt
      have h2 : HasFDerivAt (fun a ↦ G₁ (ψ a)) (fderiv ℝ (D.atlas.G j) a₀.1) a₀.1 :=
        hG_fd.congr_of_eventuallyEq hG1_comp
      exact h1.unique h2
    have hinj_dψ : Injective (proj₁.comp (fderiv ℝ (D.atlas.G j) a₀.1)) := by
      intro v₁ v₂ heq
      have h1 : fderiv ℝ (D.atlas.G j) a₀.1 v₁ = fderiv ℝ (D.atlas.G j) a₀.1 v₂ := by
        have := congrArg (fderiv ℝ G₁ (ψ a₀.1)) heq
        simpa only [← ContinuousLinearMap.comp_apply, hchain] using this
      exact ((D.atlas.chart j).regular.2.2 a₀.1 a₀.2).2.2.1 h1
    let e_lin : Plane ≃ₗ[ℝ] Plane :=
      LinearEquiv.ofBijective (proj₁.comp (fderiv ℝ (D.atlas.G j) a₀.1)).toLinearMap
        ⟨hinj_dψ, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj_dψ⟩
    let e_clm : Plane ≃L[ℝ] Plane := e_lin.toContinuousLinearEquiv
    have hstrict : HasStrictFDerivAt ψ (e_clm : Plane →L[ℝ] Plane) a₀.1 := hψ_fderiv
    let e_loc := hstrict.toOpenPartialHomeomorph ψ
    -- Open neighborhood `O_end` of `y₀` in `D.atlas.manifold` mapped into `I_i`.
    let O_disc : Set 𝔻* := {z : 𝔻* | ‖(z : ℂ)‖ < r₀ / r_end}
    have hO_disc_open : IsOpen O_disc :=
      isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
    have hO_end_open : IsOpen (φ_i '' O_disc) := hφ_emb.isOpenMap O_disc hO_disc_open
    have hy₀_in_end : y₀ ∈ φ_i '' O_disc := ⟨z₀, hz₀_lt, rfl⟩
    have hι_cont : Continuous (D.atlas.ιMap j) := D.atlas.ιMap_continuous j
    have hpre_end_open : IsOpen (D.atlas.ιMap j ⁻¹' (φ_i '' O_disc)) :=
      hO_end_open.preimage hι_cont
    obtain ⟨O_plane, hO_plane_open, hO_plane_eq⟩ := isOpen_induced_iff.mp hpre_end_open
    have ha₀_O_plane : a₀.1 ∈ O_plane := by
      have : a₀ ∈ Subtype.val ⁻¹' O_plane := by
        rw [hO_plane_eq]
        change D.atlas.ιMap j a₀ ∈ φ_i '' O_disc
        rwa [hι_a₀']
      exact this
    obtain ⟨ρ_a, hρ_a_pos, hρ_a_sub⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (e_loc.open_source.mem_nhds hstrict.mem_toOpenPartialHomeomorph_source)
        (Filter.inter_mem hW_a_nhds (hO_plane_open.mem_nhds ha₀_O_plane)))
    let B_a : Set Plane := ball a₀.1 ρ_a
    have hBa_sub_src : B_a ⊆ e_loc.source := fun a ha ↦ (hρ_a_sub ha).1
    have hψBa_open : IsOpen (e_loc '' B_a) := e_loc.isOpen_image_of_subset_source isOpen_ball hBa_sub_src
    let U_p : Set E := U₁ ∩ proj₁ ⁻¹' (e_loc '' B_a)
    have hUp_open : IsOpen U_p := hchart₁.1.inter (hψBa_open.preimage proj₁.continuous)
    have hp_Up : D.atlas.immersion y₀ ∈ U_p := by
      refine ⟨hp_ch₁.2, a₀.1, mem_ball_self hρ_a_pos, ?_⟩
      change ψ a₀.1 = proj₁ (D.atlas.immersion y₀)
      simp [ψ, hG_a₀]
    refine ⟨U_p, hUp_open, hp_Up, fun x ⟨hxW, hxU₁, hx_img⟩ ↦ ?_⟩
    obtain ⟨a, ha_B, ha_eq⟩ := hx_img
    have ha_V : a ∈ D.atlas.V j := (hρ_a_sub ha_B).2.1.1
    have ha_U₁ : D.atlas.G j a ∈ U₁ := (hρ_a_sub ha_B).2.1.2
    have ha_O : a ∈ O_plane := (hρ_a_sub ha_B).2.2
    have hx_Vp : x ∈ (surfaceVarifoldMass V_p).support ∩ U₁ := by
      have h1 : x ∈ (surfaceVarifoldMass W).support ∩ U₀ := ⟨hxW, hU₁_sub hxU₁⟩
      rw [hsupp_U₀] at h1; exact ⟨h1.1, hxU₁⟩
    have hGa_Vp : D.atlas.G j a ∈ (surfaceVarifoldMass V_p).support ∩ U₁ := by
      have h1 : D.atlas.G j a ∈ (surfaceVarifoldMass W).support ∩ U₀ := ⟨hG_sub_W a ha_V, hU₁_sub ha_U₁⟩
      rw [hsupp_U₀] at h1; exact ⟨h1.1, ha_U₁⟩
    have hx_eq_Ga : x = D.atlas.G j a := by
      have h1 : G₁ (proj₁ x) = x := (hchart₁.regular.1 x hx_Vp).2
      have h2 : G₁ (proj₁ (D.atlas.G j a)) = D.atlas.G j a := (hchart₁.regular.1 _ hGa_Vp).2
      have hproj_eq : proj₁ (D.atlas.G j a) = proj₁ x := ha_eq
      rw [← h1, ← hproj_eq, h2]
    have hι_mem : D.atlas.ιMap j ⟨a, ha_V⟩ ∈ φ_i '' O_disc := by
      have hmem : (⟨a, ha_V⟩ : ↥(D.atlas.V j)) ∈ Subtype.val ⁻¹' O_plane := ha_O
      rwa [hO_plane_eq] at hmem
    obtain ⟨z, hz_disc, hz_eq⟩ := hι_mem
    refine ⟨z, hz_disc, ?_⟩
    change D.atlas.immersion (φ_i z) = x
    rw [hz_eq, hG_eq ⟨a, ha_V⟩, ← hx_eq_Ga]
  · -- Closedness in `ball q r₀ \ {q}`: radial formula traps preimages in a compact complex annulus.
    intro p ⟨hp_cl, hp_ball, hp_neq⟩
    rw [Metric.mem_closure_iff] at hp_cl
    have hex : ∀ n : ℕ, ∃ z : 𝔻*, ‖(z : ℂ)‖ < r₀ / r_end ∧
        dist p (D.atlas.immersion (φ_i z)) < 1 / ((n : ℝ) + 1) := fun n ↦ by
      obtain ⟨w, ⟨z, hz_lt, rfl⟩, hdw⟩ := hp_cl (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨z, hz_lt, hdw⟩
    choose z_seq hz_lt hz_dist using hex
    have ht_imm : Tendsto (fun n ↦ D.atlas.immersion (φ_i (z_seq n))) atTop (𝓝 p) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_comm]
      calc dist p (D.atlas.immersion (φ_i (z_seq n)))
          < 1 / ((n : ℝ) + 1) := hz_dist n
        _ ≤ 1 / ((N : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
        _ < ε := hN
    let ρ_p : ℝ := ‖p - q‖ / r_end
    have hρ_p_pos : 0 < ρ_p := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hp_neq)) hr_end_pos
    have hρ_p_lt : ρ_p < r₀ / r_end := by
      have h1 : ‖p - q‖ < r₀ := by simpa [mem_ball, dist_eq_norm] using hp_ball
      exact div_lt_div_of_pos_right h1 hr_end_pos
    have ht_norm : Tendsto (fun n ↦ ‖(z_seq n : ℂ)‖) atTop (𝓝 ρ_p) := by
      have h1 : Tendsto (fun n ↦ ‖D.atlas.immersion (φ_i (z_seq n)) - q‖ / r_end) atTop (𝓝 ρ_p) :=
        ((ht_imm.sub tendsto_const_nhds).norm).div_const r_end
      refine h1.congr fun n ↦ ?_
      rw [hφ_rad (z_seq n), mul_div_cancel_left₀ _ hr_end_pos.ne']
    let a_c : ℝ := ρ_p / 2
    let b_c : ℝ := (ρ_p + r₀ / r_end) / 2
    have hev_ann : ∀ᶠ n in atTop, (z_seq n : ℂ) ∈ closedBall (0 : ℂ) b_c \ ball (0 : ℂ) a_c := by
      have h1 := ht_norm.eventually (Ioo_mem_nhds (half_lt_self hρ_p_pos)
        (show ρ_p < b_c by dsimp only [b_c]; linarith))
      filter_upwards [h1] with n hn
      exact ⟨mem_closedBall_zero_iff.mpr hn.2.le, fun hb ↦ by
        have := mem_ball_zero_iff.mp hb
        dsimp only [a_c] at this
        linarith [hn.1]⟩
    obtain ⟨N, hN⟩ := hev_ann.exists_forall_of_atTop
    have hK_comp : IsCompact (closedBall (0 : ℂ) b_c \ ball (0 : ℂ) a_c) :=
      (isCompact_closedBall (0 : ℂ) b_c).diff isOpen_ball
    obtain ⟨w_lim, hw_lim, σ, hσ, hw_tend⟩ := hK_comp.tendsto_subseq (fun n ↦ hN (N + n) (Nat.le_add_right N n))
    have hw_norm_pos : 0 < ‖w_lim‖ := by
      have hge : a_c ≤ ‖w_lim‖ := not_lt.mp fun hlt ↦ hw_lim.2 (mem_ball_zero_iff.mpr hlt)
      dsimp only [a_c] at hge
      linarith [half_pos hρ_p_pos]
    have hw_norm_lt : ‖w_lim‖ < r₀ / r_end := by
      have h1 : ‖w_lim‖ ≤ b_c := mem_closedBall_zero_iff.mp hw_lim.1
      dsimp only [b_c] at h1
      linarith
    have hw_lt1 : ‖w_lim‖ < 1 := hw_norm_lt.trans ((div_lt_one hr_end_pos).mpr hr₀_lt)
    let z_lim : 𝔻* := ⟨w_lim, mem_ball_zero_iff.mpr hw_lt1, norm_pos_iff.mp hw_norm_pos⟩
    have hz_sub_tend : Tendsto (fun n ↦ z_seq (N + σ n)) atTop (𝓝 z_lim) :=
      tendsto_subtype_rng.mpr hw_tend
    have himm_eq : D.atlas.immersion (φ_i z_lim) = p :=
      tendsto_nhds_unique (((hcont_imm.comp hφ_emb.continuous).tendsto z_lim).comp hz_sub_tend)
        (ht_imm.comp (strictMono_nat_of_lt_succ (fun n ↦ Nat.add_lt_add_left (hσ (Nat.lt_succ_self n)) N)).tendsto_atTop)
    exact ⟨z_lim, hw_norm_lt, himm_eq⟩

set_option maxHeartbeats 1600000 in
/-- **Theorem 2 Punctured Decomposition Closure (Single-Plane Parameterized)**:
in `dim E = 3`, given `HasIntegralGaussianBlowup`, `HasGaussianBlowupSelection`,
embedded slices `∀ j, Injective (S j).position`, and the single-plane spatial tangent
property `hSinglePlane`, proves unconditionally that for all sufficiently small `ε > 0`
there exists a curvature concentration set `Q` satisfying
`HasEmbeddedPuncturedDecomposition W Q`. -/
public theorem unconditional_hasEmbeddedPuncturedDecomposition_of_single_plane
    {F : ℝ × M → E} {σ : ℝ → Measure M} {μ : ℝ → Measure E} {y : E} {T : ℝ}
    {k t : ℕ → ℝ} {S : ℕ → ProperImmersedSurfaceSlice M E} {ν : ℝ → Measure E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E} {P : ℝ → E → SurfacePlane E}
    {d C : ℝ} {B : ℝ → ℝ}
    (hdim : Module.finrank ℝ E = 3)
    (h : HasIntegralGaussianBlowup μ y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F σ y T k t S W (ν (-1)) Λ C B)
    (hInj : ∀ j, Injective (S j).position)
    (hSinglePlane :
      ∀ {q : E} (_hq : q ∈ (ν (-1)).support)
        {r : ℕ → ℝ} (_hr : ∀ n, 0 < r n) (_hzero : Tendsto r atTop (𝓝 0))
        {C_W : Measure (SurfaceVarifoldPoint E)} [C_W.Regular]
        (_hconv : VagueMeasureTendsto (fun n ↦ parabolicSurfaceVarifoldRescale q (r n) W) atTop C_W)
        {θ₀ : ℝ} (_hsum : IsIntegralPlaneSum C_W θ₀) (_hCW_ne : C_W ≠ 0),
        ∃ (P₀ : SurfacePlane E) (N₀ : ℕ),
          0 < N₀ ∧ C_W = (N₀ : ℝ≥0∞) • P₀.markedArea ∧ θ₀ = (N₀ : ℝ)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ Q,
      HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B ∧
      HasEmbeddedPuncturedDecomposition W Q := by
  classical
  let _ : W.Regular := h.2.1
  let _ : IsFiniteMeasureOnCompacts W := inferInstance
  have hW : IsWeakStaticSurfaceShrinker W := h.2.2.1
  have hg : HasSurfaceTangentGraph W A θ τ := h.2.2.2.2.1
  have hInt : HasIntegralPlaneTangents W θ := h.2.2.2.2.2.2.1
  have hW_nu : surfaceVarifoldMass W = ν (-1) := h.2.2.2.1
  have hsupp_eq : (surfaceVarifoldMass W).support = (ν (-1)).support := by rw [hW_nu]
  have h3_orig : ∀ i j, ContDiffOn ℝ 3 ((S i).position ∘ (S i).inverse j) ((S i).charts j).target :=
    fun i ↦ (hsel.1.2.2.2.1 i).2.2.2.2.2.1
  have hV_orig : VagueMeasureTendsto (fun i ↦ (S i).varifold) atTop W := hsel.1.2.2.2.2.1
  have hΛ_orig : VagueMeasureTendsto (fun i ↦ (S i).curvatureEnergyMeasure) atTop Λ :=
    hsel.1.2.2.2.2.2.2.1
  -- Small `ε` threshold for `HasNestedMaterialCuts` (same `L` as `GaussianBlowupNestedCuts.lean`).
  let L_cut : ℝ := 16 * (max d 0 + 1)
  have hL_cut_pos : 0 < L_cut := by dsimp only [L_cut]; positivity
  have hs_small : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ^ 2 < Real.pi / 16 / L_cut ^ 3 := by
    have ht_sq : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using h0.pow 2
    exact ht_sq.eventually (Iio_mem_nhds (by positivity))
  filter_upwards [h.embedded_regular_locus_smooth hdim hsel hInj, hs_small] with ε ⟨Q, hQ, hreg_all⟩ hε_small
  -- Construct `UnconditionalShrinkerAtlasData` and apply Theorem 1 puncture-filling!
  have hcut_all : ∀ p ∈ (ν (-1)).support \ Q,
      ∃ m : ℕ, 0 < m ∧ θ p = m ∧ HasNestedMaterialCuts S p m := by
    rintro p ⟨hp, hp'⟩
    obtain ⟨⟨m, hm, he⟩, hd, _⟩ := hInt p (hW_nu.symm ▸ hp)
    have hm' : (m : ℝ) ≤ d := by
      simpa [he] using ((h.2.2.2.2.2.2.2.2.2.2 (-1) (by norm_num)).2.2.2.2.2 p hp).2
    have hat : Λ {p} < ENNReal.ofReal (ε ^ 2) := by
      rw [hQ.1] at hp'; exact lt_of_not_ge hp'
    rw [he] at hd
    refine ⟨m, hm, he, nested_cuts_of_vague_density
      (fun i ↦ (hsel.1.2.2.2.1 i).2.2.2.2.1) hV_orig hΛ_orig hm hd (L := L_cut) ?_ ?_⟩
    · dsimp only [L_cut]; linarith only [hm', le_max_left d (0 : ℝ)]
    · exact hat.trans_le (ENNReal.ofReal_le_ofReal hε_small.le)
  obtain ⟨D⟩ := exists_unconditional_shrinker_chart_atlas h hsel hQ hcut_all
  obtain ⟨ι, φ, c, r_end, hφ_emb, hr_end_pos, hφ_rad, hc_Q, hQ_sub_c, hc_fin,
    _, _, _, _, hθ_cont, _, hθ_preQ, _, _, hθ_proper, _, _, _, _⟩ :=
    unconditional_theorem1_punctureFilling h hsel hQ D
  let X := PunctureFilling φ
  let θ_map : X → E := PunctureFilling.extend D.atlas.immersion c
  have hφ_cont : ∀ i, Continuous (φ i) := fun i ↦ (hφ_emb i).continuous
  refine ⟨Q, hQ, ?_⟩
  refine hasEmbeddedPuncturedDecomposition_of_component_ends hdim hW hg
    (fun p hp ↦ (hreg_all p hp).2) (fun q hq ↦ ?_)
  have hq_supp_ν : q ∈ (ν (-1)).support := hQ.2.2.1 hq
  have hq_supp : q ∈ (surfaceVarifoldMass W).support := hsupp_eq.symm ▸ hq_supp_ν
  have hq_null : (μHE[2] : Measure E) {q} = 0 := euclideanHausdorffArea_singleton_eq_zero hdim q
  -- Step 1: Shrink isolating radius `r₀` below `r₁_iso`, `min_{c i = q} r_end i`, and `r_cov`.
  obtain ⟨r₁_iso, hr₁_pos, hr₁_le, hiso, _, _⟩ :=
    exists_isolating_radius_of_concentrationSet hQ hq zero_lt_one
  let I_q : Set ι := {i : ι | c i = q}
  have hIq_fin : I_q.Finite := hc_fin q hq
  have hIq_ne : I_q.Nonempty := hQ_sub_c hq
  let Iq_fin : Finset ι := hIq_fin.toFinset
  have hIq_fin_ne : Iq_fin.Nonempty := hIq_ne.elim fun i hi ↦ ⟨i, hIq_fin.mem_toFinset.mpr hi⟩
  let r_end_min : ℝ := Iq_fin.inf' hIq_fin_ne r_end
  have hr_end_min_pos : 0 < r_end_min := by
    rw [Finset.lt_inf'_iff]; intro i _; exact hr_end_pos i
  -- Find `r_cov > 0` such that `θ_map ⁻¹' ball q r_cov ⊆ ⋃ i ∈ I_q, range (PunctureFilling.disc φ i)`.
  let U_q : Set X := ⋃ i ∈ I_q, range (PunctureFilling.disc φ i)
  have hUq_open : IsOpen U_q := isOpen_biUnion fun i _ ↦
    (PunctureFilling.isOpenEmbedding_disc hφ_cont (hφ_emb i)).isOpen_range
  have hpre_q_sub : θ_map ⁻¹' {q} ⊆ U_q := by
    intro x hx
    have hxQ : x ∈ θ_map ⁻¹' Q := by change θ_map x ∈ Q; rw [mem_singleton_iff.mp hx]; exact hq
    rw [hθ_preQ] at hxQ
    obtain ⟨i, rfl⟩ := hxQ
    have hci : c i = q := by
      have h1 : θ_map (PunctureFilling.center φ i) = c i := PunctureFilling.extend_center _ _ i
      rw [← h1]; exact mem_singleton_iff.mp hx
    exact mem_biUnion hci ⟨0, PunctureFilling.disc_zero i⟩
  let K_bad : Set X := θ_map ⁻¹' closedBall q r₁_iso \ U_q
  have hK_bad_comp : IsCompact K_bad :=
    (hθ_proper (closedBall q r₁_iso) (isCompact_closedBall q r₁_iso)).diff hUq_open
  have hq_not_bad : q ∉ θ_map '' K_bad := by
    rintro ⟨x, ⟨_, hxU⟩, hxq⟩
    exact hxU (hpre_q_sub hxq)
  obtain ⟨r_cov, hr_cov_pos, hr_cov_sub⟩ :=
    Metric.isOpen_iff.mp (hK_bad_comp.image hθ_cont).isClosed.isOpen_compl q hq_not_bad
  let r₀ : ℝ := min (min (r₁_iso / 2) (r_end_min / 2)) (r_cov / 2)
  have hr₀_pos : 0 < r₀ :=
    lt_min (lt_min (half_pos hr₁_pos) (half_pos hr_end_min_pos)) (half_pos hr_cov_pos)
  have hr₀_lt_iso : r₀ < r₁_iso :=
    (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr₁_pos))
  have hr₀_lt_cov : r₀ < r_cov := (min_le_right _ _).trans_lt (half_lt_self hr_cov_pos)
  have hr₀_lt_end : ∀ i ∈ I_q, r₀ < r_end i := fun i hi ↦ by
    have h1 : r_end_min ≤ r_end i := Finset.inf'_le r_end (hIq_fin.mem_toFinset.mpr hi)
    have h2 : r₀ ≤ r_end_min / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith [hr_end_min_pos]
  have hiso_r0 : ball q r₀ ∩ Q ⊆ {q} := fun x ⟨hxb, hxQ⟩ ↦
    hiso ⟨ball_subset_ball (by linarith) hxb, hxQ⟩
  -- Step 2: Deduplicate the clopen end images `I_i` (`i ∈ I_q`) into pairwise-disjoint components `A_comp`.
  let I_end (i : ι) : Set E := (D.atlas.immersion ∘ φ i) '' {z : 𝔻* | ‖(z : ℂ)‖ < r₀ / r_end i}
  have hI_sub : ∀ i ∈ I_q, I_end i ⊆ (surfaceVarifoldMass W).support ∩ (ball q r₀ \ {q}) := by
    intro i hi
    rintro _ ⟨z, hz_lt, rfl⟩
    have hmem_range : D.atlas.immersion (φ i z) ∈ (ν (-1)).support \ Q := by
      rw [← D.range_eq]; exact ⟨φ i z, rfl⟩
    have hrad : ‖D.atlas.immersion (φ i z) - q‖ = r_end i * ‖(z : ℂ)‖ := by
      have := hφ_rad i z; rwa [hi] at this
    have hz_pos : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr z.2.2
    refine ⟨hsupp_eq.symm ▸ hmem_range.1, ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm]
      dsimp only [Function.comp_apply]
      rw [hrad]
      exact (lt_div_iff₀' (hr_end_pos i)).mp hz_lt
    · intro hEq
      dsimp only [Function.comp_apply] at hEq
      rw [hEq, sub_self, norm_zero] at hrad
      nlinarith [hr_end_pos i, hz_pos]
  have hI_conn : ∀ i ∈ I_q, IsConnected (I_end i) := fun i hi ↦
    (isConnected_punctured_disc_sub (div_pos hr₀_pos (hr_end_pos i))
      ((div_le_one (hr_end_pos i)).mpr (hr₀_lt_end i hi).le)).image
      (D.atlas.immersion ∘ φ i) (D.atlas.continuous_immersion.comp (hφ_cont i)).continuousOn
  have hI_clopen : ∀ i ∈ I_q,
      (∀ p ∈ I_end i, ∃ U_p : Set E, IsOpen U_p ∧ p ∈ U_p ∧ (surfaceVarifoldMass W).support ∩ U_p ⊆ I_end i) ∧
      (closure (I_end i) ∩ (ball q r₀ \ {q}) ⊆ I_end i) := fun i hi ↦
    end_image_clopen_in_punctured hW_nu D hreg_all hr₀_pos hiso_r0 (hφ_emb i) (hr_end_pos i)
      (hr₀_lt_end i hi) (fun z ↦ by have := hφ_rad i z; rwa [hi] at this)
  have hI_eq_or_disj : ∀ i₁ ∈ I_q, ∀ i₂ ∈ I_q, I_end i₁ = I_end i₂ ∨ Disjoint (I_end i₁) (I_end i₂) := by
    intro i₁ hi₁ i₂ hi₂
    by_cases hmeet : (I_end i₁ ∩ I_end i₂).Nonempty
    · left
      have hsub_dir : ∀ j₁ ∈ I_q, ∀ j₂ ∈ I_q, (I_end j₁ ∩ I_end j₂).Nonempty → I_end j₁ ⊆ I_end j₂ := by
        intro j₁ hj₁ j₂ hj₂ hne
        -- `I_end j₁ ∩ I_end j₂` is nonempty, open, and closed in connected `I_end j₁`!
        let S_sub : Set ↥(I_end j₁) := {x | x.1 ∈ I_end j₂}
        have hS_ne : S_sub.Nonempty := hne.elim fun p ⟨h1, h2⟩ ↦ ⟨⟨p, h1⟩, h2⟩
        have hS_open : IsOpen S_sub := by
          rw [isOpen_iff_mem_nhds]
          intro x hx
          obtain ⟨U_p, hUp_open, hxU, hUp_sub⟩ := (hI_clopen j₂ hj₂).1 x.1 hx
          refine Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds
            (hUp_open.mem_nhds hxU)) fun u hu ↦ hUp_sub ⟨(hI_sub j₁ hj₁ u.2).1, hu⟩
        have hS_closed : IsClosed S_sub := by
          rw [← closure_subset_iff_isClosed]
          intro x hx
          have hx_cl : x.1 ∈ closure (I_end j₂) := by
            rw [Metric.mem_closure_iff]
            intro ε hε
            obtain ⟨u, hud, huS⟩ := (_root_.mem_closure_iff.mp hx)
              (Subtype.val ⁻¹' ball x.1 ε) (isOpen_ball.preimage continuous_subtype_val)
              (mem_ball_self hε)
            exact ⟨u.1, huS, by rw [dist_comm]; exact mem_ball.mp hud⟩
          exact (hI_clopen j₂ hj₂).2 ⟨hx_cl, (hI_sub j₁ hj₁ x.2).2⟩
        have hconn_sub : ConnectedSpace ↥(I_end j₁) := isConnected_iff_connectedSpace.mp (hI_conn j₁ hj₁)
        have hS_eq : S_sub = univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ hS_ne
        intro p hp
        have : (⟨p, hp⟩ : ↥(I_end j₁)) ∈ S_sub := hS_eq ▸ trivial
        exact this
      exact Subset.antisymm (hsub_dir i₁ hi₁ i₂ hi₂ hmeet)
        (hsub_dir i₂ hi₂ i₁ hi₁ (by rwa [inter_comm]))
    · right
      exact Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hmeet)
  have hI_cover : (surfaceVarifoldMass W).support ∩ (ball q r₀ \ {q}) = ⋃ i ∈ I_q, I_end i := by
    ext p
    constructor
    · rintro ⟨hpW, hpb, hpq⟩
      have hp_notQ : p ∉ Q := fun hpQ ↦ hpq (hiso_r0 ⟨hpb, hpQ⟩)
      have hp_range : p ∈ range D.atlas.immersion := by
        rw [D.range_eq]; exact ⟨hsupp_eq ▸ hpW, hp_notQ⟩
      obtain ⟨y_p, rfl⟩ := hp_range
      let x_p : X := PunctureFilling.incl φ y_p
      have hθx : θ_map x_p = D.atlas.immersion y_p := PunctureFilling.extend_incl D.atlas.immersion c y_p
      have hx_in_Uq : x_p ∈ U_q := by
        by_contra hnot
        have hx_bad : x_p ∈ K_bad :=
          ⟨by rw [mem_preimage, hθx]; exact ball_subset_closedBall (ball_subset_ball hr₀_lt_iso.le hpb), hnot⟩
        exact hr_cov_sub (ball_subset_ball hr₀_lt_cov.le hpb) ⟨x_p, hx_bad, hθx⟩
      obtain ⟨i, hi_q, z_d, hz_eq⟩ := mem_iUnion₂.mp hx_in_Uq
      have hz_ne0 : z_d.1 ≠ 0 := by
        intro h0
        have hz0 : z_d = 0 := Subtype.ext h0
        rw [hz0, PunctureFilling.disc_zero] at hz_eq
        have h1 : θ_map x_p = c i := by rw [← hz_eq]; exact PunctureFilling.extend_center _ _ i
        rw [hθx, hi_q] at h1
        exact hpq h1
      let z_p : 𝔻* := ⟨z_d.1, z_d.2, hz_ne0⟩
      have hy_eq : y_p = φ i z_p := by
        have h1 : PunctureFilling.incl φ (φ i z_p) = PunctureFilling.incl φ y_p := by
          rw [← PunctureFilling.disc_inclusion i z_p]
          exact hz_eq
        exact (PunctureFilling.isOpenEmbedding_incl hφ_cont).injective h1.symm
      have hz_lt : ‖(z_p : ℂ)‖ < r₀ / r_end i := by
        have hrad : ‖D.atlas.immersion (φ i z_p) - q‖ = r_end i * ‖(z_p : ℂ)‖ := by
          have := hφ_rad i z_p; rwa [hi_q] at this
        have h1 : r_end i * ‖(z_p : ℂ)‖ < r₀ := by
          rw [← hrad, ← hy_eq]; simpa [mem_ball, dist_eq_norm] using hpb
        exact (lt_div_iff₀' (hr_end_pos i)).mpr h1
      exact mem_biUnion hi_q ⟨z_p, hz_lt, by dsimp only [Function.comp_apply]; rw [← hy_eq]⟩
    · intro hp
      obtain ⟨i, hi, hp_i⟩ := mem_iUnion₂.mp hp
      exact hI_sub i hi hp_i
  -- Deduplicate `{I_end i | i ∈ Iq_fin}` into a `Finset (Set E)` and index by `Fin s`.
  let S_sets : Finset (Set E) := Iq_fin.image I_end
  let s : ℕ := S_sets.card
  have hs_pos : 1 ≤ s := Finset.card_pos.mpr (hIq_fin_ne.image I_end)
  let e_s : Fin s ≃ ↥S_sets := (Fintype.equivFinOfCardEq (Fintype.card_coe S_sets)).symm
  let A_comp : Fin s → Set E := fun k ↦ (e_s k).1
  have hA_rep : ∀ k : Fin s, ∃ i ∈ I_q, A_comp k = I_end i := fun k ↦ by
    obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp (e_s k).2
    exact ⟨i, hIq_fin.mem_toFinset.mp hi, heq.symm⟩
  choose i_rep hi_rep_q hA_eq_I using hA_rep
  have hA_disj : Pairwise fun k₁ k₂ : Fin s ↦ Disjoint (A_comp k₁) (A_comp k₂) := by
    intro k₁ k₂ hne
    have hset_ne : A_comp k₁ ≠ A_comp k₂ := fun heq ↦
      hne (e_s.injective (Subtype.ext heq))
    rw [hA_eq_I k₁, hA_eq_I k₂] at hset_ne ⊢
    rcases hI_eq_or_disj (i_rep k₁) (hi_rep_q k₁) (i_rep k₂) (hi_rep_q k₂) with heq | hdisj
    · exact (hset_ne heq).elim
    · exact hdisj
  have hA_cover : (surfaceVarifoldMass W).support ∩ (ball q r₀ \ {q}) = ⋃ k : Fin s, A_comp k := by
    rw [hI_cover]
    ext p
    constructor
    · intro hp
      obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.mp hp
      have hmem_S : I_end i ∈ S_sets := Finset.mem_image.mpr ⟨i, hIq_fin.mem_toFinset.mpr hi, rfl⟩
      refine mem_iUnion.mpr ⟨e_s.symm ⟨I_end i, hmem_S⟩, ?_⟩
      simpa only [A_comp, Equiv.apply_symm_apply] using hpi
    · intro hp
      obtain ⟨k, hpk⟩ := mem_iUnion.mp hp
      rw [hA_eq_I k] at hpk
      exact mem_biUnion (hi_rep_q k) hpk
  -- Pairwise disjoint open separating neighborhoods `W_sep k` via `Metric.infDist`.
  let W_sep : Fin s → Set E := fun k ↦
    {x ∈ ball q r₀ \ {q} | ∀ j : Fin s, j ≠ k → Metric.infDist x (A_comp k) < Metric.infDist x (A_comp j)}
  have hWspec : ∀ k : Fin s, IsOpen (W_sep k) ∧ W_sep k ⊆ ball q r₀ \ {q} := by
    intro k
    refine ⟨?_, fun _ hx ↦ hx.1⟩
    have heq : W_sep k = (ball q r₀ \ {q}) ∩
        ⋂ j ∈ (Finset.univ.erase k : Finset (Fin s)),
          {x : E | Metric.infDist x (A_comp k) < Metric.infDist x (A_comp j)} := by
      ext x
      simp [W_sep, Finset.mem_erase, eq_comm]
    rw [heq]
    exact (isOpen_ball.sdiff isClosed_singleton).inter
      (isOpen_biInter_finset fun j _ ↦
        isOpen_lt (Metric.continuous_infDist_pt (A_comp k)) (Metric.continuous_infDist_pt (A_comp j)))
  have hWdisj : Pairwise fun k₁ k₂ : Fin s ↦ Disjoint (W_sep k₁) (W_sep k₂) := by
    intro k₁ k₂ hne
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have h1 := hx1.2 k₂ hne.symm
    have h2 := hx2.2 k₁ hne
    linarith
  have hSuppW : ∀ k : Fin s, (surfaceVarifoldMass W).support ∩ W_sep k = A_comp k := by
    intro k
    ext x
    constructor
    · rintro ⟨hxW, hxW_k⟩
      have hmem : x ∈ ⋃ j : Fin s, A_comp j := hA_cover ▸ ⟨hxW, hxW_k.1⟩
      obtain ⟨j, hxj⟩ := mem_iUnion.mp hmem
      by_cases hjk : j = k
      · exact hjk ▸ hxj
      · exfalso
        have hinf_j : Metric.infDist x (A_comp j) = 0 := Metric.infDist_zero_of_mem hxj
        have hlt := hxW_k.2 j hjk
        linarith [Metric.infDist_nonneg (x := x) (s := A_comp k)]
    · intro hxk
      have hsub := hI_sub (i_rep k) (hi_rep_q k) (hA_eq_I k ▸ hxk)
      refine ⟨hsub.1, hsub.2, fun j hjk ↦ ?_⟩
      rw [Metric.infDist_zero_of_mem hxk]
      have hAj_ne : (A_comp j).Nonempty := by
        rw [hA_eq_I j]; exact (hI_conn (i_rep j) (hi_rep_q j)).nonempty
      have hx_not_cl : x ∉ closure (A_comp j) := by
        intro hcl
        have hxj : x ∈ A_comp j := by
          rw [hA_eq_I j] at hcl ⊢
          exact (hI_clopen (i_rep j) (hi_rep_q j)).2 ⟨hcl, hsub.2⟩
        exact Set.disjoint_left.mp (hA_disj hjk) hxj hxk
      have hne0 : Metric.infDist x (A_comp j) ≠ 0 := by
        rw [ne_eq, ← Metric.mem_closure_iff_infDist_zero hAj_ne]
        exact hx_not_cl
      exact lt_of_le_of_ne Metric.infDist_nonneg hne0.symm
  -- Constant multiplicity `m k ≥ 1` on connected `A_comp k`.
  have hm_ex : ∀ k : Fin s, ∃ m_k : ℕ, 1 ≤ m_k ∧ ∀ z ∈ A_comp k, θ z = (m_k : ℝ) := by
    intro k
    have hAk_conn : IsConnected (A_comp k) := by
      rw [hA_eq_I k]; exact hI_conn (i_rep k) (hi_rep_q k)
    obtain ⟨z₀, hz₀⟩ := hAk_conn.nonempty
    have hz₀_reg : z₀ ∈ (surfaceVarifoldMass W).support \ Q := by
      have hsub := hI_sub (i_rep k) (hi_rep_q k) (hA_eq_I k ▸ hz₀)
      exact ⟨hsub.1, fun hzQ ↦ hsub.2.2 (hiso_r0 ⟨hsub.2.1, hzQ⟩)⟩
    obtain ⟨m₀, U₀, _, hm₀_pos, _, hz₀_U₀, _, _, hθ_U₀, _⟩ := (hreg_all z₀ hz₀_reg).1
    refine ⟨m₀, hm₀_pos, ?_⟩
    let S_m : Set ↥(A_comp k) := {z | θ z.1 = (m₀ : ℝ)}
    have hSm_ne : S_m.Nonempty := ⟨⟨z₀, hz₀⟩, hθ_U₀ z₀ ⟨hz₀_reg.1, hz₀_U₀⟩⟩
    have hloc_const : ∀ z : ↥(A_comp k), ∃ U_z : Set E, IsOpen U_z ∧ z.1 ∈ U_z ∧
        ∀ w ∈ A_comp k ∩ U_z, θ w = θ z.1 := by
      intro z
      have hz_reg : z.1 ∈ (surfaceVarifoldMass W).support \ Q := by
        have hsub := hI_sub (i_rep k) (hi_rep_q k) (by rw [← hA_eq_I k]; exact z.2)
        exact ⟨hsub.1, fun hzQ ↦ hsub.2.2 (hiso_r0 ⟨hsub.2.1, hzQ⟩)⟩
      obtain ⟨m_z, U_z, _, _, hUz_o, hzU, _, _, hθ_Uz, _⟩ := (hreg_all z.1 hz_reg).1
      refine ⟨U_z, hUz_o, hzU, fun w ⟨hwA, hwU⟩ ↦ ?_⟩
      have hwW : w ∈ (surfaceVarifoldMass W).support := (hI_sub (i_rep k) (hi_rep_q k) (hA_eq_I k ▸ hwA)).1
      rw [hθ_Uz w ⟨hwW, hwU⟩, hθ_Uz z.1 ⟨hz_reg.1, hzU⟩]
    have hSm_open : IsOpen S_m := by
      rw [isOpen_iff_mem_nhds]
      intro z hz
      obtain ⟨U_z, hUz_o, hzU, hconst⟩ := hloc_const z
      refine Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds
        (hUz_o.mem_nhds hzU)) fun w hw ↦ (hconst w.1 ⟨w.2, hw⟩).trans hz
    have hSm_closed : IsClosed S_m := by
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro z hz
      obtain ⟨U_z, hUz_o, hzU, hconst⟩ := hloc_const z
      refine Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds
        (hUz_o.mem_nhds hzU)) fun w hw heq ↦ hz ((hconst w.1 ⟨w.2, hw⟩).symm.trans heq)
    have hconn_sub : ConnectedSpace ↥(A_comp k) := isConnected_iff_connectedSpace.mp hAk_conn
    have hSm_eq : S_m = univ := IsClopen.eq_univ ⟨hSm_closed, hSm_open⟩ hSm_ne
    intro z hz
    have : (⟨z, hz⟩ : ↥(A_comp k)) ∈ S_m := hSm_eq ▸ trivial
    exact this
  choose m hm_pos hm_const using hm_ex
  let V_comp : Fin s → Measure (SurfaceVarifoldPoint E) :=
    fun k ↦ ((m k : ℝ≥0∞))⁻¹ • W.restrict (Prod.fst ⁻¹' W_sep k)
  have hrel (k : Fin s) :
      closure ((surfaceVarifoldMass W).support ∩ W_sep k) ∩ ball q r₀ ⊆
        ((surfaceVarifoldMass W).support ∩ W_sep k) ∪ {q} :=
    rel_closed_of_separated_cover hWspec hSuppW hWdisj hA_cover k
  -- Every `A_comp k` approaches `q` (`q ∈ closure (A_comp k)`).
  have hq_cl (k : Fin s) : q ∈ closure ((surfaceVarifoldMass W).support ∩ W_sep k) := by
    rw [hSuppW k, hA_eq_I k, Metric.mem_closure_iff]
    intro ε hε
    let ρ_ε : ℝ := min (r₀ / (2 * r_end (i_rep k))) (ε / (2 * r_end (i_rep k)))
    have hρ_pos : 0 < ρ_ε :=
      lt_min (div_pos hr₀_pos (by linarith [hr_end_pos (i_rep k)]))
        (div_pos hε (by linarith [hr_end_pos (i_rep k)]))
    have hρ_lt_r : ρ_ε < r₀ / r_end (i_rep k) := by
      have h1 : ρ_ε ≤ r₀ / (2 * r_end (i_rep k)) := min_le_left _ _
      have h2 : r₀ / (2 * r_end (i_rep k)) < r₀ / r_end (i_rep k) := by
        rw [div_lt_div_iff₀ (by linarith [hr_end_pos (i_rep k)]) (hr_end_pos (i_rep k))]
        nlinarith [hr₀_pos, hr_end_pos (i_rep k)]
      exact h1.trans_lt h2
    have hρ_lt1 : ρ_ε < 1 :=
      hρ_lt_r.trans ((div_lt_one (hr_end_pos (i_rep k))).mpr (hr₀_lt_end (i_rep k) (hi_rep_q k)))
    let z_ε : 𝔻* := ⟨(ρ_ε : ℂ), by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]; exact hρ_lt1,
      Complex.ofReal_ne_zero.mpr hρ_pos.ne'⟩
    refine ⟨D.atlas.immersion (φ (i_rep k) z_ε), ⟨z_ε, ?_, rfl⟩, ?_⟩
    · change ‖(ρ_ε : ℂ)‖ < r₀ / r_end (i_rep k)
      rw [Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]; exact hρ_lt_r
    · rw [dist_comm, dist_eq_norm]
      have hrad := hφ_rad (i_rep k) z_ε
      rw [hi_rep_q k] at hrad
      rw [hrad]
      change r_end (i_rep k) * ‖(ρ_ε : ℂ)‖ < ε
      rw [Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
      have h1 : ρ_ε ≤ ε / (2 * r_end (i_rep k)) := min_le_right _ _
      have h2 : r_end (i_rep k) * (ε / (2 * r_end (i_rep k))) = ε / 2 := by
        field_simp [(hr_end_pos (i_rep k)).ne']
      nlinarith [hr_end_pos (i_rep k)]
  -- Connectedness of EVERY radial sub-annulus of `A_comp k`!
  have hA_ann_conn : ∀ (k : Fin s) {r_in r_out : ℝ}, 0 < r_in → r_in < r_out → r_out ≤ r₀ →
      IsConnected (A_comp k ∩ (ball q r_out \ closedBall q r_in)) := by
    intro k r_in r_out hr_in hlt hr_out
    have hconn_ℂ := isConnected_complex_annulus
      (div_pos hr_in (hr_end_pos (i_rep k)))
      (div_lt_div_of_pos_right hlt (hr_end_pos (i_rep k)))
      ((div_le_one (hr_end_pos (i_rep k))).mpr (hr_out.trans (hr₀_lt_end (i_rep k) (hi_rep_q k)).le))
    have himg_conn := hconn_ℂ.image (D.atlas.immersion ∘ φ (i_rep k))
      (D.atlas.continuous_immersion.comp (hφ_cont (i_rep k))).continuousOn
    have heq : (D.atlas.immersion ∘ φ (i_rep k)) ''
        {z : 𝔻* | r_in / r_end (i_rep k) < ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ < r_out / r_end (i_rep k)} =
        A_comp k ∩ (ball q r_out \ closedBall q r_in) := by
      rw [hA_eq_I k]
      ext p
      constructor
      · rintro ⟨z, ⟨hza, hzb⟩, rfl⟩
        have hrad := hφ_rad (i_rep k) z
        rw [hi_rep_q k] at hrad
        have hzb0 : ‖(z : ℂ)‖ < r₀ / r_end (i_rep k) :=
          hzb.trans_le (div_le_div_of_nonneg_right hr_out (hr_end_pos (i_rep k)).le)
        refine ⟨⟨z, hzb0, rfl⟩, ?_, ?_⟩
        · rw [mem_ball, dist_eq_norm]
          dsimp only [Function.comp_apply]
          rw [hrad]
          exact (lt_div_iff₀' (hr_end_pos (i_rep k))).mp hzb
        · intro hcb
          have h1 : ‖D.atlas.immersion (φ (i_rep k) z) - q‖ ≤ r_in := by
            simpa [dist_eq_norm] using mem_closedBall.mp hcb
          rw [hrad] at h1
          have h2 : r_in < r_end (i_rep k) * ‖(z : ℂ)‖ := (div_lt_iff₀' (hr_end_pos (i_rep k))).mp hza
          linarith
      · rintro ⟨⟨z, _, rfl⟩, hpb, hp_not_cb⟩
        have hrad := hφ_rad (i_rep k) z
        rw [hi_rep_q k] at hrad
        refine ⟨z, ⟨?_, ?_⟩, rfl⟩
        · have hgt : r_in < r_end (i_rep k) * ‖(z : ℂ)‖ := by
            rw [← hrad]
            have : ¬ dist (D.atlas.immersion (φ (i_rep k) z)) q ≤ r_in :=
              fun hle ↦ hp_not_cb (mem_closedBall.mpr hle)
            simpa [dist_eq_norm] using lt_of_not_ge this
          exact (div_lt_iff₀' (hr_end_pos (i_rep k))).mpr hgt
        · have hlt' : r_end (i_rep k) * ‖(z : ℂ)‖ < r_out := by
            rw [← hrad]; simpa [mem_ball, dist_eq_norm] using hpb
          exact (lt_div_iff₀' (hr_end_pos (i_rep k))).mpr hlt'
    rwa [heq] at himg_conn
  -- Step 3: Assemble `hasEmbeddedPuncturedDecomposition_of_component_ends`!
  refine ⟨r₀, s, A_comp, W_sep, V_comp, hs_pos, hiso_r0, hA_cover, hWdisj,
    fun k x hx ↦ ((hSuppW k).symm ▸ hx).2,
    fun k ↦ by
      rw [← hSuppW k]
      exact support_componentVarifold_inter_punctured (hm_pos k) (hWspec k).1 (hWspec k).2 (hrel k),
    fun k ↦ ?_⟩
  have hθm : ∀ z ∈ (surfaceVarifoldMass W).support ∩ W_sep k, θ z = (m k : ℝ) :=
    fun z hz ↦ hm_const k z (by rwa [← hSuppW k])
  refine hasEmbeddedAnnularEndAt_of_single_graph_annuli hW hg hInt hr₀_pos (hm_pos k)
    (hWspec k).1 (hWspec k).2 hθm (hrel k) (hq_cl k) hq_null ?_
  -- Prove `HasSingleGraphAnnuli (V_comp k) q r₀` via `hasSingleGraphAnnuli_of_injective_flat_projection`!
  refine hasSingleGraphAnnuli_of_injective_flat_projection hdim ?_
  intro η hη β hβ δ hδ
  -- Extract a single-plane spatial tangent `N₀ • P₀.markedArea` along a sequence `r_n → 0⁺`.
  let r_base (n : ℕ) : ℝ := min (r₀ / 4) (δ / 4) / ((n : ℝ) + 1)
  have hr_base_pos : ∀ n, 0 < r_base n := fun n ↦ by dsimp only [r_base]; positivity
  have hr_base_zero : Tendsto r_base atTop (𝓝 0) := by
    simpa [r_base, Function.comp_def] using
      (tendsto_const_div_atTop_nhds_zero_nat (min (r₀ / 4) (δ / 4))).comp (tendsto_add_atTop_nat 1)
  obtain ⟨φ_t, C_W, hφ_t, hCW_reg, hCW_ne, hCW_conv, hCW_sum⟩ :=
    exists_integral_spatial_tangent_of_blowup S h3_orig hV_orig hΛ_orig hW hInt hq_supp
      r_base hr_base_pos hr_base_zero
  let _ : C_W.Regular := hCW_reg
  obtain ⟨P₀, N₀, hN₀_pos, hCW_eq, _⟩ :=
    hSinglePlane hq_supp_ν (fun n ↦ hr_base_pos (φ_t n)) (hr_base_zero.comp hφ_t.tendsto_atTop)
      hCW_conv hCW_sum hCW_ne
  rw [hCW_eq] at hCW_conv
  let r_seq (n : ℕ) : ℝ := r_base (φ_t n)
  have hr_seq_pos : ∀ n, 0 < r_seq n := fun n ↦ hr_base_pos (φ_t n)
  have hr_seq_zero : Tendsto r_seq atTop (𝓝 0) := hr_base_zero.comp hφ_t.tendsto_atTop
  obtain ⟨L₀, hL₀, hLP₀⟩ := P₀.property
  obtain ⟨ν₀, hν₀_orth, hν₀_norm⟩ := exists_unit_normal_of_plane_3d hdim hL₀
  -- Height flatness + tilt flatness along `r_seq`.
  have hden_ge : ∀ z ∈ (surfaceVarifoldMass W).support ∩ (ball q r₀ \ {q}),
      ∃ θ_z : ℝ, 1 ≤ θ_z ∧
        Tendsto (fun s : ℝ ↦ (surfaceVarifoldMass W).real (ball z s) / (Real.pi * s ^ 2))
          (𝓝[>] 0) (𝓝 θ_z) := by
    intro z hz
    obtain ⟨⟨m_z, hm_z, hθz⟩, hlim, _⟩ := hInt z hz.1
    exact ⟨θ z, by rw [hθz]; exact_mod_cast hm_z, hlim⟩
  have hReg_punct : ∀ p ∈ (surfaceVarifoldMass W).support ∩ (ball q r₀ \ {q}),
      IsMultiplicitySmoothEmbeddedShrinkerAt W θ p := fun p ⟨hpW, hpb, hpq⟩ ↦
    (hreg_all p ⟨hpW, fun hpQ ↦ hpq (hiso_r0 ⟨hpb, hpQ⟩)⟩).1
  let η_ht : ℝ := min (1 / 8) (η * β / 4)
  have hη_ht : η_ht ∈ Ioo (0 : ℝ) (1 / 4) :=
    ⟨lt_min (by norm_num) (by positivity [hη.1, hβ.1]), (min_le_left _ _).trans_lt (by norm_num)⟩
  let τ_tilt : ℝ := min (1 / 8) (η / 4)
  have hτ_pos : 0 < τ_tilt := lt_min (by norm_num) (by positivity [hη.1])
  have hτ_lt : τ_tilt < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  have hτ_eta : τ_tilt / (1 - τ_tilt) ≤ η / 2 := by
    have h1 : τ_tilt ≤ η / 4 := min_le_right _ _
    have h2 : 1 / 2 ≤ 1 - τ_tilt := by linarith [min_le_left (1 / 8 : ℝ) (η / 4)]
    rw [div_le_iff₀ (by linarith)]
    nlinarith [hη.1]
  let β_wide : ℝ := β / 4
  have hβ_wide : β_wide ∈ Ioo (0 : ℝ) (1 / 2) := ⟨by dsimp only [β_wide]; positivity [hβ.1], by dsimp only [β_wide]; linarith [hβ.2]⟩
  have hht_ev := height_flatness_of_single_plane_tangent hW hr₀_pos hden_ge hr_seq_pos hr_seq_zero
    hCW_conv hη_ht hβ
  -- Apply tilt flatness at `2 * r_seq` (with `β_wide = β / 2`) so tilt `< τ_tilt` covers ALL of
  -- `ball q (2 * r_seq n) \ closedBall q ((β / 2) * r_seq n)`!
  have hCW_conv_2 : VagueMeasureTendsto (fun n ↦ parabolicSurfaceVarifoldRescale q (2 * r_seq n) W) atTop
      ((N₀ : ℝ≥0∞) • P₀.markedArea) := by
    have h1 := vagueMeasureTendsto_parabolicSurfaceVarifoldRescale_mul hr_seq_pos two_pos hCW_conv
    rwa [parabolicSurfaceVarifoldRescale_single_plane P₀ N₀ two_pos] at h1
  have htilt_ev := tilt_flatness_along_single_plane_seq hdim h hsel hr₀_pos hReg_punct
    (fun n ↦ mul_pos two_pos (hr_seq_pos n)) (by simpa using hr_seq_zero.const_mul 2)
    hN₀_pos hCW_conv_2 hτ_pos hβ_wide
  have hr_small_ev : ∀ᶠ n in atTop, 2 * r_seq n < min r₀ δ :=
    (by simpa using hr_seq_zero.const_mul 2 : Tendsto (fun n ↦ 2 * r_seq n) atTop (𝓝 0)).eventually
      (gt_mem_nhds (lt_min hr₀_pos hδ))
  obtain ⟨n, hht_n, htilt_n, hr_lt_min⟩ := (hht_ev.and (htilt_ev.and hr_small_ev)).exists
  let r_n : ℝ := r_seq n
  have hr_n_pos : 0 < r_n := hr_seq_pos n
  have hr_n_in : r_n ∈ Ioo (0 : ℝ) (min r₀ δ) := ⟨hr_n_pos, by linarith⟩
  have h2rn_le_r0 : 2 * r_n ≤ r₀ := hr_lt_min.le.trans (min_le_left _ _)
  -- Set up `S_mid`, `A_mid`, `S_target` and apply `annulus_covering_single_sheet_lip`!
  let projL : E → L₀ := fun w ↦ ⟨L₀.starProjection (w - q), L₀.starProjection_apply_mem _⟩
  let Ω : Set L₀ := {x : L₀ | (3 * β / 4) * r_n < ‖x‖ ∧ ‖x‖ < (3 / 2) * r_n}
  let S_mid : Set E := A_comp k ∩ (ball q (2 * r_n) \ closedBall q ((β / 2) * r_n)) ∩ projL ⁻¹' Ω
  let A_mid : Set E := A_comp k ∩ (ball q ((5 / 4) * r_n) \ closedBall q ((7 * β / 8) * r_n))
  let S_target : Set E :=
    (surfaceVarifoldMass (V_comp k)).support ∩ (ball q r_n \ closedBall q (β * r_n))
  have hS_eq : S_target = A_comp k ∩ (ball q r_n \ closedBall q (β * r_n)) := by
    have hV_supp : (surfaceVarifoldMass (V_comp k)).support ∩ (ball q r₀ \ {q}) = A_comp k := by
      rw [← hSuppW k]
      exact support_componentVarifold_inter_punctured (hm_pos k) (hWspec k).1 (hWspec k).2 (hrel k)
    ext z
    constructor
    · rintro ⟨hzV, hzb, hz_ncb⟩
      have hz_punct : z ∈ ball q r₀ \ {q} :=
        ⟨ball_subset_ball (by linarith) hzb, fun hEq ↦ hz_ncb (by rw [hEq]; exact mem_closedBall_self (by positivity [hβ.1]))⟩
      exact ⟨hV_supp ▸ ⟨hzV, hz_punct⟩, hzb, hz_ncb⟩
    · rintro ⟨hzA, hzb, hz_ncb⟩
      have hz_in : z ∈ (surfaceVarifoldMass (V_comp k)).support ∩ (ball q r₀ \ {q}) := hV_supp.symm ▸ hzA
      exact ⟨hz_in.1, hzb, hz_ncb⟩
  -- Height-to-projection comparison on `ball q (2 * r_n) \ closedBall q ((β / 2) * r_n)`.
  have hht_inner : ∀ z ∈ A_comp k ∩ (ball q (2 * r_n) \ closedBall q ((β / 2) * r_n)),
      |⟪z - q, ν₀⟫_ℝ| < (η_ht / 4) * ‖z - q‖ := by
    intro z ⟨hzA, hzb, hz_ncb⟩
    have hzW : z ∈ (surfaceVarifoldMass W).support := (hSuppW k ▸ hzA).1
    have hlt := hht_n z ⟨hzW, hzb, hz_ncb⟩
    have hd := orthogonal_decomp_of_surfacePlane_normal hdim hL₀ hν₀_orth hν₀_norm (z - q)
    have hsub : (z - q) - P₀.val (z - q) = ⟪z - q, ν₀⟫_ℝ • ν₀ := by
      rw [← hLP₀]; exact sub_eq_of_eq_add' hd
    rwa [hsub, norm_smul, Real.norm_eq_abs, hν₀_norm, mul_one] at hlt
  have hproj_ge : ∀ z ∈ A_comp k ∩ (ball q (2 * r_n) \ closedBall q ((β / 2) * r_n)),
      (31 / 32 : ℝ) * ‖z - q‖ < ‖L₀.starProjection (z - q)‖ := by
    intro z hz
    have h1 := hht_inner z hz
    have hη_le : η_ht ≤ 1 / 8 := min_le_left _ _
    have h2 : |⟪z - q, ν₀⟫_ℝ| < (1 / 32 : ℝ) * ‖z - q‖ := by
      have hz_pos : 0 < ‖z - q‖ := by
        have : ¬ dist z q ≤ (β / 2) * r_n := fun hle ↦ hz.2.2 (mem_closedBall.mpr hle)
        have hgt := lt_of_not_ge this
        rw [dist_eq_norm] at hgt; linarith [mul_pos (half_pos hβ.1) hr_n_pos]
      nlinarith
    have hd := orthogonal_decomp_of_surfacePlane_normal hdim hL₀ hν₀_orth hν₀_norm (z - q)
    have htri := norm_add_le (L₀.starProjection (z - q)) (⟪z - q, ν₀⟫_ℝ • ν₀)
    rw [← hd, norm_smul, Real.norm_eq_abs, hν₀_norm, mul_one] at htri
    linarith
  have hA_mid_conn : IsConnected A_mid :=
    hA_ann_conn k (by positivity [hβ.1]) (by nlinarith [hβ.2]) (by linarith)
  have hA_mid_sub : A_mid ⊆ S_mid := by
    intro z ⟨hzA, hzb, hz_ncb⟩
    have hz_big : z ∈ A_comp k ∩ (ball q (2 * r_n) \ closedBall q ((β / 2) * r_n)) :=
      ⟨hzA, ball_subset_ball (by linarith) hzb, fun hcb ↦
        hz_ncb (closedBall_subset_closedBall (by nlinarith [hβ.1]) hcb)⟩
    refine ⟨hz_big, ?_, ?_⟩
    · change (3 * β / 4) * r_n < ‖L₀.starProjection (z - q)‖
      have h1 := hproj_ge z hz_big
      have hgt : (7 * β / 8) * r_n < ‖z - q‖ := by
        have : ¬ dist z q ≤ (7 * β / 8) * r_n := fun hle ↦ hz_ncb (mem_closedBall.mpr hle)
        simpa [dist_eq_norm] using lt_of_not_ge this
      nlinarith [hβ.1]
    · change ‖L₀.starProjection (z - q)‖ < (3 / 2) * r_n
      have hle : ‖L₀.starProjection (z - q)‖ ≤ ‖z - q‖ := L₀.norm_starProjection_apply_le _
      have hlt : ‖z - q‖ < (5 / 4) * r_n := by simpa [mem_ball, dist_eq_norm] using hzb
      linarith
  have hS_sub : S_target ⊆ S_mid := by
    rw [hS_eq]
    intro z ⟨hzA, hzb, hz_ncb⟩
    have hz_in_Amid : z ∈ A_mid :=
      ⟨hzA, ball_subset_ball (by linarith) hzb, fun hcb ↦
        hz_ncb (closedBall_subset_closedBall (by nlinarith [hβ.1]) hcb)⟩
    exact hA_mid_sub hz_in_Amid
  have hA_ring : ∀ z ∈ S_mid, ‖L₀.starProjection (z - q)‖ = r_n → z ∈ A_mid := by
    intro z ⟨hz_big, _⟩ hnorm_eq
    have h1 := hproj_ge z hz_big
    rw [hnorm_eq] at h1
    have hge : r_n ≤ ‖z - q‖ := hnorm_eq ▸ L₀.norm_starProjection_apply_le (z - q)
    refine ⟨hz_big.1, ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm]; linarith
    · intro hcb
      have hle : ‖z - q‖ ≤ (7 * β / 8) * r_n := by simpa [dist_eq_norm] using mem_closedBall.mp hcb
      nlinarith [hβ.2]
  have hS_proj : ∀ z ∈ S_target, (7 * β / 8) * r_n < ‖L₀.starProjection (z - q)‖ ∧
      ‖L₀.starProjection (z - q)‖ < r_n := by
    rw [hS_eq]
    intro z ⟨hzA, hzb, hz_ncb⟩
    have hz_big : z ∈ A_comp k ∩ (ball q (2 * r_n) \ closedBall q ((β / 2) * r_n)) :=
      ⟨hzA, ball_subset_ball (by linarith) hzb, fun hcb ↦
        hz_ncb (closedBall_subset_closedBall (by nlinarith [hβ.1]) hcb)⟩
    have hgt : β * r_n < ‖z - q‖ := by
      have : ¬ dist z q ≤ β * r_n := fun hle ↦ hz_ncb (mem_closedBall.mpr hle)
      simpa [dist_eq_norm] using lt_of_not_ge this
    have hlt : ‖z - q‖ < r_n := by simpa [mem_ball, dist_eq_norm] using hzb
    refine ⟨?_, (L₀.norm_starProjection_apply_le _).trans_lt hlt⟩
    have h1 := hproj_ge z hz_big
    nlinarith [hβ.1]
  have hS_ht : ∀ z ∈ S_target, |⟪z - q, ν₀⟫_ℝ| ≤ (η * β / 16) * r_n := by
    rw [hS_eq]
    intro z ⟨hzA, hzb, hz_ncb⟩
    have hz_big : z ∈ A_comp k ∩ (ball q (2 * r_n) \ closedBall q ((β / 2) * r_n)) :=
      ⟨hzA, ball_subset_ball (by linarith) hzb, fun hcb ↦
        hz_ncb (closedBall_subset_closedBall (by nlinarith [hβ.1]) hcb)⟩
    have h1 := hht_inner z hz_big
    have hlt : ‖z - q‖ < r_n := by simpa [mem_ball, dist_eq_norm] using hzb
    have hη_le : η_ht ≤ η * β / 4 := min_le_right _ _
    calc |⟪z - q, ν₀⟫_ℝ| ≤ (η_ht / 4) * ‖z - q‖ := h1.le
      _ ≤ (η_ht / 4) * r_n := mul_le_mul_of_nonneg_left hlt.le (by positivity [hη_ht.1])
      _ ≤ ((η * β / 4) / 4) * r_n := mul_le_mul_of_nonneg_right (by linarith) hr_n_pos.le
      _ = (η * β / 16) * r_n := by ring
  -- Properness of `S_mid` over `Ω`.
  have hproper : ∀ K : Set L₀, IsCompact K → K ⊆ Ω → IsCompact (S_mid ∩ projL ⁻¹' K) := by
    intro K hK hKΩ
    have hK_cl : IsClosed K := hK.isClosed
    have hsub_cb : S_mid ∩ projL ⁻¹' K ⊆ closedBall q (2 * r_n) := fun z hz ↦
      ball_subset_closedBall hz.1.1.2.1
    refine (isCompact_closedBall q (2 * r_n)).of_isClosed_subset ?_ hsub_cb
    rw [← closure_subset_iff_isClosed]
    intro z hz_cl
    have hπ_cont : Continuous projL :=
      L₀.orthogonalProjectionOnto.continuous.comp (continuous_id.sub continuous_const)
    have hzK : projL z ∈ K :=
      (hK_cl.preimage hπ_cont).closure_subset_iff.mpr inter_subset_right hz_cl
    have hzΩ : projL z ∈ Ω := hKΩ hzK
    -- Every `w ∈ S_mid ∩ projL ⁻¹' K` satisfies `(3 * β / 4) * r_n ≤ ‖w - q‖ ≤ (32 / 31) * (3 / 2) * r_n`,
    -- so `z` stays strictly inside `ball q (2 * r_n) \ closedBall q ((β / 2) * r_n)`!
    have hz_lb : (3 * β / 4) * r_n ≤ ‖z - q‖ := by
      have h1 : (3 * β / 4) * r_n < ‖L₀.starProjection (z - q)‖ := hzΩ.1
      exact h1.le.trans (L₀.norm_starProjection_apply_le (z - q))
    have hz_ub : ‖z - q‖ ≤ (32 / 31 : ℝ) * ((3 / 2) * r_n) := by
      have hcl_bound : S_mid ∩ projL ⁻¹' K ⊆ closedBall q ((32 / 31 : ℝ) * ((3 / 2) * r_n)) := by
        intro w ⟨⟨hw_big, hwΩ⟩, _⟩
        rw [mem_closedBall, dist_eq_norm]
        have h1 := hproj_ge w hw_big
        have h2 : ‖L₀.starProjection (w - q)‖ < (3 / 2) * r_n := hwΩ.2
        linarith
      simpa [mem_closedBall, dist_eq_norm] using
        isClosed_closedBall.closure_subset_iff.mpr hcl_bound hz_cl
    have hz_ann : z ∈ ball q (2 * r_n) \ closedBall q ((β / 2) * r_n) := by
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_eq_norm]; linarith
      · intro hcb
        have h1 : ‖z - q‖ ≤ (β / 2) * r_n := by simpa [dist_eq_norm] using mem_closedBall.mp hcb
        nlinarith [hβ.1]
    have hz_Ak : z ∈ A_comp k := by
      have hcl_Ak : z ∈ closure ((surfaceVarifoldMass W).support ∩ W_sep k) :=
        closure_mono (fun w hw ↦ hSuppW k ▸ hw.1.1.1) hz_cl
      have hz_in_r0 : z ∈ ball q r₀ := ball_subset_ball h2rn_le_r0 hz_ann.1
      rcases hrel k ⟨hcl_Ak, hz_in_r0⟩ with hzW | hzq
      · exact hSuppW k ▸ hzW
      · exfalso; rw [hzq] at hz_ann
        exact hz_ann.2 (mem_closedBall_self (by positivity [hβ.1]))
    exact ⟨⟨⟨hz_Ak, hz_ann⟩, hzΩ⟩, hzK⟩
  -- Local `η / 2`-Lipschitz graph property at every `z ∈ S_mid` via `local_graph_of_tilt_flat`!
  have hloc : ∀ z ∈ S_mid,
      ∃ (ε_z δ_z : ℝ) (u_z : L₀ → ℝ),
        0 < ε_z ∧ 0 < δ_z ∧ ball (projL z) ε_z ⊆ Ω ∧
        u_z (projL z) = ⟪z - q, ν₀⟫_ℝ ∧
        (∀ x ∈ ball (projL z) ε_z, q + (x : E) + u_z x • ν₀ ∈ S_mid) ∧
        (∀ x ∈ ball (projL z) ε_z, DifferentiableAt ℝ u_z x ∧ ‖fderiv ℝ u_z x‖ ≤ η / 2) ∧
        (∀ w ∈ S_mid ∩ ball z δ_z, projL w ∈ ball (projL z) ε_z ∧ w = q + (projL w : E) + u_z (projL w) • ν₀) := by
    intro z ⟨⟨hzA, hzb, hz_ncb⟩, hzΩ⟩
    have hzW : z ∈ (surfaceVarifoldMass W).support := (hSuppW k ▸ hzA).1
    have hz_in_r0 : z ∈ (surfaceVarifoldMass W).support ∩ (ball q r₀ \ {q}) :=
      ⟨hzW, ball_subset_ball h2rn_le_r0 hzb, fun hEq ↦
        hz_ncb (by rw [hEq]; exact mem_closedBall_self (by positivity [hβ.1]))⟩
    obtain ⟨_, U₀, V_p, _, hU₀_open, hz_U₀, hsupp_U₀, _, _, hgr_p⟩ := hReg_punct z hz_in_r0
    obtain ⟨U_ch, p_ch, V_ch, G_ch, _, hchart, hz_ch, hU_sub, _, _, _, _, _, htan_ch, _, _⟩ := hgr_p
    -- Restrict the chart to `U_small := U_ch ∩ W_sep k ∩ (ball q (2 * r_n) \ closedBall q ((β / 2) * r_n)) ∩ projL ⁻¹' Ω`!
    have hπ_cont : Continuous projL :=
      L₀.orthogonalProjectionOnto.continuous.comp (continuous_id.sub continuous_const)
    have hΩ_open : IsOpen Ω :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    let U_sm : Set E := U_ch ∩ W_sep k ∩ (ball q (2 * r_n) \ closedBall q ((β / 2) * r_n)) ∩ projL ⁻¹' Ω
    have hUsm_open : IsOpen U_sm :=
      ((hchart.1.inter (hWspec k).1).inter (isOpen_ball.sdiff isClosed_closedBall)).inter
        (hΩ_open.preimage hπ_cont)
    have hz_Usm : z ∈ U_sm := ⟨⟨⟨hz_ch.2, (hSuppW k ▸ hzA).2⟩, hzb, hz_ncb⟩, hzΩ⟩
    let V_sm : Set Plane := V_ch ∩ G_ch ⁻¹' U_sm
    have hVsm_open : IsOpen V_sm :=
      hchart.2.2.2.2.continuousOn.isOpen_inter_preimage hchart.2.1 hUsm_open
    have hsupp_sm : S_mid ∩ U_sm = (surfaceVarifoldMass V_p).support ∩ U_sm := by
      ext w
      constructor
      · rintro ⟨⟨⟨hwA, _⟩, _⟩, hwUsm⟩
        have hwW : w ∈ (surfaceVarifoldMass W).support ∩ U₀ :=
          ⟨(hSuppW k ▸ hwA).1, hU_sub hwUsm.1.1.1⟩
        rw [hsupp_U₀] at hwW
        exact ⟨hwW.1, hwUsm⟩
      · rintro ⟨hwVp, hwUsm⟩
        have hwW : w ∈ (surfaceVarifoldMass W).support ∩ U₀ := by
          rw [hsupp_U₀]; exact ⟨hwVp, hU_sub hwUsm.1.1.1⟩
        exact ⟨⟨⟨hSuppW k ▸ ⟨hwW.1, hwUsm.1.1.2⟩, hwUsm.1.2⟩, hwUsm.2⟩, hwUsm⟩
    have hchart_sm : IsProjectedSurfaceChart S_mid U_sm p_ch V_sm G_ch := by
      refine ⟨hUsm_open, hVsm_open, ?_, fun a ha ↦ hchart.2.2.2.1 a ha.1,
        hchart.2.2.2.2.mono inter_subset_left⟩
      rw [hsupp_sm]
      ext w
      constructor
      · rintro ⟨a, ⟨haV, haU⟩, rfl⟩
        exact ⟨(hchart.regular.2.2 a haV).1.1, haU⟩
      · rintro ⟨hwVp, hwUsm⟩
        have h1 := hchart.regular.1 w ⟨hwVp, hwUsm.1.1.1⟩
        exact ⟨p_ch w, ⟨h1.1, by change G_ch (p_ch w) ∈ U_sm; rwa [h1.2]⟩, h1.2⟩
    have htilt_sm : ∀ a (ha : a ∈ V_sm),
        ‖(chartSurfacePlane G_ch a (hchart_sm.regular.2.2 a ha).2.2.2).val - L₀.starProjection‖ < τ_tilt := by
      intro a ha
      have hGa_Vp : G_ch a ∈ (surfaceVarifoldMass V_p).support ∩ U_ch :=
        (hchart.regular.2.2 a ha.1).1
      have hGa_W : G_ch a ∈ (surfaceVarifoldMass W).support := by
        have h1 : G_ch a ∈ (surfaceVarifoldMass V_p).support ∩ U₀ := ⟨hGa_Vp.1, hU_sub hGa_Vp.2⟩
        rw [← hsupp_U₀] at h1; exact h1.1
      have hGa_ann : G_ch a ∈ ball q ((3 / 2) * (2 * r_n)) \ closedBall q ((3 * β_wide / 4) * (2 * r_n)) := by
        refine ⟨ball_subset_ball (by linarith) ha.2.1.2.1, fun hcb ↦ ha.2.1.2.2 ?_⟩
        exact closedBall_subset_closedBall (by dsimp only [β_wide]; nlinarith [hβ.1, hr_n_pos]) hcb
      let Q_a : SurfacePlane E := chartSurfacePlane G_ch a (hchart_sm.regular.2.2 a ha).2.2.2
      have htan_Vp : HasStrongSurfaceTangent (surfaceVarifoldMass V_p).support (G_ch a) Q_a :=
        (htan_ch a ha.1 Q_a).mpr rfl
      have htan_W : HasStrongSurfaceTangent (surfaceVarifoldMass W).support (G_ch a) Q_a :=
        (hasStrongSurfaceTangent_congr_open hU₀_open (hU_sub hGa_Vp.2) hsupp_U₀).mpr htan_Vp
      rw [hLP₀]
      exact htilt_n (G_ch a) ⟨hGa_W, hGa_ann⟩ Q_a htan_W
    obtain ⟨ε_z, δ_z, u_z, hε_z, hδ_z, hu_z0, hmem_z, hdiff_z, huniq_z⟩ :=
      local_graph_of_tilt_flat hdim hL₀ hν₀_orth hν₀_norm q hchart_sm
        ⟨⟨⟨hzA, hzb, hz_ncb⟩, hzΩ⟩, hz_Usm⟩ hη.1 hτ_pos hτ_lt hτ_eta htilt_sm
    obtain ⟨ε_Ω, hε_Ω, hball_Ω⟩ := Metric.isOpen_iff.mp hΩ_open (projL z) hzΩ
    let ε' : ℝ := min ε_z ε_Ω
    have hε'_pos : 0 < ε' := lt_min hε_z hε_Ω
    obtain ⟨δ_π, hδ_π, hball_π⟩ := Metric.isOpen_iff.mp
      (isOpen_ball.preimage hπ_cont) z (mem_ball_self hε'_pos)
    refine ⟨ε', min δ_z δ_π, u_z, hε'_pos, lt_min hδ_z hδ_π,
      (ball_subset_ball (min_le_right _ _)).trans hball_Ω, hu_z0,
      fun x hx ↦ (hmem_z x (ball_subset_ball (min_le_left _ _) hx)).1,
      fun x hx ↦ hdiff_z x (ball_subset_ball (min_le_left _ _) hx),
      fun w ⟨hwS, hwb⟩ ↦ ⟨hball_π (ball_subset_ball (min_le_right _ _) hwb),
        (huniq_z w ⟨hwS, ball_subset_ball (min_le_left _ _) hwb⟩).2⟩⟩
  refine ⟨r_n, hr_n_in, L₀, hL₀, ν₀, hν₀_orth, hν₀_norm, ?_⟩
  exact annulus_covering_single_sheet_lip hdim hL₀ hν₀_orth hν₀_norm q hr_n_pos hβ hη
    hA_mid_conn hA_mid_sub hS_sub hA_ring hS_proj hS_ht hproper hloc

/-- **Unconditional Global Negative-Time Smoothness (Single-Plane Parameterized)**:
packages `unconditional_hasEmbeddedPuncturedDecomposition_of_single_plane` directly
with `HasEmbeddedPuncturedDecomposition.smooth_everywhere` so every point of
`(surfaceVarifoldMass W).support` is a smooth `C^∞` embedded self-shrinker point. -/
public theorem unconditional_embedded_blowup_smooth_everywhere_of_single_plane
    {F : ℝ × M → E} {σ : ℝ → Measure M} {μ : ℝ → Measure E} {y : E} {T : ℝ}
    {k t : ℕ → ℝ} {S : ℕ → ProperImmersedSurfaceSlice M E} {ν : ℝ → Measure E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E} {P : ℝ → E → SurfacePlane E}
    {d C : ℝ} {B : ℝ → ℝ}
    (hdim : Module.finrank ℝ E = 3)
    (h : HasIntegralGaussianBlowup μ y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F σ y T k t S W (ν (-1)) Λ C B)
    (hInj : ∀ j, Injective (S j).position)
    (hSinglePlane :
      ∀ {q : E} (_hq : q ∈ (ν (-1)).support)
        {r : ℕ → ℝ} (_hr : ∀ n, 0 < r n) (_hzero : Tendsto r atTop (𝓝 0))
        {C_W : Measure (SurfaceVarifoldPoint E)} [C_W.Regular]
        (_hconv : VagueMeasureTendsto (fun n ↦ parabolicSurfaceVarifoldRescale q (r n) W) atTop C_W)
        {θ₀ : ℝ} (_hsum : IsIntegralPlaneSum C_W θ₀) (_hCW_ne : C_W ≠ 0),
        ∃ (P₀ : SurfacePlane E) (N₀ : ℕ),
          0 < N₀ ∧ C_W = (N₀ : ℝ≥0∞) • P₀.markedArea ∧ θ₀ = (N₀ : ℝ)) :
    ∀ p ∈ (surfaceVarifoldMass W).support, IsSmoothEmbeddedShrinkerAt W p := by
  let _ : W.Regular := h.2.1
  have hg : HasSurfaceTangentGraph W A θ τ := h.2.2.2.2.1
  obtain ⟨_, _, _, hdec⟩ :=
    (unconditional_hasEmbeddedPuncturedDecomposition_of_single_plane hdim h hsel hInj
      hSinglePlane).exists
  exact hdec.smooth_everywhere hg

/-- **Unconditional punctured decomposition for embedded three-dimensional blow-ups**:
for a three-dimensional Gaussian blow-up with embedded slices, all sufficiently small
curvature-concentration scales have a set `Q` carrying a
`HasEmbeddedPuncturedDecomposition W Q`. -/
public theorem unconditional_hasEmbeddedPuncturedDecomposition
    {F : ℝ × M → E} {σ : ℝ → Measure M} {μ : ℝ → Measure E} {y : E} {T : ℝ}
    {k t : ℕ → ℝ} {S : ℕ → ProperImmersedSurfaceSlice M E} {ν : ℝ → Measure E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E} {P : ℝ → E → SurfacePlane E}
    {d C : ℝ} {B : ℝ → ℝ}
    (hdim : Module.finrank ℝ E = 3)
    (h : HasIntegralGaussianBlowup μ y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F σ y T k t S W (ν (-1)) Λ C B)
    (hInj : ∀ j, Injective (S j).position) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ Q,
      HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B ∧
      HasEmbeddedPuncturedDecomposition W Q :=
  unconditional_hasEmbeddedPuncturedDecomposition_of_single_plane hdim h hsel hInj
    (single_plane_spatial_tangent_of_embedded_3d hdim h hsel hInj)

/-- **Unconditional global negative-time smoothness for embedded three-dimensional blow-ups**:
every point of `(surfaceVarifoldMass W).support` is a smooth embedded self-shrinker point. -/
public theorem unconditional_embedded_blowup_smooth_everywhere
    {F : ℝ × M → E} {σ : ℝ → Measure M} {μ : ℝ → Measure E} {y : E} {T : ℝ}
    {k t : ℕ → ℝ} {S : ℕ → ProperImmersedSurfaceSlice M E} {ν : ℝ → Measure E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E} {P : ℝ → E → SurfacePlane E}
    {d C : ℝ} {B : ℝ → ℝ}
    (hdim : Module.finrank ℝ E = 3)
    (h : HasIntegralGaussianBlowup μ y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F σ y T k t S W (ν (-1)) Λ C B)
    (hInj : ∀ j, Injective (S j).position) :
    ∀ p ∈ (surfaceVarifoldMass W).support, IsSmoothEmbeddedShrinkerAt W p :=
  unconditional_embedded_blowup_smooth_everywhere_of_single_plane hdim h hsel hInj
    (single_plane_spatial_tangent_of_embedded_3d hdim h hsel hInj)

end PunctureFillingClosure

end LeanGeometry.Ilmanen1995
