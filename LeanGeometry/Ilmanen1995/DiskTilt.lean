module

public import LeanGeometry.Ilmanen1995.AnnularNormalBarrier
import LeanGeometry.Ilmanen1995.AtlasNormalVariation
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Core tilt above a positive radial minimum

The potential √(s² − ρ²) has inward derivative bounded away from zero
per unit tangent length. This gives an operator norm bound for the change
in tangent planes from the unique minimum, without choosing global paths.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology
open scoped InnerProductSpace Manifold ContDiff

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "basis" => Module.Basis.finTwoProd ℝ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Tangential radial speed in the presence of a height barrier. -/
public theorem core_radial_speed {ρ : ℝ} (hρ : 0 < ρ) {T : Submodule ℝ E} {X : E}
    (hr : ρ < ‖X‖) (hh : ‖Tᗮ.starProjection X‖ ≤ ρ + (‖X‖ - ρ) / 4) :
    0 < Real.sqrt (‖X‖ ^ 2 - ρ ^ 2) ∧
    Real.sqrt (‖X‖ ^ 2 - ρ ^ 2) ≤ 2 * ‖T.starProjection X‖ := by
  have hs : 0 < ‖X‖ ^ 2 - ρ ^ 2 := sub_pos.mpr (sq_lt_sq₀ hρ.le (norm_nonneg _) |>.mpr hr)
  refine ⟨Real.sqrt_pos.2 hs, (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)⟩
  have h := sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hh) |>.mpr hh
  nlinarith [T.norm_sq_eq_add_norm_sq_starProjection X, mul_nonneg (sub_nonneg.mpr hr.le) hρ.le]

private theorem strict_increase_right {f : ℝ → ℝ} {v : ℝ} (hf : HasDerivAt f v 0) (hv : 0 < v) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), f 0 < f t := by
  have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp hf).2
  filter_upwards [hs.eventually (Ioi_mem_nhds hv), self_mem_nhdsWithin] with t ht ht0
  change 0 < slope f 0 t at ht
  rw [slope_def_field, sub_zero] at ht
  rw [lt_div_iff₀ (show 0 < t from ht0), zero_mul] at ht
  exact sub_pos.mp ht

private theorem tilt_descent {X : ℝ → E} {L : ℝ → E →L[ℝ] E}
    {D P : E →L[ℝ] E} {T : Submodule ℝ E} {ρ k C : ℝ}
    (hX : HasDerivAt X (-T.starProjection (X 0)) 0)
    (hD : HasDerivAt L D 0) (hB : ‖D‖ ≤ k * ‖T.starProjection (X 0)‖)
    (hk : 0 ≤ k) (hC : 2 * k < C) (hρ : 0 < ρ) (hr : ρ < ‖X 0‖)
    (hh : ‖Tᗮ.starProjection (X 0)‖ ≤ ρ + (‖X 0‖ - ρ) / 4) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖X t‖ < ‖X 0‖ ∧
      ‖L 0 - P‖ - C * Real.sqrt (‖X 0‖ ^ 2 - ρ ^ 2) <
      ‖L t - P‖ - C * Real.sqrt (‖X t‖ ^ 2 - ρ ^ 2) := by
  let u := T.starProjection (X 0)
  let d := Real.sqrt (‖X 0‖ ^ 2 - ρ ^ 2)
  obtain ⟨hd, hdu⟩ := core_radial_speed hρ hr hh
  have hu : 0 < ‖u‖ := by change d ≤ 2 * ‖u‖ at hdu; linarith only [hd, hdu]
  have he : ⟪X 0, u⟫_ℝ = ‖u‖ ^ 2 := by
    have ht : T.starProjection u = u := Submodule.starProjection_eq_self_iff.mpr
      (T.starProjection_apply_mem _)
    calc
      _ = ⟪X 0, T.starProjection u⟫_ℝ := by rw [ht]
      _ = ⟪u,u⟫_ℝ := (T.inner_starProjection_left_eq_right _ _).symm
      _ = _ := real_inner_self_eq_norm_sq _
  have hs := hX.norm_sq
  rw [inner_neg_right, he] at hs
  have hδ := (hs.sub_const (ρ ^ 2)).sqrt (Real.sqrt_pos.mp hd).ne'
  have hdec := strict_increase_right hs.neg (by nlinarith [sq_pos_of_pos hu])
  obtain ⟨ℓ,hℓ,hℓ'⟩ := exists_dual_vector'' ℝ (L 0 - P)
  have hbound (v) : ℓ v ≤ ‖v‖ :=
    (le_abs_self _).trans ((ℓ.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) hℓ))
  have hℓD : -(k * ‖u‖) ≤ ℓ D := by
    have h := hbound (-D)
    rw [map_neg, norm_neg] at h
    exact neg_le.mp (h.trans hB)
  have hL := ℓ.hasFDerivAt.comp_hasDerivAt 0 (hD.sub_const P)
  have hpos : 0 < ℓ D - C * (2 * -‖u‖ ^ 2 / (2 * d)) := by
    have hlt : k * ‖u‖ * d < C * ‖u‖ ^ 2 := calc
      _ ≤ k * ‖u‖ * (2 * ‖u‖) := mul_le_mul_of_nonneg_left hdu (mul_nonneg hk hu.le)
      _ = 2 * k * ‖u‖ ^ 2 := by ring
      _ < _ := mul_lt_mul_of_pos_right hC (sq_pos_of_pos hu)
    rw [sub_pos, ← mul_div_assoc, div_lt_iff₀ (mul_pos two_pos hd)]
    linarith only [hlt, mul_le_mul_of_nonneg_right hℓD hd.le]
  have hinc := strict_increase_right (hL.sub (hδ.const_mul C)) hpos
  filter_upwards [hdec, hinc] with t ht h
  refine ⟨(sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (neg_lt_neg_iff.mp ht), ?_⟩
  change ℓ (L 0 - P) = ‖L 0 - P‖ at hℓ'
  rw [← hℓ']
  exact lt_of_lt_of_le h (sub_le_sub (hbound (L t - P)) le_rfl)

private theorem chart_tilt_descent {F : Plane → E} {U : Set Plane} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 3 F U) (hi : ∀ x ∈ U, Injective (fderiv ℝ F x))
    {x : Plane} (hx : x ∈ U) {q : E} {ρ C : ℝ} (hρ : 0 < ρ) (hr : ρ < ‖F x - q‖)
    (hh : ‖(fderiv ℝ F x).rangeᗮ.starProjection (F x - q)‖ ≤ ρ + (‖F x - q‖ - ρ) / 4)
    (hC : 2 * (8 * Real.sqrt (chartSecondFundamentalSq F basis x)) < C)
    (P : E →L[ℝ] E) {W : Set Plane} (hw : W ∈ 𝓝 x) :
    ∃ y ∈ W, ‖F y - q‖ < ‖F x - q‖ ∧
      ‖chartRangeProjection F x - P‖ - C * Real.sqrt (‖F x - q‖ ^ 2 - ρ ^ 2) <
      ‖chartRangeProjection F y - P‖ - C * Real.sqrt (‖F y - q‖ ^ 2 - ρ ^ 2) := by
  let T := (fderiv ℝ F x).range
  obtain ⟨u,hu⟩ := T.neg_mem (T.starProjection_apply_mem (F x - q))
  change fderiv ℝ F x u = -T.starProjection (F x - q) at hu
  let ψ (t : ℝ) := x + t • u
  have hψ : HasDerivAt ψ u 0 := by
    simpa only [id_eq, one_smul] using (((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x)
  have h0 : ψ 0 = x := by simp [ψ]
  let X (t : ℝ) := F (ψ t) - q
  have hX : HasDerivAt X (-T.starProjection (X 0)) 0 := by
    have hf := ((hF.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
    have hd := (hf.comp_hasDerivAt_of_eq 0 hψ h0.symm).sub_const q
    rw [hu] at hd
    simpa only [X, comp_apply, h0] using hd
  have hp := (contDiffOn_chartRangeProjection hU hF hi).contDiffAt (hU.mem_nhds hx)
  have hd := (hp.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hψ h0.symm
  have hb := norm_fderiv_chartRangeProjection_apply_le hU hF hi hx u
  rw [hu, norm_neg] at hb
  have hnear := tilt_descent (P := P) (k := 8 * Real.sqrt (chartSecondFundamentalSq F basis x))
    hX hd (by simpa only [X, h0] using hb) (by positivity) hC hρ
    (by simpa only [X, h0] using hr) (by simpa only [X, h0] using hh)
  have hm : ∀ᶠ t in 𝓝[>] (0 : ℝ), ψ t ∈ W :=
    (hψ.continuousAt.eventually (show ∀ᶠ z in 𝓝 (ψ 0), z ∈ W by rwa [h0])).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨t,hw',hdec,hinc⟩ := (hm.and hnear).exists
  exact ⟨ψ t, hw', by simpa only [X, h0] using hdec,
    by simpa only [X, comp_apply, h0] using hinc⟩

namespace EmbeddedShrinkerChartAtlas

variable (A : EmbeddedShrinkerChartAtlas E)

private theorem tangent_chart_eq (x y : A.manifold) (hy : y ∈ (chartAt Plane x).source) :
    (TauCeti.normalSubspace IP A.immersion y)ᗮ.starProjection =
      chartRangeProjection (A.G (A.chosenIdx x)) (chartAt Plane x y) := by
  rw [Submodule.starProjection_orthogonal, (A.normal_projection_chart x y hy).2]
  abel

private theorem continuous_tangent : Continuous (fun y : A.manifold ↦
    (TauCeti.normalSubspace IP A.immersion y)ᗮ.starProjection) := by
  rw [continuous_iff_continuousAt]
  intro y
  let i := A.chosenIdx y
  let e := chartAt Plane y
  have hs : y ∈ e.source := mem_chart_source Plane y
  have ht : e y ∈ A.V i := by rw [← A.sheetChart_target]; exact e.map_source hs
  have hd := (contDiffOn_chartRangeProjection (A.isOpen_V i) ((A.smooth i).of_le (by simp))
    (fun _ h ↦ regular_immersion_fderiv_injective A i h)).continuousOn.continuousAt
    ((A.isOpen_V i).mem_nhds ht)
  exact (hd.comp (e.continuousAt hs)).congr
    (Filter.eventuallyEq_of_mem (e.open_source.mem_nhds hs) fun w hw ↦
      (A.tangent_chart_eq y w hw).symm)

/-- Tangent-plane variation is controlled down to the centre of a disk.
The bound vanishes there at the scale of the tangential radial speed. -/
public theorem disk_tangent_tilt (q : E) (V : Set A.manifold) (z : A.manifold)
    (hpos : 0 < ‖A.immersion z - q‖)
    (hmin : ∀ x ∈ V, x ≠ z → ‖A.immersion z - q‖ < ‖A.immersion x - q‖)
    (ho : IsOpen V)
    (hproper : ∀ y ∈ V, ∀ a > 0, IsCompact {x ∈ V | ‖A.immersion x - q‖ ∈ Icc a ‖A.immersion y - q‖})
    (hheight : ∀ x ∈ V, A.annularNormalHeight q x ≤ ‖A.immersion z - q‖ +
      (‖A.immersion x - q‖ - ‖A.immersion z - q‖) / 4)
    (hcurv : ∀ x ∈ V, let i := A.chosenIdx x
      Real.sqrt (chartSecondFundamentalSq (A.G i) basis (A.sheetChart i x)) *
        ‖A.immersion x - q‖ ≤ 1 / 1000000) (x : A.manifold) (hx : x ∈ V) :
    ‖(TauCeti.normalSubspace IP A.immersion x)ᗮ.starProjection -
      (TauCeti.normalSubspace IP A.immersion z)ᗮ.starProjection‖ ≤
      1 / (50000 * ‖A.immersion z - q‖) *
        Real.sqrt (‖A.immersion x - q‖ ^ 2 - ‖A.immersion z - q‖ ^ 2) := by
  let r (u) := ‖A.immersion u - q‖
  let ρ := r z
  let C := 1 / (50000 * ρ)
  let T (u) := (TauCeti.normalSubspace IP A.immersion u)ᗮ.starProjection
  let B (u) := ‖T u - T z‖ - C * Real.sqrt (r u ^ 2 - ρ ^ 2)
  have hlo (u) (hu : u ∈ V) : ρ ≤ r u := by
    by_cases h : u = z
    · rw [h]
    exact (hmin u hu h).le
  have hr : Continuous r := (A.continuous_immersion.sub continuous_const).norm
  have hB : Continuous B := (A.continuous_tangent.sub continuous_const).norm.sub
    ((((hr.pow 2).sub continuous_const).sqrt).const_mul C)
  have hρ : 0 < ρ := hpos
  by_contra! hb
  have hbx : 0 < B x := sub_pos.mpr hb
  obtain ⟨y, hy, hmax⟩ := (hproper x hx ρ hρ).exists_isMaxOn
    ⟨x,hx,hlo x hx,le_rfl⟩ hB.continuousOn
  have hyV : y ∈ V := hy.1
  have hby : 0 < B y := hbx.trans_le (hmax (show x ∈ {w ∈ V | r w ∈ Icc ρ (r x)} from
    ⟨hx,hlo x hx,le_rfl⟩))
  have hyz : y ≠ z := by rintro rfl; simp [B,ρ] at hby
  have hry := hmin y hyV hyz
  let i := A.chosenIdx y
  let e := chartAt Plane y
  have hs := mem_chart_source Plane y
  have ht := e.map_source hs
  have ha : e y ∈ A.V i := by rw [← A.sheetChart_target]; exact ht
  have hval : A.immersion y = A.G i (e y) := (A.normal_projection_chart y y hs).1
  have hhei : ‖(fderiv ℝ (A.G i) (e y)).rangeᗮ.starProjection (A.G i (e y) - q)‖ ≤
      ρ + (‖A.G i (e y) - q‖ - ρ) / 4 := by
    have h := hheight y hyV
    unfold annularNormalHeight at h
    rw [(A.normal_projection_chart y y hs).2, hval] at h
    rw [Submodule.starProjection_orthogonal]
    exact h
  have hk : 2 * (8 * Real.sqrt (chartSecondFundamentalSq (A.G i) basis (e y))) < C := by
    have hb' := mul_le_mul_of_nonneg_left (hlo y hyV)
      (Real.sqrt_nonneg (chartSecondFundamentalSq (A.G i) basis (e y)))
    have hkk : Real.sqrt (chartSecondFundamentalSq (A.G i) basis (e y)) * ρ ≤
        1 / 1000000 := hb'.trans (hcurv y hyV)
    rw [show C = 1 / (50000 * ρ) from rfl, lt_div_iff₀ (by positivity)]
    linarith only [hkk]
  have hw : e.target ∩ e.symm ⁻¹' V ∈ 𝓝 (e y) :=
    inter_mem (e.open_target.mem_nhds ht) ((e.symm.continuousAt ht).preimage_mem_nhds
      (ho.mem_nhds (by rwa [e.left_inv hs])))
  rw [hval] at hry
  obtain ⟨u,⟨hu,huV⟩,hdec,hinc⟩ := chart_tilt_descent (A.isOpen_V i)
    ((A.smooth i).of_le (by simp)) (fun _ h ↦ regular_immersion_fderiv_injective A i h)
    ha hρ hry hhei hk (T z) hw
  have hv : A.immersion (e.symm u) = A.G i u := by
    have h := (A.normal_projection_chart y (e.symm u) (e.map_target hu)).1
    change A.immersion (e.symm u) = A.G i (e (e.symm u)) at h
    rwa [e.right_inv hu] at h
  have ht' : T (e.symm u) = chartRangeProjection (A.G i) u := by
    have h := A.tangent_chart_eq y (e.symm u) (e.map_target hu)
    change T (e.symm u) = chartRangeProjection (A.G i) (e (e.symm u)) at h
    rwa [e.right_inv hu] at h
  have hu' : r (e.symm u) < r y := by unfold r; rw [hv,hval]; exact hdec
  have hinc' : B y < B (e.symm u) := by
    unfold B r
    rw [hv, hval, ht', show T y = chartRangeProjection (A.G i) (e y) from A.tangent_chart_eq y y hs]
    exact hinc
  exact hinc'.not_ge (hmax (show e.symm u ∈ {w ∈ V | r w ∈ Icc ρ (r x)} from
    ⟨huV,hlo _ huV,hu'.le.trans hy.2.2⟩))

end EmbeddedShrinkerChartAtlas
end LeanGeometry.Ilmanen1995
