module

public import LeanGeometry.Ilmanen1995.MaterialGaussTilt
public import LeanGeometry.Ilmanen1995.BlowupAtlasUnconditionalEnds
public import LeanGeometry.Ilmanen1995.BlowupAtlasRadialLog
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Euclidean
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A normal-height barrier for the annuli in Ilmanen (1995), Lemma 12

Instead of transporting a plane through many turns, test the moving normal
component against a cone in the ambient radius. At a regular radius an inward
variation increases the excess over any cone steeper than eight times the
scale-invariant curvature bound. This uses only a local chart, not a complete
radial flow or a uniform lower bound for the radial gradient.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology
open scoped InnerProductSpace

local notation "Plane" => ℝ × ℝ
local notation "basis" => Module.Basis.finTwoProd ℝ

private theorem increases_right {f : ℝ → ℝ} {v : ℝ} (hf : HasDerivAt f v 0) (hv : 0 < v) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), f 0 < f t := by
  have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp hf).2
  filter_upwards [hs.eventually (Ioi_mem_nhds hv), self_mem_nhdsWithin] with t ht ht0
  change 0 < slope f 0 t at ht
  rw [slope_def_field, sub_zero] at ht
  rw [lt_div_iff₀ (show 0 < t from ht0), zero_mul] at ht
  exact sub_pos.mp ht

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem norm_deriv_aux {X : ℝ → E} {v : E} (hX : HasDerivAt X v 0)
    (h : 0 < ‖X 0‖) : HasDerivAt (fun t ↦ ‖X t‖) (⟪X 0,v⟫_ℝ / ‖X 0‖) 0 := by
  have hd := hX.norm_sq.sqrt (ne_of_gt (sq_pos_of_pos h))
  simpa only [Real.sqrt_sq (norm_nonneg _), mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)] using hd

variable [FiniteDimensional ℝ E]

private theorem normal_variation {X : ℝ → E} {L : ℝ → Submodule ℝ E}
    {D : E →L[ℝ] E} {k c : ℝ}
    (hX : HasDerivAt X (-(L 0).starProjection (X 0)) 0)
    (hP : HasDerivAt (fun t ↦ (L t).starProjection) D 0)
    (hb : ‖D‖ ≤ k * ‖(L 0).starProjection (X 0)‖)
    (hc : k * ‖X 0‖ < c) (hr : 0 < ‖X 0‖)
    (ht : (L 0).starProjection (X 0) ≠ 0)
    (hn : 0 < ‖X 0 - (L 0).starProjection (X 0)‖) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖X t‖ < ‖X 0‖ ∧
      ‖X 0 - (L 0).starProjection (X 0)‖ - c * ‖X 0‖ <
        ‖X t - (L t).starProjection (X t)‖ - c * ‖X t‖ := by
  let P := fun t ↦ (L t).starProjection
  let T := P 0 (X 0)
  let N := fun t ↦ X t - P t (X t)
  have hpT : P 0 T = T := Submodule.starProjection_eq_self_iff.mpr
    ((L 0).starProjection_apply_mem _)
  have hpn (t) : P t (N t) = 0 := by
    dsimp only [N, P]
    rw [map_sub, Submodule.starProjection_eq_self_iff.mpr ((L t).starProjection_apply_mem _), sub_self]
  have hdn : HasDerivAt N (-(D (X 0))) 0 := by
    have h := hX.sub (hP.clm_apply hX)
    change HasDerivAt N (-T - (D (X 0) + P 0 (-T))) 0 at h
    rwa [map_neg, hpT, show -T - (D (X 0) + -T) = -D (X 0) by abel] at h
  have hz : D (N 0) + P 0 (-(D (X 0))) = 0 := by
    apply (hP.clm_apply hdn).unique
    rw [show (fun t ↦ (L t).starProjection (N t)) = (fun _ ↦ (0 : E)) from funext hpn]
    exact hasDerivAt_const _ _
  have hoff : ⟪N 0, D (N 0)⟫_ℝ = 0 := by
    rw [eq_neg_of_add_eq_zero_left hz, inner_neg_right,
      ← (L 0).inner_starProjection_left_eq_right, show (L 0).starProjection (N 0) = 0 from hpn 0,
      inner_zero_left, neg_zero]
  have hnt : ⟪N 0, D (X 0)⟫_ℝ = ⟪N 0, D T⟫_ℝ := by
    have h : D (N 0) = D (X 0) - D T := map_sub D _ _
    rwa [h, inner_sub_right, sub_eq_zero] at hoff
  have hxt : ⟪X 0,T⟫_ℝ = ‖T‖ ^ 2 := by
    calc
      _ = ⟪X 0,P 0 T⟫_ℝ := by rw [hpT]
      _ = ⟪T,T⟫_ℝ := ((L 0).inner_starProjection_left_eq_right _ _).symm
      _ = _ := real_inner_self_eq_norm_sq _
  have hr' : HasDerivAt (fun t ↦ ‖X t‖) (-(‖T‖ ^ 2) / ‖X 0‖) 0 := by
    have h := norm_deriv_aux hX hr
    change HasDerivAt _ (⟪X 0,-T⟫_ℝ / ‖X 0‖) 0 at h
    rwa [inner_neg_right, hxt] at h
  have hn' := norm_deriv_aux hdn hn
  rw [inner_neg_right, hnt] at hn'
  have ht2 : 0 < ‖T‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ht)
  have hdec := increases_right hr'.neg (neg_pos.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr ht2) hr))
  have hi : ⟪N 0,D T⟫_ℝ / ‖N 0‖ ≤ k * ‖T‖ ^ 2 := by
    rw [div_le_iff₀ hn, mul_comm _ ‖N 0‖]
    refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ hn.le)
    rw [sq, ← mul_assoc]
    exact (D.le_opNorm T).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  have hinc := increases_right (hn'.sub (hr'.const_mul c)) (by
    have h : k * ‖T‖ ^ 2 < c * ‖T‖ ^ 2 / ‖X 0‖ := by
      rw [lt_div_iff₀ hr, mul_right_comm]
      exact mul_lt_mul_of_pos_right hc ht2
    rw [neg_div, neg_div, mul_neg, ← mul_div_assoc]
    linarith only [hi,h])
  filter_upwards [hdec,hinc] with t h₁ h₂ using ⟨neg_lt_neg_iff.mp h₁,h₂⟩

/-- Local barrier step in a genuine immersed chart. For every slope strictly
above the curvature cost, some arbitrarily nearby point has smaller radius
but larger normal excess. The regularity test is the right side of
`radial_sq_mfderiv_ne_zero_iff`. -/
public theorem exists_smaller_radius_larger_normal_excess
    {F : Plane → E} {U : Set Plane} (hU : IsOpen U) (hF : ContDiffOn ℝ 3 F U)
    (hImm : ∀ x ∈ U, Injective (fderiv ℝ F x)) {x : Plane} (hx : x ∈ U)
    {q : E} {c : ℝ} (hreg : ∃ v : Plane, ⟪fderiv ℝ F x v, F x - q⟫_ℝ ≠ 0)
    (hc : 8 * Real.sqrt (chartSecondFundamentalSq F basis x) * ‖F x - q‖ < c)
    (hn : 0 < ‖(F x - q) - chartRangeProjection F x (F x - q)‖)
    {W : Set Plane} (hw : W ∈ 𝓝 x) :
    ∃ z ∈ W, ‖F z - q‖ < ‖F x - q‖ ∧
      ‖(F x - q) - chartRangeProjection F x (F x - q)‖ - c * ‖F x - q‖ <
      ‖(F z - q) - chartRangeProjection F z (F z - q)‖ - c * ‖F z - q‖ := by
  obtain ⟨v,hv⟩ := hreg
  let K (z : Plane) := (fderiv ℝ F z).toLinearMap.range
  let T := (K x).starProjection (F x - q)
  have ht : T ≠ 0 := by
    intro h
    have hu : fderiv ℝ F x v ∈ K x := ⟨v,rfl⟩
    apply hv
    rw [← Submodule.starProjection_eq_self_iff.mpr hu, (K x).inner_starProjection_left_eq_right,
      show (K x).starProjection (F x - q) = 0 from h, inner_zero_right]
  have hr : 0 < ‖F x - q‖ := norm_pos_iff.mpr (fun h ↦ hv (by rw [h, inner_zero_right]))
  obtain ⟨u,hu⟩ := (K x).neg_mem ((K x).starProjection_apply_mem (F x - q))
  change fderiv ℝ F x u = -T at hu
  let ψ (t : ℝ) := x + t • u
  have hψ : HasDerivAt ψ u 0 := by
    simpa only [id_eq, one_smul] using (((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x)
  have h0 : ψ 0 = x := by simp [ψ]
  let X (t : ℝ) := F (ψ t) - q
  let L := K ∘ ψ
  have hX : HasDerivAt X (-(L 0).starProjection (X 0)) 0 := by
    have hf := ((hF.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
    have hd := (hf.comp_hasDerivAt_of_eq 0 hψ h0.symm).sub_const q
    rw [hu] at hd
    simpa only [X,L,comp_apply,h0] using hd
  have hp := (contDiffOn_chartRangeProjection hU hF hImm).contDiffAt (hU.mem_nhds hx)
  have hd := (hp.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hψ h0.symm
  have hb := norm_fderiv_chartRangeProjection_apply_le hU hF hImm hx u
  rw [hu,norm_neg] at hb
  have hnear := normal_variation (L := L) (k := 8 * Real.sqrt (chartSecondFundamentalSq F basis x))
    (c := c) hX hd (by simpa only [L,comp_apply,X,h0] using hb)
    (by simpa only [X,h0] using hc) (by simpa only [X,h0] using hr)
    (by simpa only [L,comp_apply,X,h0] using ht) (by simpa only [L,comp_apply,X,h0,K,chartRangeProjection] using hn)
  have hm : ∀ᶠ t in 𝓝[>] (0 : ℝ), ψ t ∈ W :=
    (hψ.continuousAt.eventually (show ∀ᶠ z in 𝓝 (ψ 0), z ∈ W by rwa [h0])).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨t,hw',hdec,hinc⟩ := (hm.and hnear).exists
  refine ⟨ψ t,hw',?_,?_⟩
  · simpa only [X,h0] using hdec
  · simpa only [L,comp_apply,X,h0,K,chartRangeProjection] using hinc

namespace EmbeddedShrinkerChartAtlas

open scoped ContDiff Manifold
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)

variable (A : EmbeddedShrinkerChartAtlas E)

/-- Length of the component of the centered position normal to the sheet,
even when other sheets go through the same ambient point. -/
@[expose] public noncomputable def annularNormalHeight (q : E) (x : A.manifold) : ℝ :=
  ‖(TauCeti.normalSubspace IP A.immersion x).starProjection (A.immersion x - q)‖

private theorem normalHeight_chart (q : E) (x y : A.manifold)
    (hy : y ∈ (chartAt Plane x).source) :
    let F := A.G (A.chosenIdx x)
    let z := chartAt Plane x y
    A.immersion y = F z ∧
    A.annularNormalHeight q y = ‖(F z - q) - chartRangeProjection F z (F z - q)‖ := by
  intro F z
  let i := A.chosenIdx x
  have hz : z ∈ A.V i := by
    rw [← A.sheetChart_target i]
    exact (chartAt Plane x).map_source hy
  have he : (A.immersion ∘ (extChartAt IP x).symm) =ᶠ[𝓝 z] F := by
    filter_upwards [(A.isOpen_V i).mem_nhds hz] with w hw
    exact atlas_immersion_comp_sheetChart_symm A i hw
  have hval : A.immersion y = F z := by
    rw [← he.eq_of_nhds]
    exact congrArg A.immersion ((chartAt Plane x).left_inv hy).symm
  have hd : DifferentiableAt ℝ F z :=
    ((A.smooth i).contDiffAt ((A.isOpen_V i).mem_nhds hz)).differentiableAt (by simp)
  have hn := TauCeti.normalSubspace_eq_of_mem_source (I := IP) (x := x) (y := y)
    (f := A.immersion) (by rwa [extChartAt_source]) (hd.congr_of_eventuallyEq he)
  change TauCeti.normalSubspace IP A.immersion y =
    (fderiv ℝ (A.immersion ∘ (extChartAt IP x).symm) z).rangeᗮ at hn
  rw [he.fderiv_eq] at hn
  refine ⟨hval,?_⟩
  rw [annularNormalHeight, congrArg (fun K : Submodule ℝ E ↦ K.starProjection) hn, hval,
    Submodule.starProjection_orthogonal_val]
  rfl

private theorem continuous_normalHeight (q : E) : Continuous (A.annularNormalHeight q) := by
  rw [continuous_iff_continuousAt]
  intro x
  let i := A.chosenIdx x
  let e := chartAt Plane x
  have hx := mem_chart_source Plane x
  have hz : e x ∈ A.V i := by
    rw [← A.sheetChart_target i]
    exact e.map_source hx
  have he : ContinuousAt e x := e.continuousAt hx
  have hF : ContinuousAt (A.G i ∘ e) x :=
    ((A.smooth i).continuousOn.continuousAt ((A.isOpen_V i).mem_nhds hz)).comp he
  have hp : ContinuousAt (chartRangeProjection (A.G i) ∘ e) x :=
    ((contDiffOn_chartRangeProjection (A.isOpen_V i) ((A.smooth i).of_le (by simp))
      (fun _ hw ↦ regular_immersion_fderiv_injective A i hw)).continuousOn.continuousAt
        ((A.isOpen_V i).mem_nhds hz)).comp he
  have hd := hF.sub (continuousAt_const (y := q))
  apply (hd.sub (hp.clm_apply hd)).norm.congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  exact (A.normalHeight_chart q x y hy).2

/-- The moving normal height on a radial component with minimum distance
`a`. Radial critical points at the minimum are allowed. -/
public theorem normalHeight_le_from_minimum
    {q : E} {V : Set A.manifold} {η a : ℝ} (hη : 0 ≤ η)
    (ha : 0 ≤ a) (hlo : ∀ y ∈ V, a ≤ ‖A.immersion y - q‖)
    (ho : IsOpen V)
    (hproper : ∀ x ∈ V, ∀ a > 0, IsCompact
      {y ∈ V | ‖A.immersion y - q‖ ∈ Icc a ‖A.immersion x - q‖})
    (hreg : ∀ y ∈ V, a < ‖A.immersion y - q‖ →
      letI : ChartedSpace ℂ A.manifold := atlasChartedSpaceComplex A
      mfderiv IC 𝓘(ℝ) (atlasRadialSq A q) y ≠ 0)
    (hcurv : ∀ y ∈ V, let i := A.chosenIdx y
      Real.sqrt (chartSecondFundamentalSq (A.G i) basis (A.sheetChart i y)) *
        ‖A.immersion y - q‖ ≤ η) :
    ∀ x ∈ V, A.annularNormalHeight q x ≤ a + 8 * η * (‖A.immersion x - q‖ - a) := by
  intro x hx
  let ρ (y : A.manifold) := ‖A.immersion y - q‖
  have hρ (y) : A.annularNormalHeight q y ≤ ρ y :=
    (TauCeti.normalSubspace IP A.immersion y).norm_starProjection_apply_le _
  change A.annularNormalHeight q x ≤ a + 8 * η * (ρ x - a)
  by_contra! hbad
  have hrx : 0 < ρ x - a := by
    have hx' : a ≤ ρ x := hlo x hx
    change a + 8 * η * (ρ x - a) < _ at hbad
    rcases hx'.eq_or_lt with he | ht
    · exfalso
      rw [he,sub_self,mul_zero,add_zero] at hbad
      exact hbad.not_ge (hρ x)
    · exact sub_pos.mpr ht
  have hdiv : 8 * η < (A.annularNormalHeight q x - a) / (ρ x - a) :=
    (lt_div_iff₀ hrx).mpr (by linarith only [hbad])
  obtain ⟨c,hc,hcx⟩ := exists_between hdiv
  have hc1 : c < 1 := hcx.trans_le ((div_le_iff₀ hrx).mpr (by linarith only [hρ x]))
  have hc0 : 0 < c := lt_of_le_of_lt (by positivity) hc
  let B (y : A.manifold) := A.annularNormalHeight q y - c * ρ y
  have hB (y) : B y ≤ ρ y := (sub_le_self _ (mul_nonneg hc0.le (norm_nonneg _))).trans (hρ y)
  have hcB : Continuous B := (A.continuous_normalHeight q).sub
    (continuous_const.mul (A.continuous_immersion.sub continuous_const).norm)
  have hbx : (1-c) * a < B x := by
    unfold B
    linarith only [(lt_div_iff₀ hrx).mp hcx]
  have hb : 0 < B x := (mul_nonneg (sub_nonneg.mpr hc1.le) ha).trans_lt hbx
  obtain ⟨y,⟨hy,_,hyx⟩,hymax⟩ := (hproper x hx (B x) hb).exists_isMaxOn
    ⟨x,hx,hB x,le_rfl⟩ hcB.continuousOn
  have hxy : B x ≤ B y := hymax (show x ∈ {z ∈ V | ρ z ∈ Icc (B x) (ρ x)} from
    ⟨hx,hB x,le_rfl⟩)
  have hny : 0 < A.annularNormalHeight q y := (hb.trans_le hxy).trans_le
    (sub_le_self _ (mul_nonneg hc0.le (norm_nonneg _)))
  let i := A.chosenIdx y
  let e := chartAt Plane y
  have he := mem_chart_source Plane y
  have ha : e y ∈ A.V i := by
    rw [← A.sheetChart_target i]
    exact e.map_source he
  obtain ⟨hval,hheight⟩ := A.normalHeight_chart q y y he
  have hya : a < ρ y := by
    apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hc1.le)
    have hh := hbx.trans_le hxy
    unfold B at hh
    linarith only [hh,hρ y]
  have hreg' := (radial_sq_mfderiv_ne_zero_iff A q y).mp (hreg y hy hya)
  have hk := hcurv y hy
  rw [hval] at hreg' hk
  rw [hheight] at hny
  have hw : e.target ∩ e.symm ⁻¹' V ∈ 𝓝 (e y) := by
    have hmem := e.map_source he
    exact inter_mem (e.open_target.mem_nhds hmem) ((e.symm.continuousAt hmem).preimage_mem_nhds
      (ho.mem_nhds (by rwa [e.left_inv he])))
  obtain ⟨z,⟨hz,hzV⟩,hzlt,hzinc⟩ := exists_smaller_radius_larger_normal_excess (A.isOpen_V i)
    ((A.smooth i).of_le (by simp)) (fun _ hv ↦ regular_immersion_fderiv_injective A i hv)
    ha hreg' (c := c) (by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hk (by norm_num : (0:ℝ) ≤ 8)).trans_lt hc)
    hny hw
  obtain ⟨hzval,hzheight⟩ := A.normalHeight_chart q y (e.symm z) (e.map_target hz)
  have hze : chartAt Plane y (e.symm z) = z := e.right_inv hz
  rw [hze] at hzval hzheight
  have hlt : ρ (e.symm z) < ρ y := by unfold ρ; rw [hzval,hval]; exact hzlt
  have hinc : B y < B (e.symm z) := by
    unfold B ρ
    rw [hheight,hzheight,hval,hzval]
    exact hzinc
  exact hinc.not_ge (hymax (show e.symm z ∈ {w ∈ V | ρ w ∈ Icc (B x) (ρ x)} from
    ⟨hzV, hxy.trans (hinc.le.trans (hB _)), hlt.le.trans hyx⟩))

/-- On a proper regular piece of the punctured preimage, scale-invariant
curvature control implies quantitative radiality at *every* point. Only closed
bands away from zero need to be compact. There is no shrinkage of the outer
radius, no initial tangent cone, and no dependence on a covering degree. -/
public theorem annularNormalHeight_le_of_radialSq_regular
    {q : E} {V : Set A.manifold} {η : ℝ} (hη : 0 ≤ η)
    (ho : IsOpen V)
    (hproper : ∀ x ∈ V, ∀ a > 0, IsCompact
      {y ∈ V | ‖A.immersion y - q‖ ∈ Icc a ‖A.immersion x - q‖})
    (hreg : ∀ y ∈ V, letI : ChartedSpace ℂ A.manifold := atlasChartedSpaceComplex A
      mfderiv IC 𝓘(ℝ) (atlasRadialSq A q) y ≠ 0)
    (hcurv : ∀ y ∈ V, let i := A.chosenIdx y
      Real.sqrt (chartSecondFundamentalSq (A.G i) basis (A.sheetChart i y)) *
        ‖A.immersion y - q‖ ≤ η) :
    ∀ x ∈ V, A.annularNormalHeight q x ≤ 8 * η * ‖A.immersion x - q‖ := by
  simpa using A.normalHeight_le_from_minimum (q := q) hη (a := 0) le_rfl
    (fun _ _ ↦ norm_nonneg _) ho hproper (fun y hy _ ↦ hreg y hy) hcurv

end EmbeddedShrinkerChartAtlas

/-- The projected direction on a sphere about `q`. For winding we take `P` to be
a fixed two-plane, not the varying tangent plane. -/
@[expose] public noncomputable def projectedLevelDirection (P : Submodule ℝ E) (q z : E) : E :=
  ‖P.starProjection (z - q)‖⁻¹ • P.starProjection (z - q)

private theorem projection_lower_sq {P : Submodule ℝ E} {u : E} {δ : ℝ}
    (h : ‖Pᗮ.starProjection u‖ ≤ δ * ‖u‖) :
    (1 - δ ^ 2) * ‖u‖ ^ 2 ≤ ‖P.starProjection u‖ ^ 2 := by
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow] at hsq
  linarith only [hsq,P.norm_sq_eq_add_norm_sq_starProjection u]

/-- Angular transversality with quadratic speed error on actual level curves.
`N` is the normal space at the marked point. If the radial normal component
and tilt to `P` are small, the projection avoids the origin and its normalized
velocity has almost the full speed divided by the radius. -/
public theorem projectedLevelDirection_speed_sq
    {P N : Submodule ℝ E} {γ : ℝ → E} {q v : E} {α β : ℝ}
    (hγ : HasDerivAt γ v 0) (hr : γ 0 ≠ q)
    (hlevel : ∀ᶠ t in 𝓝 (0 : ℝ), ‖γ t - q‖ = ‖γ 0 - q‖)
    (htan : N.starProjection v = 0)
    (ha : 0 ≤ α) (hn : ‖N.starProjection (γ 0 - q)‖ ≤ α * ‖γ 0 - q‖)
    (htilt : ‖Pᗮ.starProjection - N.starProjection‖ ≤ β) (hs : α + β < 1) :
    P.starProjection (γ 0 - q) ≠ 0 ∧
      let ω := ‖γ 0 - q‖ * ‖deriv (projectedLevelDirection P q ∘ γ) 0‖
      (1 - (α + β) ^ 2) * ‖v‖ ^ 2 ≤ ω ^ 2 ∧ (1 - (α + β) ^ 2) * ω ^ 2 ≤ ‖v‖ ^ 2 := by
  let X := γ 0 - q
  let Y := fun t ↦ P.starProjection (γ t - q)
  let Z := projectedLevelDirection P q ∘ γ
  let B := 1 - (α + β)^2
  have hb : 0 ≤ β := (norm_nonneg _).trans htilt
  have hB : 0 < B := by unfold B; nlinarith
  have hx : 0 < ‖X‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hr)
  have hl (w : E) (hw : ‖N.starProjection w‖ ≤ α * ‖w‖) : B * ‖w‖^2 ≤ ‖P.starProjection w‖^2 := by
    apply projection_lower_sq
    have h := ((Pᗮ.starProjection - N.starProjection).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right htilt (norm_nonneg _))
    rw [sub_apply] at h
    linarith only [hw,h,norm_sub_norm_le (Pᗮ.starProjection w) (N.starProjection w)]
  have hlow := hl X hn
  have hy : Y 0 ≠ 0 := by
    intro he
    change P.starProjection X = 0 at he
    rw [he, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hlow
    exact (mul_pos hB (sq_pos_of_pos hx)).not_ge hlow
  refine ⟨hy,?_⟩
  have horth : ⟪v,X⟫_ℝ = 0 := by
    have he : (fun t ↦ ‖γ t - q‖ ^ 2) =ᶠ[𝓝 (0 : ℝ)] (fun _ ↦ ‖X‖ ^ 2) := by
      filter_upwards [hlevel] with t ht using congrArg (· ^ 2) ht
    have hz := ((hγ.sub_const q).norm_sq.congr_of_eventuallyEq he.symm).unique
      (hasDerivAt_const (0 : ℝ) (‖X‖^2))
    rw [real_inner_comm]
    exact (mul_eq_zero.mp hz).resolve_left (by norm_num)
  have hY : HasDerivAt Y (P.starProjection v) 0 :=
    P.starProjection.hasFDerivAt.comp_hasDerivAt 0 (hγ.sub_const q)
  have hyn := norm_deriv_aux hY (norm_pos_iff.mpr hy)
  let a := ⟪Y 0,P.starProjection v⟫_ℝ / ‖Y 0‖
  have hny := (norm_pos_iff.mpr hy).ne'
  have hZ : HasDerivAt Z (‖Y 0‖⁻¹ • P.starProjection v + (-a / ‖Y 0‖ ^ 2) • Y 0) 0 :=
    (hyn.inv hny).smul hY
  let b := ‖Y 0‖ * (-a / ‖Y 0‖ ^ 2)
  have hvel : ‖Y 0‖ • deriv Z 0 = P.starProjection (v + b • X) := by
    rw [hZ.deriv,smul_add,smul_inv_smul₀ hny,smul_smul,map_add,map_smul]
  have hpy : ‖v + b • X‖^2 = ‖v‖^2 + ‖b • X‖^2 := by
    rw [norm_add_sq_real,real_inner_smul_right,horth,mul_zero,mul_zero,add_zero]
  have hbX : ‖b • X‖ ≤ ‖v + b • X‖ := by nlinarith [sq_nonneg ‖v‖, norm_nonneg (v + b • X)]
  have hvelL := hl (v + b • X) (by
    rw [map_add,htan,zero_add,map_smul,norm_smul]
    refine (mul_le_mul_of_nonneg_left hn (norm_nonneg b)).trans ?_
    rw [mul_left_comm, ← norm_smul]
    exact mul_le_mul_of_nonneg_left hbX ha)
  have hvelU : ‖P.starProjection (v + b • X)‖^2 ≤ ‖v‖^2 := by
    have hproj : ‖P.starProjection (v + b • X)‖ ^ 2 = ‖P.starProjection v‖ ^ 2 - a ^ 2 := by
      have hba : b * ‖Y 0‖ = -a := by unfold b; field_simp
      have hi : ⟪Y 0,P.starProjection v⟫_ℝ = a * ‖Y 0‖ := (div_mul_cancel₀ _ hny).symm
      rw [map_add,map_smul,norm_add_sq_real,real_inner_smul_right,real_inner_comm,norm_smul,
        mul_pow,Real.norm_eq_abs,sq_abs]
      change ‖P.starProjection v‖^2 + 2 * (b * ⟪Y 0,P.starProjection v⟫_ℝ) + b^2 * ‖Y 0‖^2 = _
      rw [hi,← mul_pow, mul_left_comm b a, hba]
      ring
    rw [hproj]
    exact (sub_le_self _ (sq_nonneg _)).trans
      (pow_le_pow_left₀ (norm_nonneg _) (P.norm_starProjection_apply_le v) 2)
  rw [← hvel,norm_smul,Real.norm_of_nonneg (norm_nonneg _),mul_pow] at hvelL hvelU
  change B * ‖v‖^2 ≤ (‖X‖ * ‖deriv Z 0‖)^2 ∧ B * (‖X‖ * ‖deriv Z 0‖)^2 ≤ ‖v‖^2
  rw [mul_pow,← mul_assoc]
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_left (show ‖v‖ ^ 2 ≤ ‖v + b • X‖ ^ 2 by
      rw [hpy]; exact le_add_of_nonneg_right (sq_nonneg _)) hB.le) (hvelL.trans ?_)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      (P.norm_starProjection_apply_le X) 2) (sq_nonneg _)
  · exact (mul_le_mul_of_nonneg_right hlow (sq_nonneg _)).trans hvelU

end LeanGeometry.Ilmanen1995

/-! # The normal barrier on the Theorem 1 atlas

The local centre curvature estimate needed from (23) is an explicit input.
On a regular component we keep the prescribed radius of Lemma 12, and deduce
angular transversality without assuming a sheet count. The separate small-scale
application discharges radial regularity using the existing blowup theorem.
-/

namespace LeanGeometry.Ilmanen1995

open MeasureTheory Set Metric Topology
open scoped Manifold InnerProductSpace
local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "basis" => Module.Basis.finTwoProd ℝ

private theorem isCompact_component_band {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    {U K : Set X} (ho : IsOpen U) (hk : IsCompact K) (hs : K ⊆ U) (x : X) :
    IsCompact (connectedComponentIn U x ∩ K) := by
  have he : connectedComponentIn U x ∩ K = closure (connectedComponentIn U x) ∩ K := by
    refine Subset.antisymm (inter_subset_inter_left _ subset_closure) ?_
    rintro y ⟨hy,hyk⟩
    obtain ⟨z,hzy,hzx⟩ := mem_closure_iff.mp hy _ ho.connectedComponentIn
      (mem_connectedComponentIn (hs hyk))
    exact ⟨by rw [connectedComponentIn_eq hzx, ← connectedComponentIn_eq hzy]
              exact mem_connectedComponentIn (hs hyk), hyk⟩
  rw [he]
  exact hk.inter_left isClosed_closure

namespace UnconditionalShrinkerAtlasData

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {ν : ℝ → Measure E} {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} {θ : E → ℝ} {Q : Set E}
    {B : ℝ → ℝ} {ε₀ ε R r η : ℝ} {q : E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)

/-- On every regular connected component over the prescribed `r/2`, the
one-ball curvature consequence of (23) suffices for radiality and a two-sided
angular speed estimate on every immersed level arc. Here `ε₀` is the fixed
atom threshold, `ε` the variable smallness parameter, and `η` the local
curvature cost (intended to be `C(n,D) ε ^ γ₁`). -/
public theorem component_radiality_and_angular_speed
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε₀ B)
    (hε : ε ∈ Ioc 0 ε₀) (hR : 0 < R) (hr : r ∈ Ioc 0 (ε / R))
    (hball : ball q r ⊆ ball 0 R)
    (hsmall : Λ (ball q r \ {q}) < ENNReal.ofReal (ε ^ 2))
    (hη : 0 ≤ η)
    (hlocal : ∀ y : D.atlas.manifold, ∀ s > 0, s * R ≤ ε →
      closedBall (D.atlas.immersion y) s ⊆ ball 0 R \ Q →
      Λ (closedBall (D.atlas.immersion y) s) < ENNReal.ofReal (ε ^ 2) →
      let i := D.atlas.chosenIdx y
      Real.sqrt (chartSecondFundamentalSq (D.atlas.G i) basis (D.atlas.sheetChart i y)) * s ≤ η)
    (x : D.atlas.manifold)
    (hreg : ∀ y ∈ connectedComponentIn (D.atlas.immersion ⁻¹' (ball q (r / 2) \ {q})) x,
      letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
      mfderiv IC 𝓘(ℝ) (atlasRadialSq D.atlas q) y ≠ 0) :
    ∀ y ∈ connectedComponentIn (D.atlas.immersion ⁻¹' (ball q (r / 2) \ {q})) x,
      D.atlas.annularNormalHeight q y ≤ 16 * η * ‖D.atlas.immersion y - q‖ ∧
      ∀ (P : Submodule ℝ E) (β : ℝ),
        ‖Pᗮ.starProjection - (TauCeti.normalSubspace IP D.atlas.immersion y).starProjection‖ ≤ β →
        16 * η + β < 1 →
        ∀ (γ : ℝ → E) (u : Plane), γ 0 = D.atlas.immersion y →
          let v : E := (mfderiv IP 𝓘(ℝ, E) D.atlas.immersion y : Plane →L[ℝ] E) u
          HasDerivAt γ v 0 → (∀ᶠ t in 𝓝 (0 : ℝ), ‖γ t - q‖ = ‖γ 0 - q‖) →
          P.starProjection (γ 0 - q) ≠ 0 ∧
          let ω := ‖γ 0 - q‖ * ‖deriv (projectedLevelDirection P q ∘ γ) 0‖
          (1 - (16 * η + β)^2) * ‖v‖^2 ≤ ω^2 ∧ (1 - (16 * η + β)^2) * ω^2 ≤ ‖v‖^2 := by
  let f := D.atlas.immersion
  let U := f ⁻¹' (ball q (r/2) \ {q})
  let V := connectedComponentIn U x
  have hsub : V ⊆ U := connectedComponentIn_subset U x
  have haway : ball q r \ {q} ⊆ Qᶜ := by
    intro z hz hzQ
    rw [hQ.1] at hzQ
    exact hsmall.not_ge ((ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hε.1.le hε.2 2)).trans
      (le_trans hzQ (measure_mono (singleton_subset_iff.mpr hz))))
  have hu : IsOpen U := (isOpen_ball.sdiff isClosed_singleton).preimage D.atlas.continuous_immersion
  let : LocallyPathConnectedSpace D.atlas.manifold :=
    ChartedSpace.locallyPathConnectedSpace Plane D.atlas.manifold
  have hproper : ∀ y ∈ V, ∀ a > 0, IsCompact {z ∈ V | ‖f z - q‖ ∈ Icc a ‖f y - q‖} := by
    intro y hy a ha
    let K := closedBall q ‖f y - q‖ \ ball q a
    have hK : IsCompact K := (isCompact_closedBall _ _).diff isOpen_ball
    have hr' : ‖f y - q‖ < r / 2 := by rw [← dist_eq_norm]; exact (hsub hy).1
    have hk : K ⊆ ball q (r/2) \ {q} := fun z hz ↦
      ⟨closedBall_subset_ball hr' hz.1, fun h ↦ hz.2 ((mem_singleton_iff.mp h).symm ▸ mem_ball_self ha)⟩
    have ha' : K ⊆ Qᶜ := hk.trans ((sdiff_subset_sdiff_left
      (ball_subset_ball (half_le_self hr.1.le))).trans haway)
    have hc := isCompact_component_band hu (D.isCompact_preimage K hK ha') (preimage_mono hk) x
    have he : {z ∈ V | ‖f z - q‖ ∈ Icc a ‖f y - q‖} = V ∩ f ⁻¹' K := by
      ext z
      simp only [mem_ofPred_eq,mem_inter_iff,mem_preimage,K,mem_sdiff,mem_closedBall,
        mem_ball,dist_eq_norm,not_lt,mem_Icc,and_comm]
    rw [he]
    exact hc
  have hcurv (y) (hy : y ∈ V) : let i := D.atlas.chosenIdx y
      Real.sqrt (chartSecondFundamentalSq (D.atlas.G i) basis (D.atlas.sheetChart i y)) *
        ‖f y - q‖ ≤ 2 * η := by
    let d := ‖f y - q‖
    have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr (hsub hy).2)
    have hdy : d < r/2 := by unfold d; rw [← dist_eq_norm]; exact (hsub hy).1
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
  intro y hy
  have hn := D.atlas.annularNormalHeight_le_of_radialSq_regular (q := q) (η := 2 * η)
    (by positivity) hu.connectedComponentIn hproper hreg hcurv y hy
  rw [← mul_assoc, show (8:ℝ) * 2 = 16 by norm_num] at hn
  refine ⟨hn,?_⟩
  intro P β ht hs γ u hγ v hd hl
  let N := TauCeti.normalSubspace IP D.atlas.immersion y
  have hv : N.starProjection v = 0 := by
    have he := (TauCeti.mem_normalSubspace_iff.mp (N.starProjection_apply_mem v)) u
    change ⟪N.starProjection v,v⟫_ℝ = 0 at he
    have hp : N.starProjection (N.starProjection v) = N.starProjection v :=
      Submodule.starProjection_eq_self_iff.mpr (N.starProjection_apply_mem _)
    rw [← hp,N.inner_starProjection_left_eq_right,real_inner_self_eq_norm_sq] at he
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp he)
  exact projectedLevelDirection_speed_sq hd (hγ.symm ▸ (show f y ≠ q from (hsub hy).2)) hl hv
    (by positivity : 0 ≤ (16:ℝ) * η) (by rw [hγ]; exact hn) ht hs

open scoped ContDiff

variable [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M] [Nonempty M]
    [Λ.Regular] {F : ℝ × M → E} {μ : ℝ → Measure M} {y₀ : E} {T : ℝ}
    {m : ℝ → Measure E} {k t : ℕ → ℝ} {A : Set E} {τ : A → SurfacePlane E}
    {P₀ : ℝ → E → SurfacePlane E} {d C : ℝ}

/-- At a concentration point the blowup theorem supplies the regularity
needed by the barrier for sufficiently small radii. Conditional only on the
local centre curvature estimate in addition to the blowup data and parameter
bounds, every regular arc in such a level has nonstationary projected direction
when the reference plane is sufficiently close. -/
public theorem exists_radius_projectedLevelDirection_deriv_ne_zero
    (h : HasIntegralGaussianBlowup m y₀ T ν W A θ τ P₀ d)
    (hsel : HasGaussianBlowupSelection F μ y₀ T k t S W (ν (-1)) Λ C B)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε₀ B)
    (hq : q ∈ Q) (hε : ε ∈ Ioc 0 ε₀) (hqR : ‖q‖ < R)
    (hη : 0 ≤ η) (hηs : 16 * η < 1)
    (hlocal : ∀ y : D.atlas.manifold, ∀ s > 0, s * R ≤ ε →
      closedBall (D.atlas.immersion y) s ⊆ ball 0 R \ Q →
      Λ (closedBall (D.atlas.immersion y) s) < ENNReal.ofReal (ε ^ 2) →
      let i := D.atlas.chosenIdx y
      Real.sqrt (chartSecondFundamentalSq (D.atlas.G i) basis (D.atlas.sheetChart i y)) * s ≤ η) :
    ∃ δ > 0, ∀ y : D.atlas.manifold, D.atlas.immersion y ∈ ball q δ \ {q} →
      D.atlas.annularNormalHeight q y ≤ 16 * η * ‖D.atlas.immersion y - q‖ ∧
      ∀ (P : Submodule ℝ E),
        ‖Pᗮ.starProjection - (TauCeti.normalSubspace IP D.atlas.immersion y).starProjection‖ ≤
          (1 - 16 * η) / 2 →
        ∀ (γ : ℝ → E) (u : Plane), γ 0 = D.atlas.immersion y → u ≠ 0 →
          HasDerivAt γ ((mfderiv IP 𝓘(ℝ, E) D.atlas.immersion y : Plane →L[ℝ] E) u) 0 →
          (∀ᶠ s in 𝓝 (0 : ℝ), ‖γ s - q‖ = ‖γ 0 - q‖) →
          P.starProjection (γ 0 - q) ≠ 0 ∧ deriv (projectedLevelDirection P q ∘ γ) 0 ≠ 0 := by
  obtain ⟨s,his,_⟩ := exists_pairwise_disjoint_double_isolating_radii D hQ.2.2.2.2.1 Λ hε.1
  obtain ⟨hs,hiso,_,hm,_⟩ := his q hq
  obtain ⟨a,ha,hreg⟩ := unconditional_exists_radialSq_regular_radius_at_concentration_point
    h hsel hQ D hq hs hiso
  have hR := (norm_nonneg q).trans_lt hqR
  let r := min a (min (ε / R) (R - ‖q‖))
  have hr : 0 < r := lt_min ha.1 (lt_min (div_pos hε.1 hR) (sub_pos.mpr hqR))
  have hra : r ≤ a := min_le_left _ _
  have hre : r ≤ ε / R := (min_le_right _ _).trans (min_le_left _ _)
  have hrr : r ≤ R - ‖q‖ := (min_le_right _ _).trans (min_le_right _ _)
  have hb : ball q r ⊆ ball 0 R := by
    intro z hz
    rw [mem_ball] at hz ⊢
    linarith [dist_triangle z q 0,dist_zero_right q]
  have hm' : Λ (ball q r \ {q}) < ENNReal.ofReal (ε^2) :=
    (measure_mono (sdiff_subset_sdiff_left (ball_subset_ball (show r ≤ 2 * s q by
      linarith [ha.2])))).trans_lt hm
  refine ⟨r/2,half_pos hr,?_⟩
  intro y hy
  obtain ⟨hn,hv⟩ := D.component_radiality_and_angular_speed hQ hε hR ⟨hr,hre⟩ hb hm'
    hη hlocal y (fun z hz ↦ hreg z (sdiff_subset_sdiff_left
      (ball_subset_ball (show r/2 ≤ 2*a by linarith)) (connectedComponentIn_subset
        (D.atlas.immersion ⁻¹' (ball q (r / 2) \ {q})) y hz)))
    y (mem_connectedComponentIn hy)
  refine ⟨hn,?_⟩
  intro P ht γ u hg hu hd hl
  obtain ⟨hne,hlow,_⟩ := hv P _ ht (by linarith) γ u hg hd hl
  refine ⟨hne,fun hz ↦ ?_⟩
  let L : Plane →L[ℝ] E := mfderiv IP 𝓘(ℝ,E) D.atlas.immersion y
  have hL : L u ≠ 0 := fun he ↦ hu (D.atlas.injective_mfderiv_immersion y
    (show L u = L 0 by rw [map_zero,he]))
  have hpos : 0 < (1 - (16 * η + (1 - 16 * η) / 2)^2) * ‖L u‖^2 :=
    mul_pos (by nlinarith) (sq_pos_of_pos (norm_pos_iff.mpr hL))
  rw [hz,norm_zero,mul_zero,zero_pow (by decide : 2 ≠ 0)] at hlow
  exact hpos.not_ge hlow

end UnconditionalShrinkerAtlasData

end LeanGeometry.Ilmanen1995
