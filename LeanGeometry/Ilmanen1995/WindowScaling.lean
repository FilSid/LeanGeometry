module

public import LeanGeometry.Ilmanen1995.WindowEmbedding
import all LeanGeometry.Ilmanen1995.CoveringMaterialCut
import all LeanGeometry.Ilmanen1995.ScaledRegularCut
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Transporting a whole embedded cut through a change of scale -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Filter Function Set MeasureTheory Topology Metric
open scoped ContDiff ENNReal Manifold

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M] [BorelSpace M]
    [MeasurableSpace E] [BorelSpace E] {S : ProperImmersedSurfaceSlice M E}
    {y : E} {a r η : ℝ} {n : ℕ} {ha : 0 < a}

local notation "Z" => S.parabolicZoom y ha

private theorem window_cut_unzoom (h : (Z).IsCoveringMaterialCut 0 1 r n) :
    S.IsCoveringMaterialCut y a (a*r) n := by
  obtain ⟨hr,hReg,hTop,hcore⟩ := h
  rw [S.zoom_closed y ha, S.zoom_sphere y ha] at hTop
  refine ⟨⟨lt_mul_of_one_lt_right ha hr.1,mul_lt_mul_of_pos_left (by linarith [hr.2]) ha⟩,
    S.zoom_regular y ha hReg,hTop,?_⟩
  intro s hs hmass
  have hsa : s / a ∈ Ioc (0:ℝ) 1 := ⟨div_pos hs.1 ha,(div_le_one ha).mpr hs.2⟩
  have hh : Real.pi*((n:ℝ)-1/8)*(s/a)^2 ≤
      (surfaceVarifoldMass (Z).varifold).real (ball 0 (s/a)) := by
    rw [(Z).surfaceVarifoldMass_eq,measureReal_def,
      Measure.map_apply (Z).proper.continuous.measurable measurableSet_ball,← measureReal_def,
      S.zoom_area y ha,mul_div_cancel₀ _ ha.ne',inv_pow,inv_mul_eq_div,div_pow,← mul_div_assoc]
    exact div_le_div_of_nonneg_right hmass (sq_nonneg _)
  have hcov := hcore _ hsa hh
  rwa [S.zoom_core_ball y ha,mul_div_cancel₀ _ ha.ne',S.zoom_closed y ha] at hcov

omit [BorelSpace E] [MeasurableSpace E] [BorelSpace M] [FiniteDimensional ℝ E] in
private theorem zoom_window_area (D : Set M) {z : E} {s : ℝ} :
    (Z).area.real (D ∩ (Z).position ⁻¹' ball (a⁻¹ • (z-y)) (s/a)) =
      a⁻¹^2 * S.area.real (D ∩ S.position ⁻¹' ball z s) := by
  have h : (Z).position ⁻¹' ball (a⁻¹ • (z-y)) (s/a) = S.position ⁻¹' ball z s := by
    ext x
    change dist (a⁻¹ • (S.position x-y)) (a⁻¹ • (z-y)) < s/a ↔ dist (S.position x) z < s
    rw [dist_eq_norm,← smul_sub,sub_sub_sub_cancel_right,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr ha.le),inv_mul_eq_div,div_lt_div_iff_of_pos_right ha,
      dist_eq_norm]
  rw [h]
  change ((ENNReal.ofReal (a⁻¹ ^ 2) • S.area) _).toReal = _
  rw [smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _)]
  rfl

/-- Component labels remain subsets of the same material surface. -/
public theorem IsWindowCut.unzoom (h : (Z).IsWindowCut 0 1 r η n) :
    S.IsWindowCut y a (a*r) η n := by
  refine ⟨window_cut_unzoom h.1,?_⟩
  have hp := h.2
  rw [S.zoom_closed y ha] at hp
  intro c
  obtain ⟨he,hb⟩ := hp c
  let u : E ≃ₜ E := (Homeomorph.subRight y).trans
    (Homeomorph.smulOfNeZero a⁻¹ (inv_ne_zero ha.ne'))
  have hfun : (materialComponent c).domRestrict S.position =
      u.symm ∘ (materialComponent c).domRestrict (Z).position :=
    funext fun x ↦ (u.symm_apply_apply (S.position x.val)).symm
  refine ⟨hfun.symm ▸ u.symm.isClosedEmbedding.comp he,?_⟩
  intro z hz b hb'
  have hz' : a⁻¹ • (z-y) ∈ closedBall (0:E) r := by
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le),
      inv_mul_le_iff₀ ha,←dist_eq_norm]
    exact hz
  have h' := hb _ hz' (b/a) ⟨div_pos hb'.1 ha,(div_le_iff₀' ha).mpr hb'.2⟩
  rw [zoom_window_area,inv_pow,inv_mul_eq_div,div_pow,← mul_div_assoc,
    div_lt_div_iff_of_pos_right (sq_pos_of_pos ha)] at h'
  exact h'

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
