module

public import LeanGeometry.Ilmanen1995.CenteredChartEquation
import all LeanGeometry.Ilmanen1995.ChartHolderAlgebra
import all LeanGeometry.Ilmanen1995.MixedSurfaceDifferences
import all LeanGeometry.Ilmanen1995.FrozenChartMetric
import all LeanGeometry.Ilmanen1995.DifferentiatedChartHolder
import all LeanGeometry.Ilmanen1995.VectorChartRegularity
import all LeanGeometry.Ilmanen1995.InteriorChartRegularity
import all LeanGeometry.Ilmanen1995.InteriorChartDifferences
import all LeanGeometry.Ilmanen1995.FrozenChartEquation
import all LeanGeometry.Ilmanen1995.FrozenChartVariation
import all LeanGeometry.Ilmanen1995.CenteredChartEquation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Hölder control of the frozen flux and source errors -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set
open scoped ContDiff NNReal Topology

namespace SurfaceSchauder

open MeasureTheory
open scoped InnerProductSpace

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1,0), (0,1)] : Fin 2 → Plane)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {V : Set Plane} {a : ℝ} {u : Plane → ℝ} {G : Plane → E} {n : ℕ}
local notation "Coeffs" => Fin 2 → Fin 2 → ℝ
local notation "Dual" => Plane →L[ℝ] ℝ

variable {F : Plane → Plane →L[ℝ] E} {q : Plane → ℝ} {b : Plane → Plane → ℝ}
    {x p : Plane} {L : Plane →L[ℝ] E}

private theorem centered_error_bound {A : Plane → Coeffs} {s B C D α β : ℝ}
    (hs : 0 < s) (hs' : s ≤ 1) (hB : 0 < B) (hC : 0 < C)
    (hD : 0 < D) (hq : D ≤ q x) (ha : a-1 ≤ α+β)
    (hA : ‖A p - A x‖ ≤ B*s^α) (hu : ‖fderiv ℝ u p - fderiv ℝ u x‖ ≤ C*s^β)
    (i : Fin 2) :
    ‖frozenError A q u x i p‖ ≤ (2*B*C/D)*s^(a-1) := by
  have hq' := hD.trans_le hq
  unfold frozenError
  rw [norm_div,Real.norm_of_nonneg hq'.le]
  refine (div_le_div_of_nonneg_right (contract_bound _ _ _) hq'.le).trans ?_
  rw [norm_sub_rev (A x)]
  calc
    _ ≤ (2 * (B*s^α) * (C*s^β)) / D := by gcongr
    _ = (2*B*C/D)*s^(α+β) := by rw [Real.rpow_add hs]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hs hs' ha) (by positivity)

omit [FiniteDimensional ℝ E] in
private theorem CenteredEquation.frozen_near (he : CenteredEquation V u q F b)
    (ho : IsOpen V) (hu : ContDiffOn ℝ 1 u V)
    (hc : ContinuousOn (fun y ↦ coefficients (q y) (F y)) V)
    (hb : ∀ x ∈ V, ContinuousOn (b x) V)
    (hp : p ∈ V) (hq : 0 < q p) (hq' : ContinuousAt q p) (hF : ContinuousAt F p)
    {B : ℝ} (hB : 0 < B) (hl : ∀ x ∈ V, Injective (F x) ∧ ∀ z, ‖z‖ ≤ B*‖F x z‖)
    {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (ha : a-1 ≤ α+β) (ha' : a-2 ≤ γ)
    (h1 : LocalHolder (fun y ↦ coefficients (q y) (F y)) p α)
    (h2 : LocalHolder (fderiv ℝ u) p β) (h3 : LocalHolder (uncurry b) (p,p) γ) :
    FrozenNear u F p a := by
  obtain ⟨C₁,h₁,R₁,r₁,he₁⟩ := h1.balls hα
  obtain ⟨C₂,h₂,R₂,r₂,he₂⟩ := h2.balls hβ
  obtain ⟨C₃,h₃,R₃,r₃,he₃⟩ := h3.balls hγ
  let D := q p/2
  have hd := half_pos hq
  let R := min (min R₁ R₂) (min R₃ 1)
  refine ⟨V,ho.mem_nhds hp,ho,hu,hF,B,hB,max (2*C₁*C₂/D) (C₃/D),by unfold D; positivity,
    R,by unfold R; positivity,?_⟩
  filter_upwards [ho.mem_nhds hp,hq'.eventually (lt_mem_nhds (half_lt_self hq)),
    he₁,he₂,(continuous_id.prodMk continuous_id).continuousAt.eventually he₃] with
    x hx hdx e₁ e₂ e₃
  have hdx' : D ≤ q x := le_of_lt hdx
  have hqx : 0 < q x := hd.trans_le hdx'
  refine ⟨(hl _ hx).1,(hl _ hx).2,_,_,_,he.freeze ho hu hc (hb x hx) hx hqx,?_⟩
  intro s hs z hz
  have hs' := hs.2
  simp only [R,le_min_iff] at hs'
  constructor
  · intro i
    refine (centered_error_bound (A := fun y ↦ coefficients (q y) (F y)) (x := x) (p := z)
      (α := α) (β := β) (u := u) (q := q) hs.1 hs'.2.2 h₁ h₂ hd hdx' ha
      (e₁ s ⟨hs.1,hs'.1.1⟩ z hz) (e₂ s ⟨hs.1,hs'.1.2⟩ z hz) i).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hs.1.le _)
  · have hz' : (x,z) ∈ Metric.closedBall (x,x) s := by
      rw [Metric.mem_closedBall,Prod.dist_eq]
      exact max_le (by simpa using hs.1.le) hz
    have hle : ‖b x z - b x x‖ ≤ C₃*s^γ := e₃ s ⟨hs.1,hs'.2.1⟩ _ hz'
    rw [norm_div,Real.norm_of_nonneg hqx.le]
    have hpos := hs.1
    have hD : 0 < D := hd
    refine le_trans (b := C₃*s^γ / D) (by gcongr) ?_
    rw [mul_div_right_comm]
    exact mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow_of_exponent_ge hs.1 hs'.2.2 ha')
      (Real.rpow_nonneg hs.1.le _) (le_trans (div_nonneg h₃.le hd.le) (le_max_right _ _))

end SurfaceSchauder

end LeanGeometry.Ilmanen1995
