module

public import LeanGeometry.Ilmanen1995.ConeInterior
public import LeanGeometry.Ilmanen1995.ConeAreaBound
import all LeanGeometry.Ilmanen1995.ConeInterior
import all LeanGeometry.Ilmanen1995.ConeReciprocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Cone control for fixed test balls on almost every cut -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set MeasureTheory Topology
open scoped ContDiff InnerProductSpace ENNReal Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

namespace ProperImmersedSurfaceSlice

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {S : ProperImmersedSurfaceSlice M E} {y : E} (K : S.RadialCoareaKernel y 1)
    [BorelSpace M] [T2Space M]

local notation "J" => Ioo (1:ℝ) 2
local notation "rad" => fun x : M ↦ ‖S.position x-y‖
local notation "shell" => (rad) ⁻¹' J
local notation "outer" => S.position ⁻¹' Metric.closedBall y 2

variable [SecondCountableTopology M] [IsManifold IP ∞ M] [MeasurableSpace E] [BorelSpace E]
    {r b d ε δ : ℝ}

local notation "cone" => fun (z : E) (x : M) ↦
  |⟪K.gradient x,S.position x-z⟫_ℝ| / (‖K.gradient x‖ * ‖S.position x-z‖^2)

private theorem fixed_cone_ae (z : E) (hb : 0 < b) :
    ∀ᵐ r ∂volume.restrict J, ∀ A Z : Set M, IsCompact A → IsCompact Z → Disjoint A Z →
      S.position ⁻¹' Metric.closedBall y r = A ∪ Z →
      ∀ {ε δ : ℝ}, 0 < ε → ε ≤ 1 → δ ≤ 1 →
      (∫ x in A, ‖S.meanCurvature x‖^2 ∂S.area) ≤ 2*ε^2 →
      z ∈ Metric.ball y r →
      IntegrableOn ((cone) z) A (K.exteriorSlice r) →
      (∫ x in A, (cone) z x ∂K.exteriorSlice r) ≤ 2 * Real.pi + δ →
      S.area.real (A ∩ S.position ⁻¹' Metric.ball z b) ≤
        (Real.pi + δ/2 + 6*ε) * b^2 := by
  let u (n : ℕ) := 1/((n:ℝ)+1)
  have hu (n : ℕ) : 0 < u n := by unfold u; positivity
  have ht : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [ae_all_iff.mpr (fun n ↦ cone_reciprocal_ae K z hb (hu n))] with r hr
  intro A Z ha hz hd he ε δ hε hε' hδ hcurv hzy hi hcone
  let m := S.area.real (A ∩ S.position ⁻¹' Metric.ball z b)
  let e := ∫ x in A, ‖S.meanCurvature x‖^2 ∂S.area
  have hle (n : ℕ) : (2-ε) * (1/(b^2 + u n)) * m -
      (4*u n*S.area.real A + e/(4*ε)) ≤ 2*Real.pi + δ :=
    (cone_mass_lower (S := S) z ha hb (hu n) hε hε').trans
      ((hr n A Z ha hz hd he hzy hi).trans hcone)
  have hlim : Tendsto (fun n ↦ (2-ε)*(1/(b^2 + u n))*m - (4*u n*S.area.real A + e/(4*ε)))
      atTop (𝓝 ((2-ε)*(1/(b^2 + 0))*m - (4*0*S.area.real A + e/(4*ε)))) :=
    ((tendsto_const_nhds.mul (tendsto_const_nhds.div (tendsto_const_nhds.add ht)
      (by positivity))).mul tendsto_const_nhds).sub
      (((tendsto_const_nhds.mul ht).mul tendsto_const_nhds).add tendsto_const_nhds)
  have h := le_of_tendsto hlim (Eventually.of_forall hle)
  rw [add_zero,mul_zero,zero_mul,zero_add,one_div,mul_assoc,inv_mul_eq_div] at h
  have he' : e / (4*ε) ≤ ε/2 := by
    rw [div_le_iff₀ (by positivity)]
    exact hcurv.trans (by apply le_of_eq; ring)
  exact (div_le_iff₀ (sq_pos_of_pos hb)).mp
    (cone_constant hε hε' hδ (t := m/b^2) (by linarith only [h,he']))

end ProperImmersedSurfaceSlice
end LeanGeometry.Ilmanen1995
