module

public import LeanGeometry.Ilmanen1995.OpenMaterialMassRatio
public import LeanGeometry.Ilmanen1995.ImmersedSurfaceAreaMultiplicity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! # Local multiplicity and an exclusion criterion for self-intersections -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set MeasureTheory Topology
open scoped ContDiff InnerProductSpace Manifold ENNReal

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

namespace ProperImmersedSurfaceSlice

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [BorelSpace M] [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {S : ProperImmersedSurfaceSlice M E}

variable {U : Set M} {y : E} {s R d η : ℝ}

local notation "B" => fun r ↦ U ⊓ (S.position ⁻¹' Metric.ball y r)
local notation "K" => U ⊓ (S.position ⁻¹' Metric.closedBall y R)
local notation "energy" => (∫ x in (B) R, ‖S.meanCurvature x‖^2 ∂S.area)

/-- A near-unit lower bound per material preimage inside an open portion,
with the L² mean curvature error from that portion only. -/
public theorem local_multiplicity_bound
    (hU : IsOpen U) (hK : IsCompact K) (hR : 0 < R)
    (hη : 0 < η) (hη' : η ≤ 1) :
    (1-η) * (Real.pi * (Nat.card ↥(U ∩ S.position ⁻¹' {y}) : ℝ)) ≤
      S.area.real ((B) R) / R^2 + energy / (16*η) := by
  have hD := S.tendsto_normalized_mass_on_open y hU hR hK
  apply le_of_tendsto (tendsto_const_nhds.mul (tendsto_const_nhds.mul hD))
  filter_upwards [Ioo_mem_nhdsGT hR] with s hs
  rw [show Real.pi * (S.area.real ((B) s) / (Real.pi*s^2)) = S.area.real ((B) s) / s^2 by
    field_simp [Real.pi_ne_zero]]
  exact mass_ratio_on_open hU hK hs.1 hs.2.le hη hη'

omit [BorelSpace M] [T2Space M] [FiniteDimensional ℝ E]
    [SecondCountableTopology M] [IsManifold IP ∞ M] [MeasurableSpace E] [BorelSpace E] in
private theorem card_ge_two_of_collision {x z : M} (hx : x ∈ U) (hz : z ∈ U)
    (hne : x ≠ z) (he : S.position z = S.position x) :
    (2 : ℝ) ≤ (Nat.card ↥(U ∩ S.position ⁻¹' {S.position x}) : ℝ) := by
  let A := U ∩ S.position ⁻¹' {S.position x}
  let := ((S.finite_position_fiber (S.position x)).subset (show A ⊆ _ from
    inter_subset_right)).to_subtype
  have h₁ : (⟨x,hx,rfl⟩ : A) ≠ ⟨z,hz,he⟩ := fun h ↦ hne (congrArg Subtype.val h)
  let := Fintype.ofFinite A
  have h : 1 < Nat.card A := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card_iff_nontrivial.mpr ⟨⟨_,_,h₁⟩⟩
  exact_mod_cast (show 2 ≤ Nat.card A from h)

/-- A mass and curvature criterion excluding any double point in a
specified portion, including tangential and transverse coincidences. -/
public theorem injOn_of_local_mass_bound
    {V : Set M} (hU : IsOpen U) (hV : V ⊆ U) (hη : 0 < η) (hη' : η ≤ 1)
    (hb : ∀ x ∈ V, ∃ r > 0, IsCompact (U ∩ S.position ⁻¹' Metric.closedBall (S.position x) r) ∧
      S.area.real (U ∩ S.position ⁻¹' Metric.ball (S.position x) r) / r^2 +
        (∫ z in U ∩ S.position ⁻¹' Metric.ball (S.position x) r,
          ‖S.meanCurvature z‖^2 ∂S.area) / (16*η) < (1-η)*(Real.pi*2)) :
    InjOn S.position V := by
  intro x hx z hz he
  by_contra hne
  obtain ⟨r,hr,hK,hx'⟩ := hb x hx
  have hc := card_ge_two_of_collision (hV hx) (hV hz) hne he.symm
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc Real.pi_nonneg)
    (sub_nonneg.mpr hη')).trans (local_multiplicity_bound hU hK hr hη hη'))) hx'

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
