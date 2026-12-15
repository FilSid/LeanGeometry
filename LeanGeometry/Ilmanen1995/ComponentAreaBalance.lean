module

public import LeanGeometry.Ilmanen1995.ComponentAreaLower
public import LeanGeometry.Ilmanen1995.ApproximationInteriorMass
import all LeanGeometry.Ilmanen1995.ComponentAreaLower
import all LeanGeometry.Ilmanen1995.MaterialComponents
import all LeanGeometry.Ilmanen1995.ApproximationInteriorMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Near-unit area of every component from simultaneous lower bounds -/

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

variable {p z : E} {r R a s δ b : ℝ} {m : ℕ}
local notation "B" => fun y t ↦ position S ⁻¹' Metric.ball y t
local notation "C" => fun y t ↦ position S ⁻¹' Metric.closedBall y t
local notation "Comp" => ConnectedComponents ((C) p r)
local notation "energy" => (∫ x in (B) p R, ‖S.meanCurvature x‖^2 ∂S.area)

omit [SecondCountableTopology M] [IsManifold IP ∞ M] [MeasurableSpace E]
    [BorelSpace E] [T2Space M] in
private theorem component_sum_mass [Fintype (Comp)] (hr : R < r) :
    S.area.real ((B) p R) = ∑ c : Comp, S.area.real (materialComponent c ∩ (B) p R) := by
  let D (c : Comp) := materialComponent c ∩ (B) p R
  have hd : Pairwise (Disjoint on D) := fun _ _ hn ↦
    (component_disjoint _ hn).mono inter_subset_left inter_subset_left
  have he : (⋃ c : Comp, D c) = (B) p R := by
    dsimp only [D]
    rw [← iUnion_inter,component_cover,inter_eq_self_of_subset_right]
    exact preimage_mono ((Metric.ball_subset_ball hr.le).trans Metric.ball_subset_closedBall)
  have hm (c : Comp) : MeasurableSet (D c) := (component_closed
      (Metric.isClosed_closedBall.preimage S.proper.continuous) c).measurableSet.inter
        (Metric.isOpen_ball.preimage S.proper.continuous).measurableSet
  have hf (c : Comp) : S.area (D c) ≠ ⊤ :=
    ne_top_of_le_ne_top (material_mass_ne_top (S := S) p R) (measure_mono inter_subset_right)
  exact (congrArg S.area.real he.symm).trans (measureReal_iUnion_fintype hd hm hf)

private noncomputable def lowerCoeff (d : ℝ) := ((1-d)*Real.pi - d/16)*(1-d)^2

private theorem split_slack {u v : ℝ} (m : ℕ) (hu : u < Real.pi) (hv : Real.pi < v) :
    ∃ d ∈ Ioo (0:ℝ) 1, u < lowerCoeff d ∧
      Real.pi*(m:ℝ) + d - (m:ℝ)*lowerCoeff d + lowerCoeff d < v := by
  have h : Continuous lowerCoeff := by unfold lowerCoeff; fun_prop
  have h₀ : lowerCoeff 0 = Real.pi := by simp [lowerCoeff]
  have h₁ : Continuous (fun d ↦ Real.pi*(m:ℝ) + d - (m:ℝ)*lowerCoeff d + lowerCoeff d) := by
    fun_prop
  have hlo := (h.continuousAt (x := 0)).eventually
    (Ioi_mem_nhds (show u < lowerCoeff 0 by rwa [h₀]))
  have hhi := (h₁.continuousAt (x := 0)).eventually (Iio_mem_nhds (a := v)
    (by dsimp; rw [h₀]; linarith))
  obtain ⟨d,hd,h',h''⟩ := ((show ∀ᶠ d : ℝ in 𝓝[>] 0, d ∈ Ioo 0 1 from
    Ioo_mem_nhdsGT zero_lt_one).and ((hlo.and hhi).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨d,hd,h',h''⟩

private theorem component_mass_bounds [Finite (Comp)] (hc : Nat.card (Comp) = m)
    (hR : 0 < R) (hr : R < r)
    {u v : ℝ} (hd : δ ∈ Ioo (0:ℝ) 1) (hu : u < lowerCoeff δ)
    (hv : Real.pi*(m:ℝ) + δ - (m:ℝ)*lowerCoeff δ + lowerCoeff δ < v)
    (hup : (surfaceVarifoldMass S.varifold).real (Metric.ball p R) < (Real.pi*(m:ℝ)+δ)*R^2)
    (he : energy ≤ δ^2)
    (h : CoversMaterialComponents ((B) p (R*δ)) ((C) p r))
    (c : Comp) :
    S.area.real (materialComponent c ∩ (B) p R) ∈ Ioo (u*R^2) (v*R^2) := by
  classical
  let := Fintype.ofFinite (Comp)
  let f (d : Comp) := S.area.real (materialComponent d ∩ (B) p R)
  have h₁ (d : Comp) : lowerCoeff δ * R^2 ≤ f d :=
    component_lower_at_center hR hr hd.1 hd.2 he h d
  have h₂ : f c - lowerCoeff δ * R^2 ≤ ∑ d : Comp, (f d - lowerCoeff δ * R^2) :=
    Finset.single_le_sum (f := fun d ↦ f d - lowerCoeff δ * R^2)
      (fun d _ ↦ sub_nonneg.mpr (h₁ d)) (Finset.mem_univ c)
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← Nat.card_eq_fintype_card,hc] at h₂
  have hh : (∑ d, f d) < (Real.pi*(m:ℝ)+δ)*R^2 := by
    rw [S.surfaceVarifoldMass_eq,measureReal_def,Measure.map_apply S.proper.continuous.measurable
      Metric.isOpen_ball.measurableSet] at hup
    exact (component_sum_mass hr).symm.trans_lt hup
  refine ⟨(mul_lt_mul_of_pos_right hu (sq_pos_of_pos hR)).trans_le (h₁ c),?_⟩
  change f c < _
  linarith only [mul_lt_mul_of_pos_right hv (sq_pos_of_pos hR),h₂,hh]

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
