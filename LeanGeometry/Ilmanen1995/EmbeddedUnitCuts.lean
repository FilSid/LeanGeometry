module

public import LeanGeometry.Ilmanen1995.GaussianBlowupCuts
public import LeanGeometry.Ilmanen1995.ApproximationInteriorMass
import all LeanGeometry.Ilmanen1995.LocalMultiplicityCriterion
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Embedded material cuts and near-unit mass at density one -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ENNReal ContDiff Manifold
open ProperImmersedSurfaceSlice

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : ℝ × M → E} {μ ν : ℝ → Measure E} {σ : ℝ → Measure M} {y : E} {T : ℝ}
    {W : Measure (SurfaceVarifoldPoint E)} {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E}
    {P : ℝ → E → SurfacePlane E} {d : ℝ} {k t : ℕ → ℝ}
    {S : ℕ → ProperImmersedSurfaceSlice M E} {Λ : Measure E} [Λ.Regular]
    {C : ℝ} {B : ℝ → ℝ}

omit [Λ.Regular] in
/-- All late raw approximations have a sharp all-center interior
mass bound and no more preimages than the limiting multiplicity.
At a density-one point the full closed cut embeds, even at a curvature atom. -/
public theorem HasIntegralGaussianBlowup.approximation_interior
    (h : HasIntegralGaussianBlowup μ y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F σ y T k t S W (ν (-1)) Λ C B)
    {p : E} (hp : p ∈ (ν (-1)).support) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ θ p = m ∧
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ i in atTop,
      (∀ z ∈ Metric.closedBall p a, Nat.card ↥((S i).position ⁻¹' {z}) ≤ m ∧
        ∀ s ∈ Ioc (0:ℝ) a, (surfaceVarifoldMass (S i).varifold).real (Metric.ball z s) <
          Real.pi*(θ p+ε)*s^2) ∧
      (θ p = 1 → IsClosedEmbedding
        (((S i).position ⁻¹' Metric.closedBall p a).domRestrict (S i).position)) := by
  obtain ⟨_,_,_,hW,_,_,hθ,_⟩ := h
  obtain ⟨⟨m,hm,he⟩,hd,_⟩ := hθ p (hW.symm ▸ hp)
  let e := min ε 1
  have he₀ : 0 < e := lt_min hε zero_lt_one
  have hb : Real.pi * θ p < Real.pi*(θ p+e) :=
    mul_lt_mul_of_pos_left (lt_add_of_pos_right _ he₀) Real.pi_pos
  have h₁ := uniform_interior_mass_of_defect hsel.1.2.2.2.2.1 hd hsel.1.unit_defect hb
  refine ⟨m,hm,he,?_⟩
  filter_upwards [h₁] with a ha
  filter_upwards [ha] with i hi
  have hc (z) (hz : z ∈ Metric.closedBall p a) : Nat.card ↥((S i).position ⁻¹' {z}) ≤ m := by
    have h₀ := lt_of_mul_lt_mul_left (hi z hz).1 Real.pi_nonneg
    have h' : (Nat.card ↥((S i).position ⁻¹' {z}) : ℝ) < m + 1 :=
      h₀.trans_le (by rw [he]; exact add_le_add le_rfl (min_le_right _ _))
    exact Nat.le_of_lt_succ (by exact_mod_cast h')
  constructor
  · intro z hz
    refine ⟨hc z hz,fun s hs ↦ ((hi z hz).2 s hs).trans_le ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (min_le_left _ _)) Real.pi_nonneg) (sq_nonneg _)
  intro h₀
  have h₁ : m = 1 := by exact_mod_cast he.symm.trans h₀
  have hj : InjOn (S i).position ((S i).position ⁻¹' Metric.closedBall p a) := by
    intro x hx z hz hxz
    by_contra hne
    have ht := card_ge_two_of_collision (mem_univ x) (mem_univ z) hne hxz.symm
    rw [univ_inter] at ht
    have hu : (Nat.card ↥((S i).position ⁻¹' {(S i).position x}) : ℝ) ≤ 1 := by
      exact_mod_cast (hc _ hx).trans h₁.le
    linarith
  let := isCompact_iff_compactSpace.mp
    ((S i).proper.isCompact_preimage (isCompact_closedBall p a))
  exact ((S i).proper.continuous.comp continuous_subtype_val).isClosedEmbedding hj.injective

/-- At unit density off the concentration set the regular cuts are
embedded with a near-unit mass bound. This controls the full approximating
measure even on balls that meet the boundary of a cut. -/
public theorem HasIntegralGaussianBlowup.embedded_material_cuts [Nonempty M]
    (h : HasIntegralGaussianBlowup μ y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F σ y T k t S W (ν (-1)) Λ C B) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ Q,
      HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B ∧
      ∀ p ∈ (ν (-1)).support \ Q, θ p = 1 → ∀ δ > 0,
        ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ i in atTop, ∃ r ∈ Ioo a (a*2),
          (∀ j x, x ∈ ((S i).charts j).source → ‖(S i).position x-p‖ ^ 2 = r ^ 2 →
            fderiv ℝ (fun z ↦ ‖(S i).position ((S i).inverse j z) - p‖ ^ 2) ((S i).charts j x) ≠ 0) ∧
          HasMaterialCutTopology ((S i).position ⁻¹' Metric.closedBall p r)
            ((S i).position ⁻¹' Metric.sphere p r) 1 ∧
          IsClosedEmbedding (((S i).position ⁻¹' Metric.closedBall p r).domRestrict (S i).position) ∧
          ∀ z ∈ Metric.closedBall p r, ∀ s ∈ Ioc (0:ℝ) r,
            (surfaceVarifoldMass (S i).varifold).real (Metric.ball z s) < Real.pi*(1+δ)*s^2 := by
  filter_upwards [h.regular_material_cuts hsel] with ε hε
  obtain ⟨Q,hQ,hc⟩ := hε
  refine ⟨Q,hQ,?_⟩
  intro p hp h1 δ hδ
  obtain ⟨m,_,he,hcut⟩ := hc p hp
  have hm : m = 1 := by exact_mod_cast he.symm.trans h1
  obtain ⟨_,_,_,hint⟩ := h.approximation_interior hsel hp.1 hδ
  have ht : Tendsto (fun a : ℝ ↦ a*2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((show Tendsto (fun a : ℝ ↦ a) (𝓝[>] 0) (𝓝 0) from
        tendsto_id.mono_left nhdsWithin_le_nhds).mul_const 2)
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact mul_pos ha (by norm_num)
  filter_upwards [hcut,ht.eventually hint] with a ha hi
  filter_upwards [ha,hi] with i hj hr
  obtain ⟨r,hr',hreg,htop⟩ := hj
  have hsub := preimage_mono (f := (S i).position)
    (Metric.closedBall_subset_closedBall (x := p) hr'.2.le)
  refine ⟨r,hr',hreg,hm ▸ htop,?_,?_⟩
  · let := isCompact_iff_compactSpace.mp
      ((S i).proper.isCompact_preimage (isCompact_closedBall p r))
    exact (hr.2 h1).comp ((continuous_inclusion hsub).isClosedEmbedding (inclusion_injective hsub))
  intro z hz s hs
  rw [← h1]
  exact (hr.1 z (Metric.closedBall_subset_closedBall hr'.2.le hz)).2 s ⟨hs.1,hs.2.trans hr'.2.le⟩

end LeanGeometry.Ilmanen1995
