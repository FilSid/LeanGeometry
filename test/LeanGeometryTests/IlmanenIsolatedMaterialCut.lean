module

import LeanGeometry.Ilmanen1995.IsolatedMaterialCut
import LeanGeometry.Ilmanen1995.SmoothRiemannianDiskCollar
import LeanGeometry.Ilmanen1995.CollaredMaterialDiskGluing
import LeanGeometry.Ilmanen1995.AtlasMovingComponentArea
import Mathlib.Tactic.Linarith
import Mathlib.Util.AssertNoSorry

/-! # Regular material cuts inside one moving ball component -/

namespace LeanGeometryTests.IlmanenIsolatedMaterialCut

open Filter Set MeasureTheory LeanGeometry.Ilmanen1995
open LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M]
    [IsManifold IP ∞ M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    {F : ℝ × M → E} {μ : ℝ → Measure M} {y : E} {T : ℝ}
    {m : ℝ → Measure E} {k_seq t_seq : ℕ → ℝ}
    {Λ : Measure E} {A : Set E} {τ : A → SurfacePlane E}
    {P : ℝ → E → SurfacePlane E} {d C : ℝ} {B : ℝ → ℝ}

example [Nonempty M] {S : ProperImmersedSurfaceSlice M E} {a : ℝ}
    (hS : ContMDiff IP 𝓘(ℝ, E) ∞ S.position) {U : Set M} (hU : IsOpen U) (ha : 0 < a)
    (hsep : closure U ∩ S.position ⁻¹' Metric.closedBall y (a * 2) ⊆ U)
    (hm : S.area.real (U ∩ (fun z ↦ ‖S.position z - y‖) ⁻¹' Ioo a (a * 2)) <
      4 * Real.pi * a ^ 2)
    (hA : ∀ r ∈ Ioo a (a * 2), 3 / 4 * Real.pi * r ^ 2 ≤
      S.area.real (U ∩ S.position ⁻¹' Metric.ball y r))
    (hE : (32 : ℝ) ^ 3 * (∫ z in U ∩ S.position ⁻¹' Metric.closedBall y (a * 2),
      S.secondFundamentalSq z ∂S.area) < Real.pi / 16) :
    ∃ r ∈ Ioo a (a * 2),
      (∀ j x, x ∈ (S.charts j).source → ‖S.position x - y‖ ^ 2 = r ^ 2 →
        fderiv ℝ (fun z ↦ ‖S.position (S.inverse j z) - y‖ ^ 2) (S.charts j x) ≠ 0) ∧
      HasMaterialCutTopology (U ∩ S.position ⁻¹' Metric.closedBall y r)
        (U ∩ S.position ⁻¹' Metric.sphere y r) 1 ∧
      TauCeti.FiniteCWType ↥(U ∩ S.position ⁻¹' Metric.closedBall y r) :=
  exists_regular_cut_in_isolated_region hS hU ha hsep hm hA hE

-- Keep the chosen diagonal. The moving center and radius can be specified
-- after the index, and the new disk agrees with the actual outer collar.
example (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k_seq t_seq S W (ν (-1)) Λ C B)
    {L ε : ℝ} (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B)
    (hd : d ≤ L) (hε : ε ∈ Ioc 0 (branchedConcentrationThreshold L))
    {K : Set E} (hK : IsCompact K) (hKQ : K ⊆ Qᶜ) :
    ∃ δ > 0, ∃ δ₀ ∈ Ioc (0 : ℝ) δ, ∀ᶠ k in atTop,
      let X := S (D.diag k)
      ∀ x, X.position x ∈ K →
        let p := X.position x
        let U := connectedComponentIn (X.position ⁻¹' Metric.ball p (2 * δ)) x
        ∀ a > 0, a * 2 ≤ δ₀ →
          ∃ r ∈ Ioo a (a * 2), ∃ R : CollaredRegion M,
            R.SigmaBar = U ∩ X.position ⁻¹' Metric.closedBall p r ∧
            ∃ e : Diffeomorph IP IP R.uOpen CollaredRegion.modelDisk ∞,
              ∀ (w : ℂ) (hw : 2 ≤ ‖w‖ ∧ ‖w‖ < 9 / 4),
                (e ⟨R.ψ w, R.hψ_maps ⟨one_lt_two.trans_le hw.1, hw.2⟩⟩).val =
                  Complex.equivRealProdCLM w := by
  obtain ⟨δ, hδ, δ₀, hδ₀, hev⟩ := D.exists_moving_component_annular_bounds h hsel hQ
    hd hε hK hKQ
  refine ⟨δ, hδ, δ₀, hδ₀, ?_⟩
  filter_upwards [hev] with k hk
  intro X x hx p U a ha ha'
  obtain ⟨hm, hA, hE⟩ := hk x hx a ha ha'
  have hS : ContMDiff IP 𝓘(ℝ, E) ∞ X.position := (hsel.1.2.2.2.1 (D.diag k)).2.2.2.2.1
  have haδ := ha'.trans hδ₀.2
  obtain ⟨r, hr, hreg, ht, hcw⟩ := exists_regular_cut_in_ball_component hS x ha haδ hm hA hE
  obtain ⟨R, hR⟩ := exists_collaredRegion_in_ball_component hS x (ha.trans hr.1)
    (by linarith [hr.2] : r < 2 * δ) hreg ht
  have : TauCeti.FiniteCWType ↥R.SigmaBar := hR.symm ▸ hcw
  have hχ : TauCeti.eulerChar ↥R.SigmaBar = 1 := by
    rw [← materialEulerCharacteristic_eq_eulerChar, hR]
    simpa only [Nat.cast_one] using ht.2.2.2.2.2.1
  exact ⟨r, hr, R, hR, R.exists_diffeomorph_ball_plane_agreeing_on_outerCollar hχ⟩

assert_no_sorry exists_regular_cut_in_isolated_region
assert_no_sorry exists_regular_cut_in_ball_component
assert_no_sorry exists_collaredRegion_in_ball_component

end LeanGeometryTests.IlmanenIsolatedMaterialCut
