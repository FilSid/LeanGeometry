module

public import LeanGeometry.Ilmanen1995.WindowEmbedding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Selecting nested regular cuts with controlled cone cost -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Filter Function Set MeasureTheory Topology Metric
open scoped ContDiff Manifold

local notation "IP" => 𝓘(ℝ, ℝ × ℝ)
local notation "J" => Ioo (1:ℝ) 2

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M] [BorelSpace M]
    [MeasurableSpace E] [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M]
    [Nonempty M] [BorelSpace E] {S : ProperImmersedSurfaceSlice M E}
    {y : E} {L δ ε η : ℝ} {N : ℕ}

local notation "energy" => (∫ x in S.position ⁻¹' closedBall y 2, S.secondFundamentalSq x ∂S.area)
local notation "shell" => (fun x : M ↦ ‖S.position x-y‖) ⁻¹' J

/-- The precise boundary-to-area input needed in the two-cut selection. -/
@[expose] public def RadialCoareaKernel.HasWindowControl
    (K : S.RadialCoareaKernel y 1) (r ε δ : ℝ) : Prop :=
  ∀ n : ℕ, S.IsCoveringMaterialCut y 1 r n →
    S.position ⁻¹' sphere y r ⊆ ⋃ j, (K.chart j).source →
    Integrable (S.radialCurvatureMajorant y K.gradient) (K.exteriorSlice r) →
    ∀ c : ConnectedComponents ↥(S.position ⁻¹' closedBall y r),
      (∫ x in materialComponent c, S.radialCurvatureMajorant y K.gradient x ∂K.exteriorSlice r)
        < 2*Real.pi + δ →
      ∀ z ∈ ball y r, ∀ b > (0:ℝ), S.area.real (materialComponent c ∩ S.position ⁻¹' ball z b)
        ≤ (Real.pi + δ/2 + 6*ε) * b^2

/-- No extra separation from either endpoint of the window is imposed. -/
public theorem exists_embedded_window_of_control {F : Set ℝ}
    (hF : IsCompact F) (hsub : F ⊆ J) (hvF : 1/2 < volume.real F)
    (hS : ContMDiff IP 𝓘(ℝ, E) ∞ S.position)
    (hSmooth : ∀ j, ContDiffOn ℝ 3 (S.position ∘ S.inverse j) (S.charts j).target)
    (hL : 16*((N:ℝ)+1) ≤ L) (hm : S.area.real (shell) < Real.pi*(N:ℝ)/4)
    (he : L^3 * energy < Real.pi/16) (hδ : δ = 5*Real.pi*((N:ℝ)+1)/L)
    (hη : η < 1) (hη' : Real.pi + δ/2 + 6*ε < Real.pi*(1+η))
    (hp : ∀ K : S.RadialCoareaKernel y 1, ∀ᵐ r ∂volume.restrict J,
      K.HasWindowControl r ε δ) :
    ∃ (r : ℝ) (n : ℕ), n ≤ N ∧ r ∈ F ∧ S.IsWindowCut y 1 r η n := by
  let good (r : ℝ) (n : ℕ) :=
    n ≤ N ∧ r ∈ F ∧ S.IsCoveringMaterialCut y 1 r n ∧
    ∀ d : ConnectedComponents ↥(S.position ⁻¹' closedBall y r), ∀ z ∈ ball y r, ∀ b > (0:ℝ),
      S.area.real (materialComponent d ∩ S.position ⁻¹' ball z b) < Real.pi*(1+η)*b^2
  have hnext (u : ℝ) : ∃ r n, r ≠ u ∧ good r n := by
    have hne : ∀ᵐ r ∂volume.restrict J, r ≠ u :=
      ae_restrict_of_ae (ae_iff.mpr (by simp))
    obtain ⟨K,r,n,hn,hrF,⟨hK,hru⟩,hc,hFull,hi,hb⟩ := exists_window_cut hF hsub hvF
      (fun K r ↦ K.HasWindowControl r ε δ ∧ r ≠ u) (fun K ↦ (hp K).and hne)
      hS hSmooth hL hm he
    rw [← hδ] at hb
    refine ⟨r,n,hru,hn,hrF,hc,fun d z hz b hb' ↦ ?_⟩
    exact (hK n hc hFull hi d (hc.component_majorant_lt K hFull hi hb d) z hz b hb').trans_lt
      (mul_lt_mul_of_pos_right hη' (sq_pos_of_pos hb'))
  obtain ⟨u,n,_,hn,huF,hu,hbu⟩ := hnext 0
  obtain ⟨v,m,hvu,hm',hvF',hv,hbv⟩ := hnext u
  rcases hvu.lt_or_gt with hlt | hlt
  · exact ⟨v,m,hm',hvF',hv.window_of_outer hu hlt hη hbu⟩
  · exact ⟨u,n,hn,huF,hu.window_of_outer hv hlt hη hbv⟩

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
