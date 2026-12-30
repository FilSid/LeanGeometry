module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleQuotientChartData
import LeanGeometry.Bridges.Kahler.HolomorphicCircleFlowBox

/-! # Local finite quotient models for Hamiltonian circle reductions

A regular point has a finite cyclic stabilizer and a nonzero orbit velocity.
Combine the holomorphic flow box, imaginary-time level graph and topological
slice at that same point. Faithfulness follows from the holomorphic germ kernel.
No compactness of the level is needed for these local charts.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open Set MulAction KAWA
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    [MulAction Circle X] [ContinuousSMul Circle X] [FaithfulSMul Circle X]
    [T2Space X] [PreconnectedSpace X]
    (hw : IsPositiveForm w) (u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯)
    (hgen : ∀ (b : X) (q : Chart n X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0)
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω fun y : X ↦ g • y)
    (t : ℝ) (hreg : TauCeti.IsRegularValue 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) u t)
    (x : hw.circleLevel u hgen t)

include hh hreg

/-- A regular Hamiltonian circle quotient has a finite cyclic quotient chart at
each orbit, with transverse domain in any prescribed neighborhood of zero. -/
theorem exists_circleQuotientChart_subset {W : Set (Fin (n - 1) → ℂ)} (hW : W ∈ 𝓝 0) :
    ∃ C : hw.CircleQuotientChart u hgen t x, (C.U : Set (Fin (n - 1) → ℂ)) ⊆ W := by
  obtain ⟨hfin, hcyc⟩ := hw.finite_isCyclic_stabilizer_of_regular u hgen t hreg x.val x.property
  let q := achart (Fin n → ℂ) x.val
  have hx : x.val ∈ q.val.source := mem_chart_source _ _
  have hne := smul_ne_zero Complex.I_ne_zero
    (hw.chartGradient_ne_zero_of_regular u t hreg x.val x.property q hx)
  obtain ⟨ρ, F, hk, h0, hF, hd, hact, he, htr⟩ :=
    exists_holomorphic_circle_flow_box hh q hx (fun z ↦ Complex.I • hw.chartGradient u q z)
      (fun y hy ↦ hgen y q hy) hne
  have hs (h : stabilizer Circle x.val) :
      ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω (fun y : X ↦ h • y) := hh h.val
  obtain ⟨C, -, -, hU⟩ := hw.exists_circleQuotientChart_of_flow_box u hgen t x hcyc ρ
    (injective_of_holomorphic_germKernel hs hk) q hx hne F h0 hF hd hact he htr hW
  exact ⟨C, hU⟩

/-- Every orbit on a regular Hamiltonian level has a quotient chart by its
actual stabilizer acting faithfully on a complex transverse space. -/
theorem nonempty_circleQuotientChart : Nonempty (hw.CircleQuotientChart u hgen t x) := by
  obtain ⟨C, -⟩ := hw.exists_circleQuotientChart_subset u hgen hh t hreg x Filter.univ_mem
  exact ⟨C⟩

end LeanGeometry.Kahler.IsPositiveForm
