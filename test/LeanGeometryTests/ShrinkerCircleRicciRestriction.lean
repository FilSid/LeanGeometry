module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleRicciRestriction
import LeanGeometry.Bridges.Kahler.ShrinkerSolitonCircle
import Mathlib.Util.AssertNoSorry

/-! Level variation over the entire uniformizing neighborhood. -/

open LeanGeometry.Kahler KAWA Filter Set Matrix
open scoped Manifold ContDiff Topology ComplexOrder

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 1) → ℂ) ω X] {w : ↥(closedForms (m + 1) X)}
local notation "V" => (Fin m → ℂ)
local notation "W" => (Fin (m + 1) → ℂ)
local notation "M" => 𝓘(ℂ, W)
local notation "FunR" => C^∞⟮𝓘(ℝ, W), X; ℝ⟯

-- Choose the circle from the shrinker and recover both coefficients of (3.4).
example [T3Space X] [ConnectedSpace X] [NoncompactSpace X]
    {f : FunR} (hs : IsKahlerRicciShrinker w f 1) :
    ∃ (_ : MulAction Circle X) (_ : ContinuousSMul Circle X) (u : FunR)
        (hgen : ∀ (b : X) (q : Chart (m + 1) X), b ∈ q.val.source →
          HasDerivAt (fun s ↦ q.val (Circle.exp s • b))
            (Complex.I • hs.positive.chartGradient u q (q.val b)) 0),
      FaithfulSMul Circle X ∧ ∃ δ > 0, ∀ t ∈ Ioo 0 δ, t ∈ range u ∧
        ∀ x : hs.positive.circleLevel u hgen t, ∃ C : hs.positive.CircleQuotientChart u hgen t x,
          ∀ z ∈ C.U,
            HasDerivAt (fun r ↦ C.reducedForm r z)
              ((2 : ℝ) • localDDC (fun b : V ↦ C.y (t,b)) z) t ∧
            C.reducedRicci z = C.reducedForm t z - t • deriv (fun r ↦ C.reducedForm r z) t +
              localDDC (C.ricciCorrection f) z := by
  obtain ⟨act, hc, u, hgen, heff, hhol, hf, _, hm, _, _, _, _, hr, δ, hδ, hreg⟩ :=
    hs.exists_regular_hamiltonian_circle
  refine ⟨act, hc, u, hgen, heff, δ, hδ, fun t ht ↦ ⟨hr t ht.1, fun x ↦ ?_⟩⟩
  simpa only [one_smul, one_mul] using
    hs.positive.exists_circleQuotientChart_reducedRicci u hgen hs hhol hf hm t (hreg t ht).1 x

variable [MulAction Circle X] [ContinuousSMul Circle X] {hw : IsPositiveForm w}
    {u : C^∞⟮𝓘(ℝ, Fin (m + 1) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 1) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)

-- Keep the same coordinates around any lift in the intersection and test
-- the actual family of the original chart throughout the smaller power chart.
example [T3Space X] {f : FunR} (hs : IsKahlerRicciShrinker w f 1)
    (hhol : ∀ g : Circle, ContMDiff M M ω (fun b : X ↦ g • b))
    (hf : ∀ (g : Circle) (b : X), f (g • b) = f b)
    (hm : ∀ b, hw.momentOperator f 1 u b = 0) :
    ∃ S : Set V, IsOpen S ∧ (0 : V) ∈ S ∧ S ⊆ (C.U : Set (Fin (m + 1 - 1) → ℂ)) ∧
      ∀ {D : Submodule ℂ V} (P : C.BranchPowerChart D) (z : V), z ∈ P.U ∩ S →
        ∃ P' : C.BranchPowerChart D, z ∈ P'.U ∧ P'.U = P.U ∩ S ∧ P'.B = P.B ∧
          ∀ b ∈ P'.U, HasDerivAt (fun r ↦ C.reducedForm r b)
            ((2 : ℝ) • localDDC (fun d : V ↦ C.y (t,d)) b) t ∧
            C.reducedRicci b = C.reducedForm t b - t • deriv (fun r ↦ C.reducedForm r b) t +
              localDDC (C.ricciCorrection f) b := by
  obtain ⟨C', hsub, hρ, -, hy, hF, hR, hψ, h⟩ :=
    C.exists_reducedRicci_restriction hs hhol hf hm univ_mem
  refine ⟨_, C'.isOpen_U, C'.zero_mem_U, hsub.trans inter_subset_left, ?_⟩
  intro D P z hz
  have hi : ∀ (g : LeanGeometry.linearFixingSubgroup C.ρ D) (b : V),
      b ∈ C'.U → C.ρ g.val b ∈ C'.U := by
    intro g b hb
    rw [← DFunLike.congr_fun hρ g.val]
    let : SMul (MulAction.stabilizer Circle x.val) (Fin (m + 1 - 1) → ℂ) :=
      (LeanGeometry.linearSliceAction C'.ρ).toSMul
    exact C'.U.smul_mem' g.val hb
  obtain ⟨P', hz', hu, hB⟩ := P.exists_restriction C'.isOpen_U hi hz
  refine ⟨P', hz', hu, hB, fun b hb ↦ ?_⟩
  rw [hu] at hb
  simpa only [hy, hF, hR, hψ, one_smul, one_mul] using h b hb.2

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_circleQuotientChart_reducedRicci
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.exists_reducedRicci_restriction
assert_no_sorry
  LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart.exists_restriction
