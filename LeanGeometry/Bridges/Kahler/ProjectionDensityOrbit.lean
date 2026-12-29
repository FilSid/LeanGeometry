module

public import LeanGeometry.Bridges.Kahler.ProjectionDensityChart
public import LeanGeometry.Bridges.Kahler.ProjectionDensityFlow

/-! # From log-concavity along the descended flow to regular balls

The Jacobian of a diagonal flow contributes an affine term to the log
density. The next change of coordinates, from global coordinates to
an arbitrary embedded regular chart, is independent of time. This
passes the conclusion of Xu–Zhang Lemma 3.3 to the volume argument.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Set MeasureTheory
open Real (exp)
open scoped ContDiff Manifold

variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V(" j ")" => (Fin j → ℂ)
local notation "E(" j ")" => EuclideanSpace ℂ (Fin j)

/-- The normalized density on the Euclidean base supplies concavity
in every regular coordinate ball, including dimension zero. -/
theorem IsPositiveForm.hasConcaveProjectionDensities_of_diagonalFlow
    (hw : IsPositiveForm w) (he : hw.ricci + ddC n X f = a • w)
    (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t, z))
    {π : X → V(d)} (hπ : Continuous π) (rate : Fin d → ℝ)
    (heq : ∀ t x, π (Φ t x) = diagonalFlow (fun j ↦ (rate j : ℂ)) t (π x))
    (hn : n = d + r) {m : V(d) → ℝ} (hm : Continuous m) (hp : ∀ y, 0 < m y)
    (hμ : letI : MeasurableSpace X := borel X
          (hw.measureOfVolume hw.volume).map (euclideanModelEquiv d ∘ π) =
            (MeasureTheory.volume : Measure E(d)).withDensity
              (fun y ↦ ENNReal.ofReal (m ((euclideanModelEquiv d).symm y))))
    (hc : ∀ y, ConcaveOn ℝ (Ici 0) (logDiagonalFlowDensity m rate (2 * a * d) 1 y)) :
    HasConcaveProjectionDensities hw (hw.scalarTransport Φ (a * r)) π id d := by
  let Ψ := diagonalFlow (fun j ↦ (rate j : ℂ))
  let M := fun (t : ℝ) y ↦ exp ((2 * (∑ j, rate j) - 2 * a * d) * t) * m (Ψ t y)
  have hρ := (hw.scalarTransport_spec he Φ hγ hreg r).1
  have hρt (t : ℝ) : Continuous (hw.scalarTransport Φ (a * r) t) := by
    let L : X → ℝ × X := fun x ↦ (t,x)
    have hL : Continuous L := continuous_const.prodMk continuous_id
    change Continuous (Function.uncurry (hw.scalarTransport Φ (a * r)) ∘ L)
    exact hρ.comp hL
  have hM (t : ℝ) : Continuous (M t) :=
    continuous_const.mul (hm.comp (Ψ.continuous_toFun t))
  have hmap := hw.map_scalarTransport_eq_diagonalDensity he Φ hγ hreg hπ rate heq hn (m := m) hμ
  refine hw.hasConcaveProjectionDensities_of_global hπ (hw.scalarTransport Φ (a * r))
    hρt M hM (fun t y ↦ mul_pos (Real.exp_pos _) (hp _)) ?_ hmap
  intro y
  have h : (fun t ↦ Real.log (M t y)) = logDiagonalFlowDensity m rate (2 * a * d) 1 y := by
    rw [logDiagonalFlowDensity_eq hp rate _ one_pos]
    funext t
    dsimp only [M, Ψ]
    rw [Real.log_mul (Real.exp_pos _).ne' (hp _).ne', Real.log_exp,
      Real.log_one, neg_zero, add_zero, add_comm]
  rw [h]
  exact hc y

end LeanGeometry.Kahler
