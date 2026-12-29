module

public import LeanGeometry.KahlerRicciFlow.CalabiMixed
public import LeanGeometry.Geometry.Kahler.ContractedBianchi
import Mathlib.Tactic.Abel

/-!
# The background term in the local Calabi estimate

In the unnormalized flow of KAWA, the contracted second Bianchi identity
cancels the derivative of the evolving curvature in the heat operator on
the connection difference. The remaining curvature tensor is fixed in
time but its covariant derivative uses the evolving connection.
-/

public section
namespace KAWA
open Matrix Complex Set
open scoped Manifold ContDiff Matrix.Norms.Elementwise
noncomputable section

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 600000

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {b : ↥(closedForms n X)} {z : Fin n → ℂ}
local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Tns" => (Fin n → Mat)

/-- Contract the covariant derivative of the background curvature with
the inverse of the evolving metric. -/
@[expose] def backgroundContraction (b g : ↥(closedForms n X)) (e : Chart n X)
    (z : V) (k : Fin n) : Mat :=
  ∑ a, ∑ l, (metricMatrix g e z)⁻¹ a l •
    chernCovDerivative (chernSymbol g e z) (chernCurvature b e) z a k l

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w₀ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {t T : ℝ}

/-- The Ricci derivative in the connection velocity cancels the
contracted derivative of the evolving curvature. -/
theorem IsKahlerRicciFlow.connection_heat_background
    (hw : IsKahlerRicciFlow w₀ w T) (ht : t ∈ Ioo 0 T)
    (hb : IsKahler b) (hg : IsKahler (w t)) (e : Chart n X)
    (hz : z ∈ e.val.target) {P : Mat} (hP : (metricMatrix (w t) e z)⁻¹ = P * Pᴴ) :
    deriv (fun s k ↦ chernSymbol (w s) e z k - chernSymbol b e z k) t -
      connectionFrameLaplacian b (w t) e z P = -backgroundContraction b (w t) e z := by
  erw [(hw.hasDerivAt_connectionDifference ht hg b e hz).deriv]
  funext k
  rw [Pi.sub_apply, Pi.neg_apply, connectionFrameLaplacian_eq hb hg e hz hP k]
  simp only [smul_sub, Finset.sum_sub_distrib, backgroundContraction]
  rw [contracted_chern_bianchi hg e hz k]
  simp only [Matrix.mul_sub]
  abel

private theorem neg_contractions (G : Mat) (D E : Tns) :
    calabiContraction G⁻¹ G⁻¹ G (-E) D + calabiContraction G⁻¹ G⁻¹ G D (-E) =
      -(calabiContraction G⁻¹ G⁻¹ G E D + calabiContraction G⁻¹ G⁻¹ G D E) := by
  simp only [calabiContraction, Pi.neg_apply, conjTranspose_neg, Matrix.neg_mul,
    trace_neg, mul_neg, Finset.sum_neg_distrib, neg_add]

private theorem square_neg (G : Mat) (E : Tns) :
    connectionSquare G (-E) = connectionSquare G E := by
  simp only [connectionSquare, Pi.neg_apply, conjTranspose_neg, Matrix.neg_mul,
    Matrix.mul_neg, neg_neg]

/-- Exact heat identity for the Calabi energy. The sign convention
is the time derivative minus the complex Laplacian. -/
theorem IsKahlerRicciFlow.calabi_heat_background
    (hw : IsKahlerRicciFlow w₀ w T) (ht : t ∈ Ioo 0 T)
    (hb : IsKahler b) (hg : IsKahler (w t)) (e : Chart n X)
    (hz : z ∈ e.val.target) {P : Mat} (hP : (metricMatrix (w t) e z)⁻¹ = P * Pᴴ) :
    let G := metricMatrix (w t) e z
    let D := fun k ↦ chernSymbol (w t) e z k - chernSymbol b e z k
    let B := backgroundContraction b (w t) e z
    deriv (fun s ↦ calabiEnergy b (w s) e z) t -
        complexLaplacian hg (calabiFunction hb hg) (e.val.symm z) =
      -(calabiContraction G⁻¹ G⁻¹ G B D + calabiContraction G⁻¹ G⁻¹ G D B).re -
      calabiDissipation b (w t) e z P := by
  intro G D B
  rw [hw.calabi_heat_connection ht hb hg e hz hP, hw.connection_heat_background ht hb hg e hz hP,
    neg_contractions, Complex.neg_re]

/-- Pointwise scalar estimate before bounding the fixed background terms. -/
theorem IsKahlerRicciFlow.calabi_heat_le_background
    (hw : IsKahlerRicciFlow w₀ w T) (ht : t ∈ Ioo 0 T)
    (hb : IsKahler b) (hg : IsKahler (w t)) (e : Chart n X)
    (hz : z ∈ e.val.target) {P : Mat} (hP : (metricMatrix (w t) e z)⁻¹ = P * Pᴴ) :
    let G := metricMatrix (w t) e z
    let S := calabiFunction hb hg
    deriv (fun s ↦ calabiEnergy b (w s) e z) t - complexLaplacian hg S (e.val.symm z) ≤
      S (e.val.symm z) + connectionSquare G (backgroundContraction b (w t) e z) -
        calabiDissipation b (w t) e z P := by
  intro G S
  have h := hw.calabi_heat_le_connection ht hb hg e hz hP
  dsimp only at h
  rw [hw.connection_heat_background ht hb hg e hz hP, square_neg] at h
  exact h

end
end KAWA
