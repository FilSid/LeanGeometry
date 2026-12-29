module

public import LeanGeometry.Geometry.Kahler.ScalarTransport
import Mathlib.Tactic.Ring

/-! # The full transported density in any target chart

The scalar cocycle multiplies the ambient density by the squared
determinant of the full complex differential and the spatially constant
normalization. The source and target charts may be chosen independently.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Matrix Complex Set
open scoped ContDiff Manifold ComplexConjugate

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- The scalar transport factor acts on the entire ambient volume
by the determinant of the time map and the given rescaling. -/
theorem scalarTransport_volume_chart (hw : IsPositiveForm w)
    {φ : FunR} {a : ℝ} (he : hw.ricci + ddC n X φ = a • w)
    (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn φ (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    (r : ℕ) (t : ℝ) (e q : Chart n X) {z : V}
    (hz : z ∈ e.val.target) (hq : Φ t (e.val.symm z) ∈ q.val.source) :
    let F := q.val ∘ Φ t ∘ e.val.symm
    let J := LinearMap.toMatrix' (fderiv ℂ F z).toLinearMap
    let s := Real.exp (-2 * a * t)
    hw.scalarTransport Φ (a * r) t (e.val.symm z) * hw.volume.density e z =
      ((s ^ r)⁻¹ * s ^ n) * (Complex.normSq J.det * hw.volume.density q (F z)) := by
  intro F J s
  let L := fderiv ℂ F z
  have hF := (hreg t e q z hz hq).1.differentiableAt (by simp)
  have hqz : F z ∈ q.val.target := q.val.map_source hq
  have hJ (v : V) : J *ᵥ v = L v := LinearMap.toMatrix'_mulVec _ v
  let B := s • (w.val q (F z)).compContinuousLinearMap (L.restrictScalars ℝ)
  have hB (u v : V) : B ![u,v] = s * w.val q (F z) ![L u,L v] := by
    have hvec : (L.restrictScalars ℝ) ∘ ![u,v] = ![L u,L v] := by
      funext i
      fin_cases i <;> rfl
    dsimp only [B]
    rw [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      hvec, smul_eq_mul]
  have hM : rescaledMetricMatrix w Φ a e z t = s • (Jᴴ * metricMatrix w q (F z) * J) := by
    refine hermitian_matrix_unique (B := B) ?_ ?_
    · intro u v
      have hp := pullbackPairing_apply w (P := Φ t)
        (Φ.continuous continuous_const continuous_id) e q hz hq hF u v
      change pullbackPairing w (Φ t) e z u v = w.val q (F z) ![L u,L v] at hp
      rw [hB, ← hp]
      exact (rescaledMetricMatrix_eval w Φ a e z t).2 u v
    · intro u v
      rw [hB]
      rw [metricMatrix_eval w q hqz, smul_mulVec, dotProduct_smul, Complex.smul_im,
        smul_eq_mul, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (star u) Jᴴ,
        ← star_mulVec, hJ, hJ, mul_left_comm s]
  have hdet : (Jᴴ * metricMatrix w q (F z) * J).det.re =
      Complex.normSq J.det * (metricMatrix w q (F z)).det.re := by
    rw [det_mul, det_mul, det_conjTranspose, Complex.star_def, mul_right_comm,
      ← Complex.normSq_eq_conj_mul_self, Complex.re_ofReal_mul]
  obtain ⟨_, _, _, _, _, hd⟩ := hw.scalarTransport_spec he Φ hγ hreg r
  rw [hw.volume_apply e hz, ← hd e z hz t, hM, Matrix.det_smul_of_tower, Fintype.card_fin,
    Complex.smul_re, smul_eq_mul, hdet, ← hw.volume_apply q hqz, mul_assoc ((s ^ r)⁻¹) (s ^ n)]

end LeanGeometry.Kahler.IsPositiveForm
