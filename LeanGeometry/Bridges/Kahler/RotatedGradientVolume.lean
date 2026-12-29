module

public import LeanGeometry.Bridges.Kahler.RotatedGradientFlow
public import LeanGeometry.Bridges.Kahler.RotatedGradientPairing
public import LeanGeometry.Geometry.Kahler.RotatedGradientEquivariance
public import LeanGeometry.Bridges.Kahler.PositiveVolumeChart
import LeanGeometry.Bridges.Kahler.ShrinkerMeasureChange

/-! # Invariance of the projected Kähler volume under the rotated gradient

The Hamiltonian flow preserves the Kähler form. The complex Jacobian
law transfers this to the Kähler volume and the equivariance transfers
it to the projected volume.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Set Complex Matrix MeasureTheory
open scoped Manifold ContDiff ENNReal Matrix.Norms.Elementwise

local notation "V(" n ")" => (Fin n → ℂ)
local notation "I(" n ")" => 𝓘(ℂ, V(n))
variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X] [T2Space X] [SigmaCompactSpace X] {w : ↥(closedForms n X)}
local notation "J" => realEuclideanModel n
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯

/-- A biholomorphism preserving the Kähler form preserves its volume measure. -/
theorem IsPositiveForm.measurePreserving_of_pullbackPairing_eq (hw : IsPositiveForm w) (L : X ≃ₜ X)
    (hL : ContMDiff I(n) I(n) ω L) (hLi : ContMDiff I(n) I(n) ω L.symm)
    (hω : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ u v,
      pullbackPairing w L e z u v = w.val e z ![u,v]) :
    letI : MeasurableSpace X := borel X
    MeasurePreserving L (hw.measureOfVolume hw.volume) (hw.measureOfVolume hw.volume) := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let μ := hw.measureOfVolume hw.volume
  have h := hw.measureOfVolume_eq_map_of_biholomorphic hw hw.volume hw.volume L hL hLi
    (show 0 ≤ (1 : ℝ) from zero_le_one) (by
      intro e q z hz hq F A
      have hF := (contDiffAt_comp_charts hL e q hz hq).differentiableAt (by simp)
      have hqz : F z ∈ q.val.target := q.val.map_source hq
      have hA (v : V(n)) : A *ᵥ v = fderiv ℂ F z v := LinearMap.toMatrix'_mulVec _ v
      have hM : metricMatrix w e z = Aᴴ * metricMatrix w q (F z) * A := by
        refine metricMatrix_eq_of_eval w e fun u v ↦ ?_
        rw [← hω e z hz u v, pullbackPairing_apply w L.continuous e q hz hq hF,
          metricMatrix_eval w q hqz, ← mulVec_mulVec, ← mulVec_mulVec,
          dotProduct_mulVec (star u) Aᴴ, ← star_mulVec, hA, hA]
      rw [one_mul, hw.volume_apply e hz, hw.volume_apply q hqz, hM,
        det_mul, det_mul, det_conjTranspose, Complex.star_def, mul_right_comm,
        ← Complex.normSq_eq_conj_mul_self, Complex.re_ofReal_mul])
  change μ = ENNReal.ofReal 1 • μ.map L.symm at h
  rw [ENNReal.ofReal_one, one_smul] at h
  refine ⟨L.continuous.measurable, ?_⟩
  calc
    μ.map L = (μ.map L.symm).map L := congrArg (Measure.map L) h
    _ = μ := MeasurableEquiv.map_map_symm L.toMeasurableEquiv

/-- Each time map of the holomorphic rotated-gradient flow preserves
the Kähler volume measure. -/
theorem IsPositiveForm.measurePreserving_rotated_gradient_flow (hw : IsPositiveForm w)
    (f : FunR) (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsRotatedGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hsm : ContMDiff (𝓘(ℝ).prod J) J ∞ (Function.uncurry Φ))
    (hh : ∀ t, ContMDiff I(n) I(n) ω (Φ t)) (t : ℝ) :
    letI : MeasurableSpace X := borel X
    MeasurePreserving (Φ t) (hw.measureOfVolume hw.volume) (hw.measureOfVolume hw.volume) :=
  hw.measurePreserving_of_pullbackPairing_eq (Φ.toHomeomorph t) (hh t) (hh (-t))
    (fun e _ hz u v ↦ hw.pullbackPairing_eq_of_rotated_gradient_flow f Φ hγ hsm hh e hz u v t)

/-- For a proper potential with holomorphic gradient, the Kähler volume
projected by homogeneous holomorphic coordinates is invariant under the
diagonal action whose weights are multiplied by i. -/
theorem IsPositiveForm.measurePreserving_diagonalFlow_map_volume (hw : IsPositiveForm w)
    (f : FunR) (hp : IsProperMap f)
    (ha : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (hw.chartGradient f e) z)
    {Z : X → V(d)} (hh : ContMDiff I(n) I(d) ω Z) (c : Fin d → ℂ)
    (hwgt : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ i,
      fderiv ℂ (Z ∘ e.val.symm) z (hw.chartGradient f e z) i = c i * Z (e.val.symm z) i)
    (t : ℝ) :
    letI : MeasurableSpace X := borel X
    let μ := (hw.measureOfVolume hw.volume).map Z
    MeasurePreserving (diagonalFlow (fun i ↦ I * c i) t) μ μ := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  obtain ⟨Φ,hsm,hγ,hhol⟩ := hw.exists_rotated_gradient_flow f hp ha
  exact hw.measurePreserving_diagonalFlow_map_of_rotated_gradient Φ hγ hh c hwgt _
    (fun s ↦ hw.measurePreserving_rotated_gradient_flow f Φ hγ hsm hhol s) t

end LeanGeometry.Kahler
