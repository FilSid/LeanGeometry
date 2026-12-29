module

public import LeanGeometry.Bridges.Kahler.DiracRellichNorm
public import LeanGeometry.Geometry.Kahler.DiracDegreeBounds
import LeanGeometry.Analysis.Matrix.CompactHermitianBounds
import LeanGeometry.LinearAlgebra.DiracExteriorDerivative
import LeanGeometry.LinearAlgebra.DiracExteriorPosDef

/-! # Chart bounds for the antiholomorphic derivatives of polyvectors -/

public section

noncomputable section

namespace LeanGeometry.Kahler.PolySection

open KAWA LeanGeometry LeanGeometry.Exterior Matrix MeasureTheory Set
open scoped ComplexOrder ContDiff Kronecker Manifold Matrix.Norms.Elementwise

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w : ↥(closedForms n X)} {hw : IsPositiveForm w} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}

local notation "V" => (Fin n → ℂ)
local notation "W" => (Finset (Fin n) → ℂ)

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- On a compact subset of a chart, the sum of the ordinary squared
`L²` norms of the antiholomorphic coordinate derivatives is controlled
by the global weighted derivative energy. -/
theorem exists_barPair_chart_lower_bound (μ : Measure V) [μ.IsAddHaarMeasure]
    (e : Chart n X) {K : Set V} (hK : IsCompact K) (hKt : K ⊆ e.val.target) :
    letI : MeasurableSpace X := borel X
    ∃ c > (0 : ℝ), ∀ u : PolySection hw f,
      c * (∑ p : Fin n × Finset (Fin n), ∫ z in K,
        ‖wirtingerBar (u.coeff e) z (Pi.single p.1 1) p.2‖ ^ 2 ∂μ) ≤
        ∫ x, (u.barPair u x).re ∂(hw.weightedVolume f) := by
  let G := metricMatrix w e
  let H (z : V) := lift (G z)
  let A (z : V) := (G z)⁻¹ ⊗ₖ H z
  have hG : ContinuousOn G K :=
    fun z hz ↦ (metricMatrix_smooth w e (hKt hz)).continuousAt.continuousWithinAt
  have hGinv : ContinuousOn (fun z ↦ (G z)⁻¹) K := by
    intro z hz
    have hinv : ContinuousAt (fun B : M n ↦ B⁻¹) (G z) :=
      continuousAt_matrix_inv (G z)
        (by simpa only [Ring.inverse_eq_inv'] using
          continuousAt_inv₀ (show (G z).det ≠ 0 from (hw.posDef e (hKt hz)).det_pos.ne'))
    exact hinv.comp_continuousWithinAt (hG z hz)
  have hH : ContinuousOn H K := (contDiff_lift n).continuous.comp_continuousOn hG
  have hA : ContinuousOn A K := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_matrix fun i j ↦
      (hGinv.domRestrict.matrix_elem i.1 j.1).mul (hH.domRestrict.matrix_elem i.2 j.2)
  have hApos (z : V) (hz : z ∈ K) : (A z).PosDef :=
    (hw.posDef e (hKt hz)).inv.kronecker (lift_posDef (hw.posDef e (hKt hz)))
  obtain ⟨c, hc, _, _, hbounds⟩ := hw.exists_chart_integral_bounds_of_posDef f μ e hK hKt hA hApos
  refine ⟨c, hc, fun u ↦ ?_⟩
  let v (z : V) (p : Fin n × Finset (Fin n)) : ℂ :=
    wirtingerBar (u.coeff e) z (Pi.single p.1 1) p.2
  let g (x : X) : ℝ := (u.barPair u x).re
  have hv : ContinuousOn v K := by
    intro z hz
    have hfd := ((u.smooth e (hKt hz)).fderiv_right (m := 1) (by simp)).continuousAt
    apply ContinuousAt.continuousWithinAt
    refine continuousAt_pi.mpr fun p ↦ (continuous_apply p.2).continuousAt.comp ?_
    exact (((hfd.clm_apply (continuousAt_const (y := (Pi.single p.1 1 : V)))).add
      ((hfd.clm_apply continuousAt_const).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹)
  have hgC : Continuous g := Complex.continuous_re.comp (u.barPair_continuous u)
  have heq (z : V) (hz : z ∈ K) : g (e.val.symm z) = (star (v z) ⬝ᵥ A z *ᵥ v z).re := by
    rw [show g (e.val.symm z) = (u.barPair u (e.val.symm z)).re from rfl,
      u.barPair_chart u e (hKt hz)]
    simp only [raisedBar, mulVec_sum, mulVec_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul]
    exact (congrArg Complex.re (star_dotProduct_kronecker_mulVec (G z)⁻¹ (H z)
      (fun i ↦ wirtingerBar (u.coeff e) z (Pi.single i 1)))).symm
  have hgi : Integrable g (hw.weightedVolume f) := by
    have := hw.weightedVolume_isFiniteMeasureOnCompacts f
    exact hgC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact (hbounds hv hgC.stronglyMeasurable heq).1.trans
    (setIntegral_le_integral hgi (Filter.Eventually.of_forall u.barPair_nonneg))

end LeanGeometry.Kahler.PolySection
