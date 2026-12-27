module

public import LeanGeometry.Geometry.Kahler.Intersections

/-! # Polynomial coefficients of mixed powers -/

public section
namespace KAWA
open Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff Topology
attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w₀ a b : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)}
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure (realEuclideanModel n) X (realMetric h)
local notation "V" => Fin n → ℂ

/-- Coefficients, including constant and leading terms, with the top-power
normalization. We use fixed interpolation nodes before integrating. -/
theorem coeff_topPower_polynomial (h₀ : IsKahler w₀) (a : ↥(closedForms n X))
    {p : Polynomial ℝ} (hd : p.degree < ↑(n+1))
    (he : ∀ t : ℝ, p.eval t = topPowerIntegral h₀ (w₀ + t • a)) (S : Finset (Fin n)) :
    p.coeff S.card = (n.choose S.card : ℝ) * mixedPowerIntegral h₀ a S := by
  let : IsFiniteMeasure μ(h₀) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  let D := Finset.range (n+1)
  let v : ℕ → ℝ := fun i ↦ i
  let B := fun i ↦ (Lagrange.basis D v i).coeff S.card
  let f := fun i ↦ relativeDet h₀ (w₀ + v i • a)
  have hi (i : ℕ) : Integrable (fun x ↦ (n.factorial : ℝ) * f i x * B i) μ(h₀) :=
    (((continuous_relativeDet h₀ _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _).mul_const _
  have hle : S.card ≤ n := by simpa only [Fintype.card_fin] using Finset.card_le_univ S
  have hc : (n.choose S.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hle) : 0 < (_ : ℝ)).ne'
  have hform (x : X) := mixedDetRatio_interpolation h₀ a S (achart V x)
    (show x ∈ (achart V x).val.source from mem_chart_source _ _)
  have h := congrArg (fun q : Polynomial ℝ ↦ q.coeff S.card)
    (Lagrange.eq_interpolate (show Set.InjOn v ↑D from Nat.cast_injective.injOn)
      (f := p) (by unfold D; rwa [Finset.card_range]))
  have hMI : mixedPowerIntegral h₀ a S =
      ∫ x, (∑ i ∈ D, (n.factorial : ℝ) * f i x * B i) / (n.choose S.card : ℝ) ∂μ(h₀) :=
    integral_congr_ae (Eventually.of_forall hform)
  rw [hMI]
  rw [integral_div, mul_div_cancel₀ _ hc, integral_finsetSum D
    (f := fun i x ↦ (n.factorial : ℝ) * f i x * B i) (fun i _ ↦ hi i)]
  simp only [integral_mul_const, integral_const_mul]
  simpa only [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    he, topPowerIntegral, B, f] using h

/-- The mixed integral depends only on the cohomology class of the inserted form. -/
theorem mixedPowerIntegral_eq_of_class_eq (h₀ : IsKahler w₀)
    (ha : classOf n X a = classOf n X b) (S : Finset (Fin n)) :
    mixedPowerIntegral h₀ a S = mixedPowerIntegral h₀ b S := by
  obtain ⟨p,hd,he⟩ := topPowerIntegral_polynomial h₀ w₀ a
  have hb (t : ℝ) : p.eval t = topPowerIntegral h₀ (w₀ + t • b) := by
    rw [he]
    exact topPowerIntegral_eq_of_class_eq h₀ (by rw [map_add, map_smul, ha, map_add, map_smul])
  have hle : S.card ≤ n := by simpa only [Fintype.card_fin] using Finset.card_le_univ S
  apply mul_left_cancel₀ (Nat.cast_pos.mpr (Nat.choose_pos hle) : 0 < (n.choose S.card : ℝ)).ne'
  rw [← coeff_topPower_polynomial h₀ a hd he, ← coeff_topPower_polynomial h₀ b hd hb]

end KAWA
