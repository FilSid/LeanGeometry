module

public import LeanGeometry.Bridges.Kahler.TruncatedVolume

/-! # Normalized top measure on a normal variety

Use the non-pluripolar product on the smooth locus extended by zero
across its complement. This is the non-pluripolar convention, and
makes no assertion about the comparison with a recursive product.
The determinant in each strict truncation uses an arbitrary reference
metric. The resulting ambient measure is uniquely determined by its
regular restriction and zero mass on the complement.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA MeasureTheory Set
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X Y : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w b : ↥(closedForms n X)} [MeasurableSpace Y]
local notation "V" => (Fin n → ℂ)
local notation "J" => realEuclideanModel n
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- For a potential smooth on the regular part, extend the normalized
non-pluripolar top product by zero. -/
@[expose] noncomputable def nonPluripolarTop (hb : IsPositiveForm b) (j : X → Y) (F : Y → ℝ) :
    Measure Y :=
  letI : MeasurableSpace X := borel X
  (hb.nonPluripolarVolume (F ∘ j)).map j

/-- Evaluating the ambient product in any reference metric gives the
pushforward of the Riemannian volume of the regular complex Hessian. -/
theorem nonPluripolarTop_eq (hb : IsPositiveForm b) (hw : IsPositiveForm w)
    {j : X → Y} {F : Y → ℝ} {f : FunR} (hF : ∀ x, F (j x) = f x)
    (hf : ddC n X f = w) :
    letI : MeasurableSpace X := borel X
    hb.nonPluripolarTop j F =
      (riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive w hw)).map j := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  rw [nonPluripolarTop, show F ∘ j = (f : X → ℝ) from funext hF,
    hb.nonPluripolarVolume_eq hw hf]

/-- A Borel measure with any extra mass on the singular locus cannot
satisfy this characterization, even when the total volume is infinite. -/
theorem eq_nonPluripolarTop_iff (hb : IsPositiveForm b) (hw : IsPositiveForm w)
    {j : X → Y} (hj : @Measurable X Y (borel X) _ j) (hr : MeasurableSet (range j))
    {F : Y → ℝ} {f : FunR} (hF : ∀ x, F (j x) = f x)
    (hf : ddC n X f = w) (ν : Measure Y) :
    letI : MeasurableSpace X := borel X
    let μ := riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive w hw)
    ν = hb.nonPluripolarTop j F ↔
      ν (range j)ᶜ = 0 ∧ ∀ s : Set Y, MeasurableSet s → s ⊆ range j → ν s = μ (j ⁻¹' s) := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  intro μ
  rw [hb.nonPluripolarTop_eq hw hF hf]
  change ν = μ.map j ↔ _
  have hz : μ.map j (range j)ᶜ = 0 := by
    rw [Measure.map_apply hj hr.compl]
    simp
  constructor
  · rintro rfl
    exact ⟨hz,fun s hs _ ↦ Measure.map_apply hj hs⟩
  rintro ⟨hν,he⟩
  have hn : ν.restrict (range j) = ν := Measure.restrict_eq_self_of_ae_mem hν
  have hm : (μ.map j).restrict (range j) = μ.map j := Measure.restrict_eq_self_of_ae_mem hz
  rw [← hn,← hm]
  ext s hs
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs,
    he _ (hs.inter hr) inter_subset_right, Measure.map_apply hj (hs.inter hr)]

end LeanGeometry.Kahler.IsPositiveForm
