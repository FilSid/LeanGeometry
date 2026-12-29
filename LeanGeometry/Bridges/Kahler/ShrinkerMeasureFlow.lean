module

public import LeanGeometry.Bridges.Kahler.ShrinkerMeasureChange
public import LeanGeometry.Geometry.Kahler.ScalarTransport
import LeanGeometry.Bridges.Kahler.FiberVarianceTransportVolume
import Mathlib.Tactic.Ring

/-! # Normalized transport by a descended gradient flow

Use the homeomorphism at negative time for the pullback measure.
The identity holds for every real time and every measurable invariant
base subset. No positivity of Ricci or fiber assumption is needed.
-/

public section
namespace LeanGeometry.Kahler

open KAWA MeasureTheory Filter Set
open Real (exp)
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped ContDiff Manifold ENNReal

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "μ(" a "," h ")" =>
  riemannianVolumeMeasure (I := realEuclideanModel n) (M := X) (realMetricOfPositive a h)

/-- The weighted scalar transport is a constant times pullback by the
time map. The ambient and fiber exponents are kept separate. -/
theorem IsPositiveForm.withDensity_scalarTransport_eq_map (hw : IsPositiveForm w)
    (he : hw.ricci + ddC n X f = a • w)
    (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    (r : ℕ) (s : ℝ) :
    letI : MeasurableSpace X := borel X
    let ε := exp (-2 * a * s)
    μ(w,hw).withDensity (fun x ↦ ENNReal.ofReal (hw.scalarTransport Φ (a * r) s x)) =
      ENNReal.ofReal ((ε ^ r)⁻¹ * ε ^ n) • μ(w,hw).map (Φ (-s)) := by
  intro ε
  let : MeasurableSpace X := borel X
  obtain ⟨hΦ,p,hp,_⟩ := hw.exists_scalarTransport_volume he Φ hγ hreg r s
  have hi := (hw.exists_scalarTransport_volume he Φ hγ hreg r (-s)).1
  have hε : 0 < ε := Real.exp_pos _
  have hk : 0 ≤ (ε ^ r)⁻¹ * ε ^ n := by positivity
  have h := hw.measureOfVolume_eq_map_of_biholomorphic hw (scaleVolume hw.volume p)
    hw.volume (Φ.toHomeomorph s) hΦ hi hk (by
      intro e j z hz hj
      change exp (p (e.val.symm z)) * hw.volume.density e z = _
      rw [hp]
      exact hw.scalarTransport_volume_chart he Φ hγ hreg r s e j hz hj)
  rw [hw.measureOfVolume_scaleVolume,hw.measureOfVolume_volume] at h
  simp only [hp] at h
  exact h

/-- The normalized pushforward equals the pullback of the projected
volume by the descended flow with the base-dimensional scaling. -/
theorem IsPositiveForm.map_scalarTransport_eq_of_equivariant (hw : IsPositiveForm w)
    (he : hw.ricci + ddC n X f = a • w)
    (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    {Y : Type*} [TopologicalSpace Y] {π : X → Y} (hπ : Continuous π)
    (Ψ : Flow ℝ Y) (heq : ∀ t x, π (Φ t x) = Ψ t (π x))
    {S : Set Y} (hS : @MeasurableSet Y (borel Y) S) (hinv : IsInvariant Ψ S)
    {d r : ℕ} (hn : n = d + r) (s : ℝ) :
    letI : MeasurableSpace X := borel X
    letI : MeasurableSpace Y := borel Y
    let M := μ(w,hw)
    let ρ := fun x ↦ ENNReal.ofReal (hw.scalarTransport Φ (a * r) s x)
    ((M.withDensity ρ).map π).restrict S =
      ENNReal.ofReal (exp (-2 * a * d * s)) • ((M.map π).restrict S).map (Ψ (-s)) := by
  intro M ρ
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  have hpre : Ψ (-s) ⁻¹' S = S := by
    ext y
    refine ⟨fun hy ↦ ?_,fun hy ↦ hinv _ hy⟩
    have h := hinv s (show Ψ (-s) y ∈ S from hy)
    rwa [← Ψ.map_add,add_neg_cancel,Ψ.map_zero_apply] at h
  have hscale : (exp (-2 * a * s) ^ r)⁻¹ * exp (-2 * a * s) ^ n =
      exp (-2 * a * d * s) := by
    rw [hn,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_neg,← Real.exp_add,Nat.cast_add]
    congr 1
    ring
  have hM := hw.withDensity_scalarTransport_eq_map he Φ hγ hreg r s
  dsimp only at hM
  rw [hscale] at hM
  have hΦ : Measurable (Φ (-s)) := (Φ.continuous_toFun _).measurable
  have hΨ : Measurable (Ψ (-s)) := (Ψ.continuous_toFun _).measurable
  have hh : π ∘ Φ (-s) = Ψ (-s) ∘ π := funext (heq (-s))
  unfold M ρ
  rw [hM,Measure.map_smul _ hπ.measurable.aemeasurable,Measure.map_map hπ.measurable hΦ,
    hh,← Measure.map_map hΨ hπ.measurable,Measure.restrict_smul,Measure.restrict_map hΨ hS,hpre]

end LeanGeometry.Kahler
