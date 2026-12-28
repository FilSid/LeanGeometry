module

import LeanGeometry.Bridges.Kahler.SingularShrinker
import LeanGeometry.Geometry.Kahler.ChartLift
import LeanGeometry.Bridges.Kahler.AffineProjectionShell
import LeanGeometry.Bridges.Kahler.AmbientMoments
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Filter Set MeasureTheory Real Topology TopologicalSpace
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff TensorProduct ComplexOrder Distributions ENNReal

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin (n + 1) → ℂ) X] [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω X]
    [T2Space X] [SigmaCompactSpace X] [ConnectedSpace X] [T2Space Y]
    {w : ↥(closedForms (n + 1) X)} {m l d : ℕ} {j : X → Y} {o : Y}
    {R M : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    [AddCommGroup M] [Module ℂ M] [Module R M] [IsScalarTower ℂ R M] [Module.Invertible R M]
local notation "T" => (Fin l → ℂˣ)
local notation "Laurent" => AddMonoidAlgebra ℂ (Fin l → ℤ)
local notation "V" => (Fin (n + 1) → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

private local instance : MeasurableSpace Y := borel Y
private local instance : BorelSpace Y := ⟨rfl⟩

local notation "W" => (Fin d → ℂ)
local notation "Test" => 𝓓((⊤ : Opens W), ℝ)
local notation "Coeff" => (Fin n → Matrix (Fin d) (Fin d) ℂ)

example (hw : IsPositiveForm w) {f : FunR}
    (heq : hw.ricci + ddC (n + 1) X f = w)
    (hj : IsEmbedding j) (hd : DenseRange j) {F : Y → ℝ} (hF : IsProperMap F)
    (hlow : ∃ a, ∀ y, a ≤ F y) (hf : ∀ x, F (j x) = f x)
    (hMom :
      letI : MeasurableSpace X := borel X
      letI : MeasurableSpace Y := borel Y
      let μ := riemannianVolumeMeasure (I := realEuclideanModel (n + 1)) (M := X)
        (realMetricOfPositive w hw)
      let L := Function.extend j (fun x ↦ Real.sqrt (hw.gradientSq f x)) 0
      ∀ q : ℝ, 0 ≤ q → (∫⁻ y, ENNReal.ofReal (L y ^ q) * ENNReal.ofReal (exp (-F y))
        ∂(((n + 1).factorial : ℝ≥0∞) • μ.map j)) < ⊤)
    (hdim : ringKrullDim R = ↑(n + 1 : ℕ))
    (χ : Y → R →ₐ[ℂ] ℂ) (hsurj : Function.Surjective χ)
    (hsmooth : range j = {y |
      (⟨RingHom.ker (χ y).toRingHom, RingHom.ker_isPrime _⟩ : PrimeSpectrum R) ∈
        Algebra.smoothLocus ℂ R})
    (p₀ : Fin d → R) (hgen : Algebra.adjoin ℂ (range p₀) = ⊤)
    {p : Y → Fin d → ℂ} (hcoord : ∀ y k, p y k = χ y (p₀ k))
    (hp : IsEmbedding p)
    (hchart : ∀ (e : Chart (n + 1) X) z, z ∈ e.val.target →
      ContDiffAt ℂ ω ((p ∘ j) ∘ e.val.symm) z)
    (hinj : ∀ (e : Chart (n + 1) X) z, z ∈ e.val.target →
      Function.Injective (fderiv ℂ ((p ∘ j) ∘ e.val.symm) z))
    (A : T →* (R →ₐ[ℂ] R)) (ρ : R →ₗ[ℂ] R ⊗[ℂ] Laurent)
    (hρ : ∀ g a, A g a = splitTorusEval R g (ρ a))
    (δ : ℂ → T) (b : Fin l → ℝ) (hδ : ∀ z i, (δ z i : ℂ) = Complex.exp (b i * z))
    (hξ : ∀ x (e : Chart (n + 1) X), x ∈ e.val.source →
      HasDerivAt (fun t : ℝ ↦ fun k ↦ χ (j x) (A (δ (t * Complex.I)) (p₀ k)))
        (fderiv ℂ ((p ∘ j) ∘ e.val.symm) (e.val x) (Complex.I • hw.chartGradient f e (e.val x))) 0)
    (huniq : ∀ ξ : R →ₐ[ℂ] ℂ, (∀ g a, ξ (A g a) = ξ a) → ξ = χ o)
    (hpos : ∀ (ξ : T →* ℂ) (r : ℝ) (a : R), a ≠ 0 → ξ ≠ 1 →
      (∀ g, A g a = ξ g • a) → (∀ z, ξ (δ z) = Complex.exp (r * z)) → 0 < r)
    (hm : 0 < m)
    (B : T →* Module.End ℂ M) (τ : M →ₗ[ℂ] M ⊗[ℂ] Laurent)
    (hτ : ∀ g s, B g s = splitTorusEval M g (τ s))
    (hsemi : ∀ g (a : R) s, B g (a • s) = A g a • B g s)
    (hC : ∀ (Φ : Flow ℝ X) (Ψ : Flow ℝ Y), (∀ t x, j (Φ t x) = Ψ t (j x)) →
      (∀ y (t : ℝ) a, χ (Ψ t y) a = χ y (A (δ t) a)) →
      CartierTensor (n := n + 1) m j Φ Ψ χ (fun t ↦ δ t) B)
    (T₀ : Coeff → Test →+ ℂ)
    (hT : ∀ y : Y, ∃ (U : Opens Y) (ψ : X → ℝ), y ∈ U ∧
      hw.HasLocalPotential j hj.continuous p hchart T₀ U ψ) :
    let G := fun y ↦ F y - F o
    let g : FunR := ContMDiffMap.const (-F o) + f
    hw.ricci = 0 ∧ ddC (n + 1) X f = w ∧
    hw.IsCurrentHessian j p hchart T₀ G ∧
    (∀ (a : Fin n → W) (η : Test), (∀ z, 0 ≤ η z) →
      0 ≤ T₀ (fun i ↦ Matrix.vecMulVec (star (a i)) (a i)) η) ∧
    ∃ (P : Flow ℂ Y) (Q : Flow ℂ X)
      (hact : ∀ y t a, χ (P t y) a = χ y (A (δ t) a)) (he : ∀ t x, j (Q t x) = P t (j x)),
    let Φ := realTime Q
    let Ψ := realTime P
    let C := hC Φ Ψ (fun t x ↦ he t x) (fun y t a ↦ hact y t a)
    hw.IsRadialCone j o P Q G g ∧
    ∃ (s : M) (Ω : PositiveVolume (n + 1) X) (b : ℝ),
      (∀ y, CartierFiber.eval M (χ y) s ≠ 0) ∧ ricciVolume Ω = 0 ∧
      (∀ (e : Chart (n + 1) X) x, x ∈ e.val.source →
        log (Ω.density e (e.val x)) =
          log (Complex.normSq ((C.toCharts.coeff e (j x) s)⁻¹)) / (m : ℝ)) ∧
      (∀ x, hw.conePotential f Ω x = b + f x) ∧
      letI : MeasurableSpace X := borel X
      letI : MeasurableSpace Y := borel Y
      let μ := riemannianVolumeMeasure (I := realEuclideanModel (n + 1)) (M := X) (realMetricOfPositive w hw)
      let ν := hw.measureOfVolume Ω
      μ = ENNReal.ofReal (exp (-b)) • ν ∧
      μ.map j = ENNReal.ofReal (exp (-b)) • ν.map j ∧
      μ.map j (range j)ᶜ = 0 ∧ ν.map j (range j)ᶜ = 0 ∧
      IsFiniteMeasureOnCompacts (μ.map j) ∧ IsFiniteMeasureOnCompacts (ν.map j) ∧
      ∀ (a : ↥(closedForms (n + 1) X)) (ha : IsPositiveForm a),
        ha.nonPluripolarTop j G = ENNReal.ofReal (exp (-b)) • ν.map j := by
  have hj' := isOpenEmbedding_of_smoothLocus hj χ hsmooth p₀ hgen hcoord hp.continuous
  let L := Function.extend j (fun x ↦ Real.sqrt (hw.gradientSq f x)) 0
  have hL (x : X) : L (j x) = Real.sqrt (hw.gradientSq f x) :=
    hj.injective.extend_apply _ _ x
  have hmom := (hw.hasFiniteGradientMoments_iff_map f hj' hf hL).mpr hMom
  have hlift (e : Chart (n + 1) X) (x : X) (hx : x ∈ e.val.source) :=
    (chartLift_iff_injective_fderiv (p ∘ j) e hx
      (hchart e _ (e.val.map_source hx))).mpr (hinj e _ (e.val.map_source hx))
  exact hw.ricciFlatCone_of_singular_shrinker heq hmom hj hd hF hlow hf hdim χ hsurj hsmooth p₀ hgen hcoord hp hchart hlift A ρ hρ δ b hδ hξ huniq hpos hm B τ hτ hsemi hC T₀ hT

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.ricciFlatCone_of_singular_shrinker
