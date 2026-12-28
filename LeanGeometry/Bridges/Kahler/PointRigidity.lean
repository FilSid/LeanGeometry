module

public import LeanGeometry.Bridges.Kahler.NormalizedTorus
import LeanGeometry.Bridges.Kahler.PointCone

/-! # The singular shrinker conclusion in dimension zero

The regular embedding is surjective, the current has no two-form
components and the normalized potential vanishes everywhere.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm
open KAWA Filter Set MeasureTheory Real Topology TopologicalSpace
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff TensorProduct

attribute [local instance] realEuclideanModel_manifold
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin 0 → ℂ) X] [IsManifold 𝓘(ℂ, Fin 0 → ℂ) ω X]
    [T2Space X] [SigmaCompactSpace X] [ConnectedSpace X] [T2Space Y]
    {w : ↥(closedForms 0 X)} {m l d : ℕ} {j : X → Y} {o : Y}
    {R M : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    [AddCommGroup M] [Module ℂ M] [Module R M] [IsScalarTower ℂ R M] [Module.Invertible R M]
local notation "T" => (Fin l → ℂˣ)
local notation "Laurent" => AddMonoidAlgebra ℂ (Fin l → ℤ)
local notation "V" => (Fin 0 → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

private local instance : MeasurableSpace Y := borel Y
private local instance : BorelSpace Y := ⟨rfl⟩

/-- The dimension-zero cone on the given affine space and its volume law. -/
theorem ricciFlatCone_of_point_shrinker (hw : IsPositiveForm w) {f : FunR}
    (heq : hw.ricci + ddC 0 X f = w)
    (hMom : hw.HasFiniteGradientMoments f)
    (hj : IsEmbedding j) (hd : DenseRange j) {F : Y → ℝ} (hF : IsProperMap F)
    (hlow : ∃ a, ∀ y, a ≤ F y) (hf : ∀ x, F (j x) = f x)
    (hdim : ringKrullDim R = 0)
    (χ : Y → R →ₐ[ℂ] ℂ) (hsurj : Function.Surjective χ)
    (hsmooth : range j = {y |
      (⟨RingHom.ker (χ y).toRingHom, RingHom.ker_isPrime _⟩ : PrimeSpectrum R) ∈
        Algebra.smoothLocus ℂ R})
    (p₀ : Fin d → R) (hgen : Algebra.adjoin ℂ (range p₀) = ⊤)
    {p : Y → Fin d → ℂ} (hcoord : ∀ y k, p y k = χ y (p₀ k))
    (hp : IsEmbedding p)
    (hchart : ∀ (e : Chart 0 X) z, z ∈ e.val.target →
      ContDiffAt ℂ ω ((p ∘ j) ∘ e.val.symm) z)
    (hlift : ∀ (e : Chart 0 X) x, x ∈ e.val.source →
      ∃ l : (Fin d → ℂ) → V, ContDiffAt ℂ ω l (p (j x)) ∧ (l ∘ p ∘ j) =ᶠ[𝓝 x] e.val)
    (A : T →* (R →ₐ[ℂ] R)) (ρ : R →ₗ[ℂ] R ⊗[ℂ] Laurent)
    (hρ : ∀ g a, A g a = splitTorusEval R g (ρ a))
    (δ : ℂ → T) (b : Fin l → ℝ) (hδ : ∀ z i, (δ z i : ℂ) = Complex.exp (b i * z))
    (hξ : ∀ x (e : Chart 0 X), x ∈ e.val.source →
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
      CartierTensor (n := 0) m j Φ Ψ χ (fun t ↦ δ t) B) :
    let G := fun y ↦ F y - F o
    let g : FunR := ContMDiffMap.const (-F o) + f
    Function.Surjective j ∧ Subsingleton Y ∧ (∀ y, G y = 0) ∧ w = 0 ∧
    hw.ricci = 0 ∧ ddC 0 X f = w ∧
    ∃ (P : Flow ℂ Y) (Q : Flow ℂ X)
      (hact : ∀ y t a, χ (P t y) a = χ y (A (δ t) a)) (he : ∀ t x, j (Q t x) = P t (j x)),
    let Φ := realTime Q
    let Ψ := realTime P
    let C := hC Φ Ψ (fun t x ↦ he t x) (fun y t a ↦ hact y t a)
    hw.IsRadialCone j o P Q G g ∧
    ∃ (s : M) (Ω : PositiveVolume 0 X) (b : ℝ),
      (∀ y, CartierFiber.eval M (χ y) s ≠ 0) ∧ ricciVolume Ω = 0 ∧
      (∀ (e : Chart 0 X) x, x ∈ e.val.source →
        log (Ω.density e (e.val x)) =
          log (Complex.normSq ((C.toCharts.coeff e (j x) s)⁻¹)) / (m : ℝ)) ∧
      (∀ x, hw.conePotential f Ω x = b + f x) ∧
      letI : MeasurableSpace X := borel X
      letI : MeasurableSpace Y := borel Y
      let μ := riemannianVolumeMeasure (I := realEuclideanModel 0) (M := X) (realMetricOfPositive w hw)
      let ν := hw.measureOfVolume Ω
      μ = ENNReal.ofReal (exp (-b)) • ν ∧
      μ.map j = ENNReal.ofReal (exp (-b)) • ν.map j ∧
      μ.map j (range j)ᶜ = 0 ∧ ν.map j (range j)ᶜ = 0 ∧
      IsFiniteMeasureOnCompacts (μ.map j) ∧ IsFiniteMeasureOnCompacts (ν.map j) ∧
      ∀ (a : ↥(closedForms 0 X)) (ha : IsPositiveForm a),
        ha.nonPluripolarTop j G = ENNReal.ofReal (exp (-b)) • ν.map j := by
  intro G g
  obtain ⟨hs,hy,hG⟩ := dense_range_chart_zero hd F o
  obtain ⟨hw₀,hψ⟩ := weakPotential_chart_zero w
  obtain ⟨hdd,P,Q,hact,he,hcone,hvol⟩ :=
    hw.normalized_rigidity_of_torus heq hMom hj hd hF hlow hf hdim χ hsurj hsmooth
      p₀ hgen hcoord hp hchart hlift A ρ hρ δ b hδ hξ huniq hpos hm B τ hτ hsemi hC
      ⊤ (by trivial) 0 (K := 0) (by simp) hψ
  exact ⟨hs,hy,hG,hw₀,hcone.1,hdd,P,Q,hact,he,hcone,hvol⟩

end LeanGeometry.Kahler.IsPositiveForm
