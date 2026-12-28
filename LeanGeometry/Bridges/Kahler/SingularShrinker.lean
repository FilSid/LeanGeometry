module

public import LeanGeometry.Bridges.Kahler.NormalizedTorus
public import LeanGeometry.Bridges.Kahler.CurrentAgreement
public import LeanGeometry.Bridges.Kahler.CurrentPositive

/-! # Ricci-flat cone structure for the original shrinking current

Xu–Zhang, Theorem 1.5 in positive dimension. The regular set is
presented by a complex atlas in an affine embedding, the polarized
action by split torus coactions and the Cartier power by an equivariant
invertible module with its anticanonical tensor on the regular part.
The formula for the global normalized top measure uses the
non-pluripolar convention.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm
open KAWA Filter Set MeasureTheory Real Topology TopologicalSpace
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff TensorProduct ComplexOrder Distributions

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

/-- The given current is the complex Hessian of the canonical radial
potential, with the given polarization and one nowhere vanishing frame.
Input positivity is not needed separately for these scalar tests. -/
theorem ricciFlatCone_of_singular_shrinker (hw : IsPositiveForm w) {f : FunR}
    (heq : hw.ricci + ddC (n + 1) X f = w)
    (hMom : hw.HasFiniteGradientMoments f)
    (hj : IsEmbedding j) (hd : DenseRange j) {F : Y → ℝ} (hF : IsProperMap F)
    (hlow : ∃ a, ∀ y, a ≤ F y) (hf : ∀ x, F (j x) = f x)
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
    (hlift : ∀ (e : Chart (n + 1) X) x, x ∈ e.val.source →
      ∃ l : (Fin d → ℂ) → V, ContDiffAt ℂ ω l (p (j x)) ∧ (l ∘ p ∘ j) =ᶠ[𝓝 x] e.val)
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
  intro G g
  obtain ⟨U,ψ,hU,_,⟨K,hb⟩,hψ,_⟩ := hT o
  obtain ⟨hdd,P,Q,hact,he,hcone,hvol⟩ :=
    hw.normalized_rigidity_of_torus heq hMom hj hd hF hlow hf hdim χ hsurj hsmooth
      p₀ hgen hcoord hp hchart hlift A ρ hρ δ b hδ hξ huniq hpos hm B τ hτ hsemi hC U hU ψ hb hψ
  have : Nonempty Y := ⟨o⟩
  have hcone' := hcone
  obtain ⟨hR,hg,_,_,_,hproper,_,_,_,_,_,_,hgf,_⟩ := hcone'
  have hcur : hw.IsCurrentHessian j p hchart T₀ G :=
    hw.isCurrentHessian_of_regular hj hproper hdim χ hsurj hsmooth p₀ hgen hcoord hp hchart
      g hg hgf hR T₀ hT
  exact ⟨hR,hdd,hcur,hw.current_nonneg_of_hessian hj hdim χ hsurj hsmooth p₀ hgen hcoord hp
    hchart g hg hgf hcur,P,Q,hact,he,hcone,hvol⟩

end LeanGeometry.Kahler.IsPositiveForm
