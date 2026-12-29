module

import LeanGeometry.Bridges.Kahler.SingularShrinker
import LeanGeometry.Bridges.Kahler.PointRigidity
import LeanGeometry.Geometry.Kahler.ChartLift
import LeanGeometry.Bridges.Kahler.AffineProjectionShell
import LeanGeometry.Bridges.Kahler.AmbientMoments
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Set MeasureTheory Real Topology TopologicalSpace
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff TensorProduct ComplexOrder Distributions ENNReal

attribute [local instance] realEuclideanModel_manifold

section
variable {n : ℕ}
variable {Y X : Type*} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace X]
  [T2Space X] [SigmaCompactSpace X] [ConnectedSpace X]
  [ChartedSpace (Fin (n + 1) → ℂ) X] [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω X]
  {R : Type*} [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
  [IsDomain R] [IsIntegrallyClosed R]
  {M : Type*} [AddCommGroup M] [Module ℂ M] [Module R M] [IsScalarTower ℂ R M]
  [Module.Invertible R M] {l m d : ℕ}

local notation "V" => (Fin (n + 1) → ℂ)
local notation "SM" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
local notation "W" => (Fin d → ℂ)
local notation "TT" => (Fin l → ℂˣ)
local notation "Lau" => AddMonoidAlgebra ℂ (Fin l → ℤ)
local notation "Test" => 𝓓((⊤ : Opens W), ℝ)
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
private local instance : MeasurableSpace Y := borel Y
private local instance : BorelSpace Y := ⟨rfl⟩

example
    (dim : ringKrullDim R = ↑((n + 1) : ℕ))
    (o : Y) (ev : Y → R →ₐ[ℂ] ℂ) (points : Function.Surjective ev)
    (j : X → Y) (inc : IsEmbedding j) (dense : DenseRange j)
    (reg : range j = {y | (⟨RingHom.ker (ev y).toRingHom, RingHom.ker_isPrime _⟩ :
        PrimeSpectrum R) ∈ Algebra.smoothLocus ℂ R})
    (a : Fin d → R) (gen : Algebra.adjoin ℂ (range a) = ⊤)
    (p : Y → W) (coord : ∀ y i, p y i = ev y (a i)) (emb : IsEmbedding p)
    (hol : ∀ (e : Chart (n + 1) X) z, z ∈ e.val.target →
      ContDiffAt ℂ ω ((p ∘ j) ∘ e.val.symm) z)
    (imm : ∀ (e : Chart (n + 1) X) x, x ∈ e.val.source →
      Function.Injective (fderiv ℂ ((p ∘ j) ∘ e.val.symm) (e.val x)))
    (A : TT →* (R →ₐ[ℂ] R)) (ρ : R →ₗ[ℂ] R ⊗[ℂ] Lau)
    (algebraic : ∀ t u, A t u = splitTorusEval R t (ρ u))
    (fixed : ∀ x : R →ₐ[ℂ] ℂ, (∀ t u, x (A t u) = x u) → x = ev o)
    (ξ : Fin l → ℝ) (δ : ℂ → TT) (oneparam : ∀ z i, (δ z i : ℂ) = Complex.exp (ξ i * z))
    (positive : ∀ (η : TT →* ℂ) (r : ℝ) (u : R), u ≠ 0 → η ≠ 1 →
      (∀ t, A t u = η t • u) → (∀ z, η (δ z) = Complex.exp (r * z)) → 0 < r)
    (index : 0 < m) (B : TT →* Module.End ℂ M) (τ : M →ₗ[ℂ] M ⊗[ℂ] Lau)
    (action : ∀ t s, B t s = splitTorusEval M t (τ s))
    (semi : ∀ t (u : R) s, B t (u • s) = A t u • B t s)
    (canonical : ∀ (q : Flow ℝ X) (r : Flow ℝ Y), (∀ t x, j (q t x) = r t (j x)) →
      (∀ y (t : ℝ) u, ev (r t y) u = ev y (A (δ t) u)) →
      CartierTensor (n := (n + 1)) m j q r ev (fun t ↦ δ t) B)
    (w : ↥(closedForms (n + 1) X)) (K : IsPositiveForm w)
    (T : (Fin n → Matrix (Fin d) (Fin d) ℂ) → Test →+ ℂ)
    (pot : ∀ y : Y, ∃ (U : Opens Y) (ψ : X → ℝ), y ∈ U ∧
      K.HasLocalPotential j inc.continuous p hol T U ψ)
    (F : Y → ℝ) (proper : IsProperMap F) (lower : ∃ c, ∀ y, c ≤ F y)
    (f : SM) (restriction : ∀ x, F (j x) = f x)
    (reeb : ∀ x (e : Chart (n + 1) X), x ∈ e.val.source →
      HasDerivAt (fun t : ℝ ↦ fun i ↦ ev (j x) (A (δ (t * Complex.I)) (a i)))
        (fderiv ℂ ((p ∘ j) ∘ e.val.symm) (e.val x) (Complex.I • K.chartGradient f e (e.val x))) 0)
    (mom : let μ := riemannianVolumeMeasure (I := realEuclideanModel (n + 1)) (M := X)
                       (realMetricOfPositive w K)
           let L := Function.extend j (fun x ↦ √(K.gradientSq f x)) 0
           ∀ r : ℝ, 0 ≤ r → (∫⁻ y, ENNReal.ofReal ((L y) ^ r) *
             ENNReal.ofReal (exp (-F y)) ∂((((n + 1) : ℕ).factorial : ℝ≥0∞) • μ.map j)) < ⊤)
    (soliton : K.ricci + ddC (n + 1) X f = w) :
    let G := fun y ↦ F y - F o
    let g : SM := ContMDiffMap.const (-F o) + f
    K.ricci = 0 ∧ ddC (n + 1) X f = w ∧
    K.IsCurrentHessian j p hol T G ∧
    (∀ (u : Fin n → W) (η : Test), (∀ z, 0 ≤ η z) →
      0 ≤ T (fun i ↦ Matrix.vecMulVec (star (u i)) (u i)) η) ∧
    ∃ (P : Flow ℂ Y) (Q : Flow ℂ X)
      (act : ∀ y z u, ev (P z y) u = ev y (A (δ z) u)) (eqv : ∀ z x, j (Q z x) = P z (j x)),
      let D := canonical (realTime Q) (realTime P) (fun t x ↦ eqv t x) (fun y t u ↦ act y t u)
      K.IsRadialCone j o P Q G g ∧ (∀ y, 0 ≤ G y) ∧
      ∃ (s : M) (Ω : PositiveVolume (n + 1) X) (c : ℝ), 0 < c ∧
        (∀ y, CartierFiber.eval M (ev y) s ≠ 0) ∧ ricciVolume Ω = 0 ∧
        (∀ (e : Chart (n + 1) X) x, x ∈ e.val.source →
          log (Ω.density e (e.val x)) =
            log (Complex.normSq ((D.toCharts.coeff e (j x) s)⁻¹)) / (m : ℝ)) ∧
        let ν := (K.measureOfVolume Ω).map j
        IsFiniteMeasureOnCompacts ν ∧ ν (range j)ᶜ = 0 ∧
        ∀ (v : ↥(closedForms (n + 1) X)) (h : IsPositiveForm v),
          h.nonPluripolarTop j G = ENNReal.ofReal c • ν ∧
          h.nonPluripolarTop j G (range j)ᶜ = 0 ∧
          IsFiniteMeasureOnCompacts (h.nonPluripolarTop j G) := by
  intro G g
  have hopen := isOpenEmbedding_of_smoothLocus inc ev reg a gen coord emb.continuous
  let L := Function.extend j (fun x ↦ √(K.gradientSq f x)) 0
  have hL (x : X) : L (j x) = √(K.gradientSq f x) := inc.injective.extend_apply _ _ x
  have hM := (K.hasFiniteGradientMoments_iff_map f hopen restriction hL).mpr mom
  have lift (e : Chart (n + 1) X) (x : X) (hx : x ∈ e.val.source) :=
    (chartLift_iff_injective_fderiv (p ∘ j) e hx (hol e _ (e.val.map_source hx))).mpr (imm e x hx)
  obtain ⟨flat,hess,ht,htpos,P,Q,act,eqv,cone,
      s,Ω,b,hs,hΩ,hframe,_,_,hvol,hzero,hzero',hfin,hfin',hMA⟩ :=
    K.ricciFlatCone_of_singular_shrinker soliton hM inc dense proper lower restriction dim ev points reg
      a gen coord emb hol lift A ρ algebraic δ ξ oneparam reeb fixed positive
      index B τ action semi canonical T pot
  refine ⟨flat,hess,ht,htpos,P,Q,act,eqv,cone,cone.nonneg,s,Ω,exp (-b),exp_pos _,hs,hΩ,hframe,
    hfin',hzero',?_⟩
  intro v hv
  refine ⟨hMA v hv,?_,?_⟩
  · rw [hMA v hv, ← hvol]
    exact hzero
  · rw [hMA v hv, ← hvol]
    exact hfin

end

section
local notation "N" => (0 : ℕ)
variable {Y X : Type*} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace X]
  [T2Space X] [SigmaCompactSpace X] [ConnectedSpace X]
  [ChartedSpace (Fin N → ℂ) X] [IsManifold 𝓘(ℂ, Fin N → ℂ) ω X]
  {R : Type*} [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
  [IsDomain R] [IsIntegrallyClosed R]
  {M : Type*} [AddCommGroup M] [Module ℂ M] [Module R M] [IsScalarTower ℂ R M]
  [Module.Invertible R M] {l m d : ℕ}

local notation "V" => (Fin N → ℂ)
local notation "SM" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
local notation "W" => (Fin d → ℂ)
local notation "TT" => (Fin l → ℂˣ)
local notation "Lau" => AddMonoidAlgebra ℂ (Fin l → ℤ)

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
private local instance : MeasurableSpace Y := borel Y
private local instance : BorelSpace Y := ⟨rfl⟩

example
    (dim : ringKrullDim R = 0)
    (o : Y) (ev : Y → R →ₐ[ℂ] ℂ) (points : Function.Surjective ev)
    (j : X → Y) (inc : IsEmbedding j) (dense : DenseRange j)
    (reg : range j = {y | (⟨RingHom.ker (ev y).toRingHom, RingHom.ker_isPrime _⟩ :
        PrimeSpectrum R) ∈ Algebra.smoothLocus ℂ R})
    (a : Fin d → R) (gen : Algebra.adjoin ℂ (range a) = ⊤)
    (p : Y → W) (coord : ∀ y i, p y i = ev y (a i)) (emb : IsEmbedding p)
    (hol : ∀ (e : Chart N X) z, z ∈ e.val.target →
      ContDiffAt ℂ ω ((p ∘ j) ∘ e.val.symm) z)
    (imm : ∀ (e : Chart N X) x, x ∈ e.val.source →
      Function.Injective (fderiv ℂ ((p ∘ j) ∘ e.val.symm) (e.val x)))
    (A : TT →* (R →ₐ[ℂ] R)) (ρ : R →ₗ[ℂ] R ⊗[ℂ] Lau)
    (algebraic : ∀ t u, A t u = splitTorusEval R t (ρ u))
    (fixed : ∀ x : R →ₐ[ℂ] ℂ, (∀ t u, x (A t u) = x u) → x = ev o)
    (ξ : Fin l → ℝ) (δ : ℂ → TT) (oneparam : ∀ z i, (δ z i : ℂ) = Complex.exp (ξ i * z))
    (positive : ∀ (η : TT →* ℂ) (r : ℝ) (u : R), u ≠ 0 → η ≠ 1 →
      (∀ t, A t u = η t • u) → (∀ z, η (δ z) = Complex.exp (r * z)) → 0 < r)
    (index : 0 < m) (B : TT →* Module.End ℂ M) (τ : M →ₗ[ℂ] M ⊗[ℂ] Lau)
    (action : ∀ t s, B t s = splitTorusEval M t (τ s))
    (semi : ∀ t (u : R) s, B t (u • s) = A t u • B t s)
    (canonical : ∀ (q : Flow ℝ X) (r : Flow ℝ Y), (∀ t x, j (q t x) = r t (j x)) →
      (∀ y (t : ℝ) u, ev (r t y) u = ev y (A (δ t) u)) →
      CartierTensor (n := N) m j q r ev (fun t ↦ δ t) B)
    (w : ↥(closedForms N X)) (K : IsPositiveForm w)

    (F : Y → ℝ) (proper : IsProperMap F) (lower : ∃ c, ∀ y, c ≤ F y)
    (f : SM) (restriction : ∀ x, F (j x) = f x)
    (reeb : ∀ x (e : Chart N X), x ∈ e.val.source →
      HasDerivAt (fun t : ℝ ↦ fun i ↦ ev (j x) (A (δ (t * Complex.I)) (a i)))
        (fderiv ℂ ((p ∘ j) ∘ e.val.symm) (e.val x) (Complex.I • K.chartGradient f e (e.val x))) 0)
    (mom : let μ := riemannianVolumeMeasure (I := realEuclideanModel N) (M := X)
                       (realMetricOfPositive w K)
           let L := Function.extend j (fun x ↦ √(K.gradientSq f x)) 0
           ∀ r : ℝ, 0 ≤ r → (∫⁻ y, ENNReal.ofReal ((L y) ^ r) *
             ENNReal.ofReal (exp (-F y)) ∂(((N : ℕ).factorial : ℝ≥0∞) • μ.map j)) < ⊤)
    (soliton : K.ricci + ddC N X f = w) :
    let G := fun y ↦ F y - F o
    let g : SM := ContMDiffMap.const (-F o) + f
    K.ricci = 0 ∧ ddC N X f = w ∧
    Subsingleton Y ∧ (∀ y, G y = 0) ∧ w = 0 ∧
    ∃ (P : Flow ℂ Y) (Q : Flow ℂ X)
      (act : ∀ y z u, ev (P z y) u = ev y (A (δ z) u)) (eqv : ∀ z x, j (Q z x) = P z (j x)),
      let D := canonical (realTime Q) (realTime P) (fun t x ↦ eqv t x) (fun y t u ↦ act y t u)
      K.IsRadialCone j o P Q G g ∧ (∀ y, 0 ≤ G y) ∧
      ∃ (s : M) (Ω : PositiveVolume N X) (c : ℝ), 0 < c ∧
        (∀ y, CartierFiber.eval M (ev y) s ≠ 0) ∧ ricciVolume Ω = 0 ∧
        (∀ (e : Chart N X) x, x ∈ e.val.source →
          log (Ω.density e (e.val x)) =
            log (Complex.normSq ((D.toCharts.coeff e (j x) s)⁻¹)) / (m : ℝ)) ∧
        let ν := (K.measureOfVolume Ω).map j
        IsFiniteMeasureOnCompacts ν ∧ ν (range j)ᶜ = 0 ∧
        ∀ (v : ↥(closedForms N X)) (h : IsPositiveForm v),
          h.nonPluripolarTop j G = ENNReal.ofReal c • ν ∧
          h.nonPluripolarTop j G (range j)ᶜ = 0 ∧
          IsFiniteMeasureOnCompacts (h.nonPluripolarTop j G) := by
  intro G g
  have hopen := isOpenEmbedding_of_smoothLocus inc ev reg a gen coord emb.continuous
  let L := Function.extend j (fun x ↦ √(K.gradientSq f x)) 0
  have hL (x : X) : L (j x) = √(K.gradientSq f x) := inc.injective.extend_apply _ _ x
  have hM := (K.hasFiniteGradientMoments_iff_map f hopen restriction hL).mpr mom
  have lift (e : Chart N X) (x : X) (hx : x ∈ e.val.source) :=
    (chartLift_iff_injective_fderiv (p ∘ j) e hx (hol e _ (e.val.map_source hx))).mpr (imm e x hx)
  obtain ⟨_,single,hG,hw,flat,hess,P,Q,act,eqv,cone,
      s,Ω,b,hs,hΩ,hframe,_,_,hvol,hzero,hzero',hfin,hfin',hMA⟩ :=
    K.ricciFlatCone_of_point_shrinker soliton hM inc dense proper lower restriction dim ev points reg
      a gen coord emb hol lift A ρ algebraic δ ξ oneparam reeb fixed positive
      index B τ action semi canonical
  refine ⟨flat,hess,single,hG,hw,P,Q,act,eqv,cone,cone.nonneg,s,Ω,exp (-b),exp_pos _,hs,hΩ,hframe,
    hfin',hzero',?_⟩
  intro v hv
  refine ⟨hMA v hv,?_,?_⟩
  · rw [hMA v hv, ← hvol]
    exact hzero
  · rw [hMA v hv, ← hvol]
    exact hfin

end

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.ricciFlatCone_of_singular_shrinker
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.ricciFlatCone_of_point_shrinker
#print axioms LeanGeometry.Kahler.IsPositiveForm.ricciFlatCone_of_singular_shrinker
#print axioms LeanGeometry.Kahler.IsPositiveForm.ricciFlatCone_of_point_shrinker
