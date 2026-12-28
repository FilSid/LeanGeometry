module

public import LeanGeometry.Bridges.Kahler.AffineRigidity
public import LeanGeometry.Geometry.Kahler.TorusFlow
public import LeanGeometry.Geometry.Kahler.CartierTensor
import LeanGeometry.Geometry.Kahler.ReebInvariant
import LeanGeometry.Geometry.Kahler.LaurentReeb
import LeanGeometry.Geometry.Kahler.ConeMetric

/-! # Rigidity on the smooth locus with the original polarized action

The actions on functions and sections are given by Laurent coactions.
All flows, the global section, its density and the radial metric are
obtained together. The current still needs a bounded representative
of its local potential on the regular charts at the vertex.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm
open KAWA Filter Set MeasureTheory Real Topology
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff TensorProduct

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
    [T2Space X] [SigmaCompactSpace X] [ConnectedSpace X] [T2Space Y]
    {w : ↥(closedForms n X)} {m l d : ℕ} {j : X → Y} {o : Y}
    {R M : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    [AddCommGroup M] [Module ℂ M] [Module R M] [IsScalarTower ℂ R M] [Module.Invertible R M]
local notation "T" => (Fin l → ℂˣ)
local notation "Laurent" => AddMonoidAlgebra ℂ (Fin l → ℤ)
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

private local instance : MeasurableSpace Y := borel Y
private local instance : BorelSpace Y := ⟨rfl⟩

/-- The Laurent data and Reeb identity give the regular Ricci-flat cone
with a single section and normalized density. The metric is homogeneous
for the same action on all chart pairs. The ambient pushforwards include
the singular locus as a null set. -/
theorem rigidity_of_torus (hw : IsPositiveForm w) {f : FunR}
    (heq : hw.ricci + ddC n X f = w)
    (hμ : IsFiniteMeasure (hw.weightedVolume f))
    (hG : Integrable (hw.gradientSq f) (hw.weightedVolume f))
    (hj : IsEmbedding j) (hd : DenseRange j) {F : Y → ℝ} (hF : IsProperMap F)
    (hlow : ∃ a, ∀ y, a ≤ F y) (hf : ∀ x, F (j x) = f x)
    (hdim : ringKrullDim R = n)
    (χ : Y → R →ₐ[ℂ] ℂ) (hsurj : Function.Surjective χ)
    (hsmooth : range j = {y |
      (⟨RingHom.ker (χ y).toRingHom, RingHom.ker_isPrime _⟩ : PrimeSpectrum R) ∈
        Algebra.smoothLocus ℂ R})
    (p₀ : Fin d → R) (hgen : Algebra.adjoin ℂ (range p₀) = ⊤)
    {p : Y → Fin d → ℂ} (hcoord : ∀ y k, p y k = χ y (p₀ k))
    (hp : IsEmbedding p)
    (hchart : ∀ (e : Chart n X) z, z ∈ e.val.target →
      ContDiffAt ℂ ω ((p ∘ j) ∘ e.val.symm) z)
    (hlift : ∀ (e : Chart n X) x, x ∈ e.val.source →
      ∃ l : (Fin d → ℂ) → V, ContDiffAt ℂ ω l (p (j x)) ∧ (l ∘ p ∘ j) =ᶠ[𝓝 x] e.val)
    (A : T →* (R →ₐ[ℂ] R)) (ρ : R →ₗ[ℂ] R ⊗[ℂ] Laurent)
    (hρ : ∀ g a, A g a = splitTorusEval R g (ρ a))
    (δ : ℂ → T) (b : Fin l → ℝ) (hδ : ∀ z i, (δ z i : ℂ) = Complex.exp (b i * z))
    (hξ : ∀ x (e : Chart n X), x ∈ e.val.source →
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
      CartierTensor (n := n) m j Φ Ψ χ (fun t ↦ δ t) B)
    {U : Set Y} (hU : U ∈ 𝓝 o) (ψ : X → ℝ) (hψ : ContinuousOn ψ (j ⁻¹' U))
    {K : ℝ} (hb : ∀ x, j x ∈ U → |ψ x| ≤ K)
    (hdψ : ∀ (e : Chart n X) z, z ∈ e.val.target → j (e.val.symm z) ∈ U →
      ContDiffAt ℝ 2 (ψ ∘ e.val.symm) z ∧ localDDC (ψ ∘ e.val.symm) z = w.val e z) :
    hw.ricci = 0 ∧ ddC n X f = w ∧
    ∃ (P : Flow ℂ Y) (Q : Flow ℂ X)
      (hact : ∀ y t a, χ (P t y) a = χ y (A (δ t) a)) (he : ∀ t x, j (Q t x) = P t (j x)),
    let Φ := realTime Q
    let Ψ := realTime P
    let C := hC Φ Ψ (fun t x ↦ he t x) (fun y t a ↦ hact y t a)
    (∀ y (s : ℝ), F (P (s * Complex.I) y) = F y) ∧
    (∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target → Φ t (e.val.symm z) ∈ q.val.source →
      let H := q.val ∘ Φ t ∘ e.val.symm
      ∀ u v, w.val q (H z) ![fderiv ℂ H z u, fderiv ℂ H z v] = exp (2*t) * w.val e z ![u,v]) ∧
    (∃ (s : M) (Ω : PositiveVolume n X) (b : ℝ),
      (∀ y, CartierFiber.eval M (χ y) s ≠ 0) ∧ ricciVolume Ω = 0 ∧
      (∀ (e : Chart n X) x, x ∈ e.val.source →
        log (Ω.density e (e.val x)) =
          log (Complex.normSq ((C.toCharts.coeff e (j x) s)⁻¹)) / (m : ℝ)) ∧
      (∀ x, hw.conePotential f Ω x = b + f x) ∧
      letI : MeasurableSpace X := borel X
      letI : MeasurableSpace Y := borel Y
      let μ := riemannianVolumeMeasure (I := realEuclideanModel n) (M := X) (realMetricOfPositive w hw)
      let ν := hw.measureOfVolume Ω
      μ = ENNReal.ofReal (exp (-b)) • ν ∧
      μ.map j = ENNReal.ofReal (exp (-b)) • ν.map j ∧
      μ.map j (range j)ᶜ = 0 ∧ ν.map j (range j)ᶜ = 0 ∧
      IsFiniteMeasureOnCompacts (μ.map j) ∧ IsFiniteMeasureOnCompacts (ν.map j)) ∧
    ∃ c : ℝ,
      let G := fun y ↦ c + F y
      let g : FunR := ContMDiffMap.const c + f
      G o = 0 ∧ (∀ y, 0 < G y ↔ y ≠ o) ∧ (∀ y t, G (Ψ t y) = exp (2 * t) * G y) ∧
      (∀ x, G (j x) = g x) ∧ ddC n X g = w ∧ (∀ x, hw.gradientSq g x = 2 * g x) ∧
      (∀ (e a : Chart n X) z, z ∈ e.val.target → 2 * g (e.val.symm z) = 1 →
        ∀ s : ℝ, 0 < s → Φ (log s) (e.val.symm z) ∈ a.val.source →
        ∀ (b d : ℝ) (u v : V), fderiv ℝ (g ∘ e.val.symm) z u = 0 →
        fderiv ℝ (g ∘ e.val.symm) z v = 0 →
        let B := fun p : ℝ × V ↦ a.val (Φ (log p.1) (e.val.symm p.2))
        let L := fderiv ℝ B (s,z)
        w.val a (B (s,z)) ![L (b,u), Complex.I • L (d,v)] =
          b * d + s ^ 2 * w.val e z ![u, Complex.I • v]) ∧
      let P := {x : X // 0 < g x}
      ∃ e : (Ioi (0 : ℝ) × {x : P // √(2 * g x.val) = 1}) ≃ₜ P,
        (∀ s p, (e (s,p)).val = Φ (log s.val) p.val.val) ∧
        (∀ x, (e.symm x).1.val = √(2 * g x.val)) ∧
        (∀ x, (e.symm x).2.val.val = Φ (-log (√(2 * g x.val))) x.val) := by
  let : MeasurableSpace X := borel X
  let : MeasurableSpace Y := borel Y
  let : BorelSpace X := ⟨rfl⟩
  let : BorelSpace Y := ⟨rfl⟩
  obtain ⟨P,Q,hact,he,hrot,ha,hflow,hreg⟩ :=
    hw.exists_torus_flow hj χ hsurj hsmooth p₀ hgen hcoord hp hchart hlift A ρ hρ δ b hδ hξ
  let Φ := realTime Q
  let Ψ := realTime P
  have he' (t : ℝ) (x : X) : j (Φ t x) = Ψ t (j x) := he t x
  have hact' (y : Y) (t : ℝ) (a : R) : χ (Ψ t y) a = χ y (A (δ t) a) := hact y t a
  let C := hC Φ Ψ he' hact'
  have hc (a : R) := (regular_evaluation p₀ hgen χ hcoord j hp.continuous hchart a).1
  obtain ⟨N,r,D,hs,hcoeff⟩ := C.toCharts.exists_anticanonicalFamily A o hc hact' hsemi
    (section_orbits_of_laurent B τ hτ δ b hδ)
  have hweight := hasReebDecomposition_of_laurent A ρ hρ δ b hδ hpos
  obtain ⟨hR,hdd,⟨i,Ω,b',hne,hflat,hlog,hrest⟩,hcone⟩ :=
    hw.rigidity_of_affine_action heq ha hμ hG hj hd hF hlow hf he' hflow hreg
      χ hsmooth hdim p₀ hgen hcoord hp hchart hweight huniq hact' D hm hU ψ hψ hb hdψ
  refine ⟨hR,hdd,P,Q,hact,he,hw.invariant_of_reeb hd hF.continuous hf he hrot,?_,?_,hcone⟩
  · obtain ⟨c,_,_,hscale,hgf,hform,_⟩ := hcone
    intro t e q z hz hq
    have hsc (x : X) : (ContMDiffMap.const c + f : FunR) (Φ t x) =
        exp (2 * t) * (ContMDiffMap.const c + f : FunR) x := by
      rw [← hgf,← hgf,he']
      exact hscale _ _
    exact (pullback_eq_smul_of_potential hform (Φ t) (Φ.continuous_toFun t) hsc e q hz hq
      (hreg t e q z hz hq).1).2
  obtain ⟨s,hs'⟩ := hs i
  refine ⟨s,Ω,b',fun y ↦ by rw [← hs']; exact hne y,hflat,?_,hrest⟩
  intro e x hx
  rw [hlog e x hx,hs',hcoeff]

end LeanGeometry.Kahler.IsPositiveForm
