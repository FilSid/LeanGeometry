module

public import LeanGeometry.Geometry.Kahler.AffineAction
public import LeanGeometry.Geometry.Kahler.EmbeddedVelocity
public import LeanGeometry.Geometry.Kahler.LaurentCoaction

/-! # Gradient flow of the complexified torus on an affine variety

The input identity ξ = J∇f is tested in arbitrary affine generators.
There is no choice of flow on either the variety or its smooth locus.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Set Topology Filter
open scoped ContDiff Manifold TensorProduct

variable {R : Type*} [CommRing R] [Algebra ℂ R]
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {d n l : ℕ} [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
local notation "G" => (Fin l → ℂˣ)
local notation "L" => AddMonoidAlgebra ℂ (Fin l → ℤ)

/-- The same complex action realizes the torus on functions, the Reeb
rotation and the jointly regular gradient flow. -/
theorem exists_torus_flow (hw : IsPositiveForm w) {f : FunR}
    {j : X → Y} (hj : IsEmbedding j)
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
    (A : G →* (R →ₐ[ℂ] R)) (ρ : R →ₗ[ℂ] R ⊗[ℂ] L)
    (hρ : ∀ g a, A g a = splitTorusEval R g (ρ a))
    (δ : ℂ → G) (b : Fin l → ℝ) (hδ : ∀ z i, (δ z i : ℂ) = Complex.exp (b i * z))
    (hξ : ∀ x (e : Chart n X), x ∈ e.val.source →
      HasDerivAt (fun t : ℝ ↦ fun k ↦ χ (j x) (A (δ (t * Complex.I)) (p₀ k)))
        (fderiv ℂ ((p ∘ j) ∘ e.val.symm) (e.val x) (Complex.I • hw.chartGradient f e (e.val x))) 0) :
    ∃ (P : Flow ℂ Y) (Q : Flow ℂ X),
      (∀ y t a, χ (P t y) a = χ y (A (δ t) a)) ∧
      (∀ t x, j (Q t x) = P t (j x)) ∧
      (∀ x (e : Chart n X), x ∈ e.val.source →
        HasDerivAt (fun t : ℝ ↦ e.val (Q (t * Complex.I) x))
          (Complex.I • hw.chartGradient f e (e.val x)) 0) ∧
    (∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (hw.chartGradient f e) z) ∧
    (∀ x t (e : Chart n X), realTime Q t x ∈ e.val.source →
      HasDerivAt (fun u ↦ e.val (realTime Q u x))
        (hw.chartGradient f e (e.val (realTime Q t x))) t) ∧
    ∀ (t : ℝ) (e g : Chart n X) z, z ∈ e.val.target →
      realTime Q t (e.val.symm z) ∈ g.val.source →
      let B := fun u ↦ g.val ∘ realTime Q u ∘ e.val.symm
      ContDiffAt ℂ 2 (B t) z ∧ ContDiffAt ℝ 2 (Function.uncurry B) (t,z) := by
  have h0 : δ 0 = 1 := by
    ext i
    rw [hδ, mul_zero, Complex.exp_zero]
    rfl
  have hadd (t s : ℂ) : δ (t + s) = δ t * δ s := by
    ext i
    rw [hδ,mul_add,Complex.exp_add,Pi.mul_apply,Units.val_mul,hδ,hδ]
  have ho (a : R) : ∃ (S : Finset (G →* ℂ)) (u : (G →* ℂ) → R),
      (∀ g, A g a = ∑ ξ ∈ S, ξ g • u ξ) ∧
      ∀ ξ ∈ S, ∃ r : ℝ, ∀ t, ξ (δ t) = Complex.exp (r * t) := by
    obtain ⟨S,u,hu,hβ⟩ := exists_character_expansion (ρ a) δ b hδ
    exact ⟨S,u,fun g ↦ (hρ g a).trans (hu g),hβ⟩
  obtain ⟨P,Q,ha,hq,hQ⟩ := exists_affine_action hj χ hsurj hsmooth p₀ hgen hcoord hp hchart
    hlift A δ h0 hadd ho
  have hr (x : X) (e : Chart n X) (hx : x ∈ e.val.source) :
      HasDerivAt (fun t : ℝ ↦ e.val (Q (t * Complex.I) x))
        (Complex.I • hw.chartGradient f e (e.val x)) 0 := by
    let γ (t : ℝ) := Q (t * Complex.I) x
    have he : γ 0 = x := by simp [γ]
    have hc : Continuous γ :=
      Q.continuous (Complex.continuous_ofReal.mul continuous_const) continuous_const
    apply hasDerivAt_of_embedded (p := p ∘ j) e hc.continuousAt (by rwa [he])
    · rw [he]
      exact (hchart e _ (e.val.map_source hx)).differentiableAt (by simp)
    · rw [he]
      obtain ⟨u,hu,he'⟩ := hlift e x hx
      exact ⟨u,hu.differentiableAt (by simp),he'⟩
    rw [he]
    apply (hξ x e hx).congr_of_eventuallyEq
    filter_upwards with t
    funext k
    change p (j (Q (t * Complex.I) x)) k = _
    rw [hq,hcoord,ha]
  exact ⟨P,Q,ha,hq,hr,hw.gradient_of_reeb_action Q hQ hr⟩

end LeanGeometry.Kahler.IsPositiveForm
