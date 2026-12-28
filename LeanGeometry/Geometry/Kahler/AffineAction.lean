module

public import LeanGeometry.Geometry.Kahler.SmoothAction
public import LeanGeometry.Geometry.Kahler.ConeAffineFamily
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # The complex Reeb action in smooth charts

On the set of all complex points, construct the flow from the action
on the coordinate algebra. Finite character sums give continuity and
holomorphic dependence on both time and the original affine coordinates.
Smooth charts are restrictions of local ambient holomorphic functions.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Set Topology Filter
open scoped ContDiff

variable {R G : Type*} [CommRing R] [Algebra ℂ R] [CommGroup G]
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {d n : ℕ} [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)

private theorem eval_orbit (A : G →* (R →ₐ[ℂ] R)) (δ : ℂ → G) (a : R)
    (ho : ∃ (S : Finset (G →* ℂ)) (u : (G →* ℂ) → R),
      (∀ g, A g a = ∑ ξ ∈ S, ξ g • u ξ) ∧
      ∀ ξ ∈ S, ∃ r : ℝ, ∀ t, ξ (δ t) = Complex.exp (r * t)) :
    ∃ (S : Finset (G →* ℂ)) (u : (G →* ℂ) → R) (β : (G →* ℂ) → ℝ),
      ∀ (χ : R →ₐ[ℂ] ℂ) (t : ℂ),
        χ (A (δ t) a) = ∑ ξ ∈ S, Complex.exp (β ξ * t) * χ (u ξ) := by
  obtain ⟨S,u,hu,hr⟩ := ho
  choose! β hβ using hr
  refine ⟨S,u,β,fun χ t ↦ ?_⟩
  rw [hu, map_sum]
  exact Finset.sum_congr rfl fun ξ hξ ↦ by rw [map_smul,hβ ξ hξ,smul_eq_mul]

/-- Obtain the ambient action and the joint holomorphic chart maps
of its restriction from the same group action on functions. -/
theorem exists_affine_action {j : X → Y} (hj : IsEmbedding j)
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
    (A : G →* (R →ₐ[ℂ] R)) (δ : ℂ → G) (hzero : δ 0 = 1)
    (hadd : ∀ t s, δ (t+s) = δ t * δ s)
    (ho : ∀ a : R, ∃ (S : Finset (G →* ℂ)) (u : (G →* ℂ) → R),
      (∀ g, A g a = ∑ ξ ∈ S, ξ g • u ξ) ∧
      ∀ ξ ∈ S, ∃ r : ℝ, ∀ t, ξ (δ t) = Complex.exp (r * t)) :
    ∃ (P : Flow ℂ Y) (Q : Flow ℂ X),
      (∀ y t a, χ (P t y) a = χ y (A (δ t) a)) ∧
      (∀ t x, j (Q t x) = P t (j x)) ∧
      ∀ (t : ℂ) (e g : Chart n X) z, z ∈ e.val.target →
        Q t (e.val.symm z) ∈ g.val.source →
        ContDiffAt ℂ ω (fun u : ℂ × V ↦ g.val (Q u.1 (e.val.symm u.2))) (t,z) := by
  have hi : Function.Injective χ := by
    intro x y hxy
    exact hp.injective (funext fun i ↦ by rw [hcoord,hcoord,hxy])
  have hv := regular_evaluation p₀ hgen χ hcoord j hp.continuous hchart
  choose S u β hβ using fun i ↦ eval_orbit A δ (p₀ i) (ho _)
  choose φ hφ using fun (t : ℂ) (y : Y) ↦ hsurj ((χ y).comp (A (δ t)))
  have ha (y : Y) (t : ℂ) (a : R) : χ (φ t y) a = χ y (A (δ t) a) := by rw [hφ]; rfl
  have he (t : ℂ) (y : Y) (k : Fin d) :
      p (φ t y) k = ∑ ξ ∈ S k, Complex.exp (β k ξ * t) * χ y (u k ξ) := by
    rw [hcoord,ha,hβ]
  let P : Flow ℂ Y := {
    toFun := φ
    cont' := by
      apply hp.isInducing.continuous_iff.mpr
      apply continuous_pi
      intro k
      simp only [Function.comp_apply,Function.uncurry,he]
      refine continuous_finsetSum _ fun ξ _ ↦ ?_
      exact (continuous_const.mul continuous_fst).cexp.mul
        ((hv (u k ξ)).1.comp continuous_snd)
    map_add' := fun t s y ↦ hi (by
      ext a
      rw [ha,ha,ha,hadd,mul_comm,map_mul,AlgHom.mul_apply])
    map_zero' := fun y ↦ hi (by ext a; rw [ha,hzero,map_one]; rfl) }
  obtain ⟨Q,hQ,_⟩ := existsUnique_smooth_action P hj χ hsmooth (A := A) (δ := δ) ha
  refine ⟨P,Q,ha,hQ,?_⟩
  intro t e g z hz hx
  let F (a : ℂ × V) := Q a.1 (e.val.symm a.2)
  have hc : ContinuousAt F (t,z) :=
    Q.cont'.continuousAt.comp (continuousAt_fst.prodMk
      ((e.val.symm.continuousAt hz).comp continuousAt_snd))
  obtain ⟨l,hl,hl'⟩ := hlift g _ hx
  have hF : ContDiffAt ℂ ω (p ∘ j ∘ F) (t,z) := by
    apply contDiffAt_pi.mpr
    intro k
    have he' (a : ℂ × V) :
        p (j (F a)) k = ∑ ξ ∈ S k, Complex.exp (β k ξ * a.1) * χ (j (e.val.symm a.2)) (u k ξ) := by
      unfold F
      rw [hQ]
      exact he _ _ _
    simp only [Function.comp_apply,he']
    exact ContDiffAt.sum fun ξ _ ↦ (contDiffAt_const.mul contDiffAt_fst).cexp.mul
      (((hv (u k ξ)).2 e z hz).comp (t,z) (contDiffAt_snd (𝕜 := ℂ)))
  have hh := hl.comp (t,z) hF
  exact hh.congr_of_eventuallyEq (hl'.symm.comp_tendsto hc)

end LeanGeometry.Kahler
