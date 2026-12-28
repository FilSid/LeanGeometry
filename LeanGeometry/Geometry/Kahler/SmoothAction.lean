module

public import Mathlib.RingTheory.Smooth.Locus
public import Mathlib.Dynamics.Flow
public import Mathlib.Analysis.Complex.Basic

/-! # Invariance of the regular locus under affine actions

The action on the affine points induces a continuous action on their
smooth locus by the localization criterion for smoothness. No action
on the regular locus is chosen in advance.
-/

public section
namespace LeanGeometry.Kahler

open Set Topology

variable {R G : Type*} [CommRing R] [Algebra ℂ R] [Group G]

attribute [local instance] RingHom.ker_isPrime

private theorem smooth_of_action (A : G →* (R →ₐ[ℂ] R)) (g : G) (χ ψ : R →ₐ[ℂ] ℂ)
    (h : ∀ a, ψ a = χ (A g a)) (hs : Algebra.IsSmoothAt ℂ (RingHom.ker χ.toRingHom)) :
    Algebra.IsSmoothAt ℂ (RingHom.ker ψ.toRingHom) := by
  let e := AlgEquiv.ofAlgHom (A g) (A g⁻¹)
    (by change A g * A g⁻¹ = 1; rw [← map_mul, mul_inv_cancel, map_one])
    (by change A g⁻¹ * A g = 1; rw [← map_mul, inv_mul_cancel, map_one])
  let P := RingHom.ker χ.toRingHom
  let Q := RingHom.ker ψ.toRingHom
  have he : Submonoid.map e Q.primeCompl = P.primeCompl := by
    ext a
    constructor
    · rintro ⟨b,hb,rfl⟩
      change ψ b ≠ 0 at hb
      change χ (A g b) ≠ 0
      rwa [← h]
    intro ha
    refine ⟨e.symm a,?_,e.apply_symm_apply _⟩
    change ψ (e.symm a) ≠ 0
    rw [h]
    change χ (e (e.symm a)) ≠ 0
    rw [e.apply_symm_apply]
    exact ha
  exact (Algebra.FormallySmooth.iff_of_equiv
    (IsLocalization.algEquivOfAlgEquiv (Localization.AtPrime Q) (Localization.AtPrime P) e he)).mpr hs

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Restrict a complex one-parameter group of algebraic automorphisms
to the given embedded smooth locus. The induced flow is unique. -/
theorem existsUnique_smooth_action (P : Flow ℂ Y) {j : X → Y} (hj : IsEmbedding j)
    (χ : Y → R →ₐ[ℂ] ℂ) (hsmooth : range j = {y |
      (⟨RingHom.ker (χ y).toRingHom, RingHom.ker_isPrime _⟩ : PrimeSpectrum R) ∈
        Algebra.smoothLocus ℂ R})
    {A : G →* (R →ₐ[ℂ] R)} {δ : ℂ → G} (hact : ∀ y t a, χ (P t y) a = χ y (A (δ t) a)) :
    ∃! Q : Flow ℂ X, ∀ t x, j (Q t x) = P t (j x) := by
  have hi (t : ℂ) (x : X) : ∃ z, j z = P t (j x) := by
    have h : j x ∈ range j := mem_range_self x
    change P t (j x) ∈ range j
    rw [hsmooth] at h ⊢
    exact smooth_of_action A (δ t) _ _ (hact _ t) h
  choose q hq using hi
  let Q : Flow ℂ X := {
    toFun := q
    cont' := by
      apply hj.isInducing.continuous_iff.mpr
      have he : j ∘ Function.uncurry q = fun u : ℂ × X ↦ P u.1 (j u.2) :=
        funext fun _ ↦ hq _ _
      rw [he]
      exact P.continuous continuous_fst (hj.continuous.comp continuous_snd)
    map_add' := fun t u x ↦ hj.injective (by rw [hq,hq,hq,P.map_add])
    map_zero' := fun x ↦ hj.injective (by rw [hq,P.map_zero_apply]) }
  refine ⟨Q,hq,?_⟩
  intro Q' hQ'
  exact Flow.ext fun t x ↦ hj.injective ((hQ' t x).trans (hq t x).symm)

end LeanGeometry.Kahler
