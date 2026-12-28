module

public import LeanGeometry.Geometry.Kahler.ProjectionShellData
public import LeanGeometry.Bridges.Kahler.SingularProjection
public import Mathlib.Topology.Maps.Proper.Basic
import LeanGeometry.Bridges.Kahler.SingularPolynomial
import Mathlib.Topology.Algebra.MvPolynomial

/-! # Projection shells from a normal affine presentation

A projection with finite singular fibres has at most `n - 1`
coordinates in dimension `n + 1`. Pad it with zeros and perturb by
an arbitrary tuple of regular functions, independently choosing
plus, minus, or zero in each coordinate. One positive size suffices
at a fixed point for every choice of signs. Each projection has its
own polynomial relation on the entire singular set.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter Set Topology
open scoped ContDiff

variable {X Y R : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CommRing R] [Algebra ℂ R] {j : X → Y} {d n : ℕ} {p : Y → Fin d → ℂ}

/-- The smooth locus is open in the topology of the affine embedding. -/
theorem isOpenEmbedding_of_smoothLocus (hj : IsEmbedding j) (χ : Y → R →ₐ[ℂ] ℂ)
    (hsmooth : range j = {y | (⟨RingHom.ker (χ y).toRingHom, RingHom.ker_isPrime _⟩ :
      PrimeSpectrum R) ∈ Algebra.smoothLocus ℂ R})
    (p₀ : Fin d → R) (hgen : Algebra.adjoin ℂ (range p₀) = ⊤)
    (hcoord : ∀ y i, p y i = χ y (p₀ i)) (hp : Continuous p) :
    IsOpenEmbedding j := by
  obtain ⟨k, P, he⟩ := exists_equations_of_smoothLocus p₀ hgen χ hcoord j hsmooth
  refine ⟨hj, isOpen_iff_mem_nhds.mpr fun y hy ↦ ?_⟩
  obtain ⟨i, hi⟩ := (he y).mp hy
  have hc := (MvPolynomial.continuous_eval (P i)).comp hp
  have hn : ∀ᶠ z in 𝓝 y, MvPolynomial.eval (p z) (P i) ≠ 0 :=
    hc.continuousAt.eventually (isClosed_singleton.isOpen_compl.eventually_mem hi)
  exact hn.mono fun z hz ↦ (he z).mpr ⟨i, hz⟩

variable [IsDomain R] [IsIntegrallyClosed R] [Algebra.FiniteType ℂ R]

omit [TopologicalSpace X] [TopologicalSpace Y] in
private theorem exists_padded_projection (χ : Y → R →ₐ[ℂ] ℂ) (hχ : Function.Injective χ)
    (hsmooth : range j = {y | (⟨RingHom.ker (χ y).toRingHom, RingHom.ker_isPrime _⟩ :
      PrimeSpectrum R) ∈ Algebra.smoothLocus ℂ R})
    (hdim : ringKrullDim R = ↑(n + 1 : ℕ)) (y : Y) :
    ∃ v : Fin n → R, {z | z ∉ range j ∧ (fun i ↦ χ z (v i)) = (fun i ↦ χ y (v i))}.Finite := by
  rw [hsmooth]
  by_cases h : ∃ ξ : R →ₐ[ℂ] ℂ, (⟨RingHom.ker ξ.toRingHom, RingHom.ker_isPrime _⟩ :
      PrimeSpectrum R) ∉ Algebra.smoothLocus ℂ R
  · obtain ⟨s, hs, a, ha⟩ := exists_finite_singular_projection hdim h
    let v (i : Fin n) := if hi : i.val < s then a ⟨i.val, hi⟩ else 0
    refine ⟨v, ((ha (fun i ↦ χ y (a i))).preimage hχ.injOn).subset ?_⟩
    rintro z ⟨hz, he⟩
    refine ⟨hz, fun i ↦ ?_⟩
    have hfi := congrFun he (Fin.castLE (by omega : s ≤ n) i)
    simpa [v, i.isLt] using hfi
  · exact ⟨0, finite_empty.subset fun z hz ↦ (h ⟨χ z, hz.1⟩).elim⟩

/-- Every three-way perturbation of the padded projection by the
given tuple admits a shell at `y`, with one positive perturbation size
for the whole family. The point `y` may be regular or singular. -/
theorem exists_affine_projection_shells [T2Space Y] [ChartedSpace (Fin (n + 1) → ℂ) X]
    (hj : IsEmbedding j) {F : Y → ℝ} (hF : IsProperMap F)
    (hdim : ringKrullDim R = ↑(n + 1 : ℕ)) (χ : Y → R →ₐ[ℂ] ℂ)
    (hsmooth : range j = {y | (⟨RingHom.ker (χ y).toRingHom, RingHom.ker_isPrime _⟩ :
      PrimeSpectrum R) ∈ Algebra.smoothLocus ℂ R})
    (p₀ : Fin d → R) (hgen : Algebra.adjoin ℂ (range p₀) = ⊤)
    (hcoord : ∀ y i, p y i = χ y (p₀ i)) (hp : IsEmbedding p)
    (hchart : ∀ (e : Chart (n + 1) X) z, z ∈ e.val.target →
      ContDiffAt ℂ ω ((p ∘ j) ∘ e.val.symm) z)
    (u : Fin n → R) (y : Y) :
    ∃ (v : Y → Fin n → ℂ) (t : ℝ), 0 < t ∧ ∀ r : Fin n → Fin 3,
      HasProjectionShell p j y
        (fun z i ↦ v z i + ((t : ℂ) * ![1,-1,0] (r i)) * χ z (u i)) := by
  let : WeaklyLocallyCompactSpace Y := ⟨fun z ↦ by
    obtain ⟨K, hK, hKz⟩ := exists_compact_mem_nhds (F z)
    exact ⟨F ⁻¹' K, hF.isCompact_preimage hK, hF.continuous.continuousAt hKz⟩⟩
  have hχ : Function.Injective χ := fun z w he ↦
    hp.injective (funext fun i ↦ by rw [hcoord, hcoord, he])
  have ho := isOpenEmbedding_of_smoothLocus hj χ hsmooth p₀ hgen hcoord hp.continuous
  obtain ⟨a, hfin⟩ := exists_padded_projection χ hχ hsmooth hdim y
  let v (z : Y) (i : Fin n) := χ z (a i)
  let Q (r : Fin n → Fin 3) (t : ℝ) (z : Y) (i : Fin n) :=
    v z i + ((t : ℂ) * ![1,-1,0] (r i)) * χ z (u i)
  have hc (b : R) := (regular_evaluation p₀ hgen χ hcoord j hp.continuous hchart b).1
  have hQ (r) : Continuous (Function.uncurry (Q r)) := by
    refine continuous_pi fun i ↦ ?_
    exact ((hc (a i)).comp continuous_snd).add
      (((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const).mul
        ((hc (u i)).comp continuous_snd))
  have h0 (r) : Q r 0 = v := by
    funext z i
    simp [Q]
  obtain ⟨ζ, hζ, hζc, hk, hb, hy, hs⟩ := exists_projection_cutoffs hp ho
    (v := v) hfin Q hQ h0
  obtain ⟨t, ht, hcut⟩ := (eventually_mem_nhdsWithin.and
    (hs.filter_mono nhdsWithin_le_nhds) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi 0 ∧ _).exists
  refine ⟨v, t, ht, fun r ↦ ?_⟩
  obtain ⟨ρ, C, hρ, hρc, hρb, hρy, hC, hloc⟩ := hcut r
  let b (i : Fin n) := a i + ((t : ℂ) * ![1,-1,0] (r i)) • u i
  have he : Q r t = fun z i ↦ χ z (b i) := by
    funext z i
    simp [Q, v, b, map_smul]
  have hreg := regular_tuple_evaluation p₀ hgen χ hcoord j hp.continuous hchart b
  obtain ⟨P, hP, hvan⟩ := exists_polynomial_vanishing_on_singular hdim le_rfl b
  change HasProjectionShell p j y (Q r t)
  refine ⟨?_, ?_, ⟨P, hP, ?_⟩, ζ, ρ, C, hζ, hζc, hk, hb, hy, hρ, hρc, hρb, hρy, hC, hloc⟩
  · rw [he]
    exact hreg.1
  · rw [he]
    exact hreg.2
  · intro z hz
    rw [he]
    rw [hsmooth] at hz
    exact hvan (χ z) hz

end LeanGeometry.Kahler
