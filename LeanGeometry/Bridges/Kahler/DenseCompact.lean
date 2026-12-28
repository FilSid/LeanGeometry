module

public import LeanGeometry.Bridges.Kahler.HorizontalNull
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! # Compactness from horizontal volume equality on a dense set

One point of positive definite Ricci suffices. The determinant of the
Ricci matrix stays nonzero in a neighbourhood of that point. In positive
base dimension every chart of volume equality contains a Ricci-null
direction, a contradiction. For a zero-dimensional base chart the compact
fiber is open and closed. No global isometric splitting is used here.
-/

public section
namespace LeanGeometry.Kahler.IsKahlerRicciShrinker

open KAWA Matrix Filter Set
open scoped Manifold ContDiff ComplexOrder

variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)

/-- A direct compactness criterion for Xu–Zhang Corollary 1.3.
The positive point need not belong to the submersion locus.
A single compact nonempty fiber in a base chart suffices. -/
theorem compactSpace_of_dense_volume_eq [PreconnectedSpace X] (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hd : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let P := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (P t) z ∧ ContDiffAt ℝ 2 (Function.uncurry P) (t,z))
    (hp : ∃ (e : Chart n X) (z : V), z ∈ e.val.target ∧
      ∀ v : V, v ≠ 0 → 0 < hs.positive.ricci.val e z ![v, Complex.I • v])
    (σ : Fin n ≃ Fin d ⊕ Fin r)
    (hvol : ∀ e : Chart n X, e.val.target ⊆ closure {z | z ∈ e.val.target ∧
      ∃ (J : Matrix (Fin n) (Fin n) ℂ) (β : Matrix (Fin d) (Fin d) ℂ),
        Function.Injective J.mulVec ∧
        let L := limUnder atTop (rescaledMetricMatrix w Φ a e z)
        let T := (Jᴴ * metricMatrix w e z * J).submatrix σ.symm σ.symm
        (Jᴴ * L * J).submatrix σ.symm σ.symm = fromBlocks β 0 0 0 ∧
        T.det.re = T.toBlocks₂₂.det.re * β.det.re})
    {Y : Type*} [TopologicalSpace Y] (π : X → Y) (hπ : Continuous π)
    (b : OpenPartialHomeomorph Y (Fin d → ℂ)) {y : Y} (hy : y ∈ b.source)
    (hf : (π ⁻¹' {y}).Nonempty) (hc : IsCompact (π ⁻¹' {y})) :
    CompactSpace X := by
  obtain ⟨e,z,hz,hpos⟩ := hp
  have hne : (metricMatrix hs.positive.ricci e z).det ≠ 0 := by
    intro hz₀
    obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz₀
    have h := hpos v hv
    rw [metricMatrix_eval _ e hz, mulVec_smul, he, smul_zero, dotProduct_zero,
      Complex.zero_im, mul_zero] at h
    exact lt_irrefl _ h
  have hd₀ : d = 0 := by
    by_contra! h
    have hd' := (metricMatrix_det_contDiffAt hs.positive.ricci e hz).continuousAt
    have hp' := hd'.eventually (isOpen_ne.eventually_mem hne)
    obtain ⟨z',⟨hz',J,β,hJ,hL,hdet⟩,hne'⟩ := (mem_closure_iff_frequently.mp (hvol e hz)).and_eventually hp' |>.exists
    obtain ⟨v,hv,hv',_⟩ := hs.exists_ricci_null_of_det_eq hR Φ hγ hd e hz' σ
      (Nat.pos_of_ne_zero h) J hJ β hL hdet
    exact hne' (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,hv,hv'⟩)
  subst d
  have he : b.source = {y} := by
    ext u
    constructor
    · intro hu
      exact b.injOn hu hy (Subsingleton.elim _ _)
    rintro rfl
    exact hy
  have ho := b.open_source.preimage hπ
  rw [he] at ho
  have hu := IsClopen.eq_univ ⟨hc.isClosed,ho⟩ hf
  exact ⟨hu ▸ hc⟩

end LeanGeometry.Kahler.IsKahlerRicciShrinker
