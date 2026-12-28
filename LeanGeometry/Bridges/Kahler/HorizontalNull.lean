module

public import LeanGeometry.Bridges.Kahler.HorizontalRicci
import LeanGeometry.Geometry.Kahler.SchurHorizontal
import LeanGeometry.Geometry.Kahler.PrimitiveHorizontal

/-! # A nonzero Ricci-null vector from horizontal volume equality

Use the same gradient flow as in the weak Hessian argument. The
determinant identity is needed only at the point in question and
only for the initial metric, in one frame adapted to the submersion.
-/

public section
namespace LeanGeometry.Kahler.IsKahlerRicciShrinker

open KAWA Matrix Filter Set
open scoped Manifold ContDiff ComplexOrder

variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)

/-- With positive base dimension the Ricci matrix is singular at every
point of horizontal volume equality. -/
theorem exists_ricci_null_of_det_eq (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hd : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let P := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (P t) z ∧ ContDiffAt ℝ 2 (Function.uncurry P) (t,z))
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (σ : Fin n ≃ Fin d ⊕ Fin r) (hdim : 0 < d)
    (J : Matrix (Fin n) (Fin n) ℂ) (hJ : Function.Injective J.mulVec)
    (β : Matrix (Fin d) (Fin d) ℂ)
    (hL : let L := limUnder atTop (rescaledMetricMatrix w Φ a e z)
      (Jᴴ * L * J).submatrix σ.symm σ.symm = fromBlocks β 0 0 0)
    (hdet : let T := (Jᴴ * metricMatrix w e z * J).submatrix σ.symm σ.symm
      T.det.re = T.toBlocks₂₂.det.re * β.det.re) :
    ∃ v : V, v ≠ 0 ∧ metricMatrix hs.positive.ricci e z *ᵥ v = 0 ∧
      ∀ u, hs.positive.ricci.val e z ![v,u] = 0 := by
  have hm := hs.antitone_rescaled_pullbackPairing hR Φ hγ hd e hz
  have hl := tendsto_rescaledMetricMatrix w Φ a e hz
    (fun v ↦ ⟨(hm v).1,fun t ↦ ((hm v).2 t).1⟩)
  have hp := (hs.positive.posDef e hz).conjTranspose_mul_mul_same hJ
  have hle := hl.2.2.1.conjTranspose_mul_mul_same J
  rw [Matrix.mul_sub, Matrix.sub_mul] at hle
  obtain ⟨hb,hr,hD,hH,hfull⟩ := horizontal_residual_blocks σ
    (hl.2.1.conjTranspose_mul_mul_same J) hp hle hL
  rw [hH] at hfull
  have ht := hp.submatrix σ.symm.injective
  let u : Fin d → ℂ := fun _ ↦ 1
  have hu : u ≠ 0 := fun h ↦ one_ne_zero (congrFun h ⟨0,hdim⟩)
  have hh := horizontal_lift_of_det_eq σ hJ hfull.symm hL hb hD
    (hfull.symm ▸ ht) hr (by rw [hfull]; exact hdet) u
  let T := (Jᴴ * metricMatrix w e z * J).submatrix σ.symm σ.symm
  let v := J *ᵥ (Sum.elim u (-(T.toBlocks₂₂⁻¹ *ᵥ (T.toBlocks₁₂ᴴ *ᵥ u))) ∘ σ)
  refine ⟨v,hh.1 hu,?_,?_⟩
  · exact hs.ricci_mulVec_eq_zero_of_limit_eq hR Φ hγ hd e hz v (congrArg Complex.re hh.2.2)
  exact hs.ricci_mixed_eq_zero_of_limit_eq hR Φ hγ hd e hz v (congrArg Complex.re hh.2.2)

end LeanGeometry.Kahler.IsKahlerRicciShrinker
