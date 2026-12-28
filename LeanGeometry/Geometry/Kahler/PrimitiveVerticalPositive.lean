module

public import LeanGeometry.Geometry.Kahler.PrimitiveFixedVertical
public import LeanGeometry.Geometry.Kahler.PrimitiveFrames

/-! # Positive vertical weights for holomorphic submersions

The background metric and each positive endpoint give continuous,
strictly positive vertical densities, including when the fiber
dimension is zero.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Matrix
open scoped ComplexOrder Manifold ContDiff

variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V(" k ")" => (Fin k → ℂ)

/-- In a holomorphic submersion the top horizontal coefficient of any
positive metric is continuous and strictly positive everywhere. -/
theorem vertical_density_pos (hw : IsPositiveForm w)
    (σ : Fin n ≃ Fin d ⊕ Fin r) (T : Finset (Fin n)) (hT : T.card = d)
    (u : X → V(d))
    (hu : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (u ∘ e.val.symm) z)
    (hs : ∀ (e : Chart n X) z, z ∈ e.val.target →
      Function.Surjective (fderiv ℂ (u ∘ e.val.symm) z))
    (A : ↥(closedForms n X)) (hA : IsPositiveForm A) :
    let Q := ∑ i, ddC n X (smoothProjectionSq u hu i)
    Continuous (horizontalMixedDensity w Q A T) ∧
      ∀ x, 0 < horizontalMixedDensity w Q A T x := by
  intro Q
  have h (e : Chart n X) (z : V(n)) (hz : z ∈ e.val.target) :=
    exists_frame_of_submersion σ u hu hs (fun _ ↦ 0) contDiff_const 0 (fun _ ↦ rfl) e hz
  refine ⟨(hw.horizontalMixedDensity_nonneg Q A (fun e z hz ↦ (h e z hz).1) hA T).1,?_⟩
  intro x
  let e := achart V(n) x
  let z := e.val x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz : z ∈ e.val.target := e.val.map_source hx
  obtain ⟨J,hJ,hQ,_⟩ := (h e z hz).2
  let P := (Jᴴ * metricMatrix A e z * J).submatrix σ.symm σ.symm
  have hp : P.PosDef := ((hA.posDef e hz).conjTranspose_mul_mul_same hJ).submatrix σ.symm.injective
  have hD : P.toBlocks₂₂.PosDef := hp.submatrix Sum.inr_injective
  have hB : P.toBlocks₁₂ᴴ = P.toBlocks₂₁ :=
    Matrix.ext fun i j ↦ hp.isHermitian.apply (.inr i) (.inl j)
  have he : P = fromBlocks P.toBlocks₁₁ P.toBlocks₁₂ P.toBlocks₁₂ᴴ P.toBlocks₂₂ := by
    rw [hB,P.fromBlocks_toBlocks]
  have hd := (Complex.pos_iff.mp ((hw.posDef e hz).conjTranspose_mul_mul_same hJ).det_pos).1
  apply pos_of_mul_pos_left _ hd.le
  have hv := hw.horizontalMixedDensity_vertical σ T hT e hz J Q A hQ he hD
  rw [show e.val.symm z = x from e.val.left_inv hx] at hv
  rw [hv]
  exact (Complex.pos_iff.mp hD.det_pos).1

end LeanGeometry.Kahler.IsPositiveForm
