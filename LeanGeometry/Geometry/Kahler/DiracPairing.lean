module

public import LeanGeometry.Geometry.Kahler.DiracSection
import LeanGeometry.LinearAlgebra.DiracExteriorDerivative
import LeanGeometry.LinearAlgebra.DiracExteriorPosDef
import Mathlib.Topology.Instances.Matrix

/-! # Hermitian pairing on smooth polyvector fields -/

public section
namespace LeanGeometry.Kahler.PolySection

open KAWA Matrix Exterior Filter
open scoped ContDiff Manifold Topology ComplexOrder Matrix.Norms.Elementwise

noncomputable section

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)} {hw : IsPositiveForm w} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}
local notation "V" => (Fin n → ℂ)

/-- The pointwise Hermitian product induced by all exterior powers of the metric. -/
@[expose] def pair (u v : PolySection hw f) (x : X) : ℂ :=
  let e := achart V x
  star (u.coeff e (e.val x)) ⬝ᵥ lift (metricMatrix w e (e.val x)) *ᵥ v.coeff e (e.val x)

theorem pair_chart (u v : PolySection hw f) (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    u.pair v (e.val.symm z) = star (u.coeff e z) ⬝ᵥ lift (metricMatrix w e z) *ᵥ v.coeff e z := by
  let q := achart V (e.val.symm z)
  have hx : e.val.symm z ∈ q.val.source := mem_chart_source _ _
  change star (u.coeff q _) ⬝ᵥ lift (metricMatrix w q _) *ᵥ v.coeff q _ = _
  rw [u.change e q hz hx, v.change e q hz hx, metricMatrix_change w e q hz hx,
    lift_mul, lift_mul, lift_conjTranspose, star_mulVec, ← dotProduct_mulVec,
    mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

theorem pair_continuous (u v : PolySection hw f) : Continuous (u.pair v) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  have hg := (contDiff_lift n).continuous.continuousAt.comp (metricMatrix_smooth w e hz).continuousAt
  have hc : ContinuousAt (fun y ↦ star (u.coeff e y) ⬝ᵥ lift (metricMatrix w e y) *ᵥ v.coeff e y)
      (e.val x) := by
    rw [ContinuousAt]
    simp only [mulVec, dotProduct, Pi.star_apply]
    refine tendsto_finsetSum _ fun i _ ↦ ContinuousAt.mul
      ((continuous_apply i).continuousAt |>.comp (u.smooth e hz).continuousAt).star ?_
    exact tendsto_finsetSum _ fun j _ ↦
      ((((continuous_apply j).continuousAt).comp (((continuous_apply i).continuousAt).comp hg))).mul
        (((continuous_apply j).continuousAt).comp (v.smooth e hz).continuousAt)
  apply (hc.comp (e.val.continuousAt hx)).congr
  filter_upwards [e.val.open_source.mem_nhds hx] with y hy
  have h := u.pair_chart v e (e.val.map_source hy)
  rw [e.val.left_inv hy] at h
  exact h.symm

theorem pair_nonneg (u : PolySection hw f) (x : X) : 0 ≤ (u.pair u x).re := by
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  exact (Complex.nonneg_iff.mp ((lift_posDef (hw.posDef e (e.val.map_source hx))).posSemidef
    |>.dotProduct_mulVec_nonneg (u.coeff e (e.val x)))).1

theorem eq_zero_of_pair (u : PolySection hw f) (h : ∀ x, (u.pair u x).re = 0) : u = 0 := by
  apply PolySection.ext
  intro e z hz
  have he := h (e.val.symm z)
  rw [pair_chart u u e hz] at he
  by_contra hn
  exact ((lift_posDef (hw.posDef e hz)).re_dotProduct_pos hn).ne' he

theorem pair_conj (u v : PolySection hw f) (x : X) : star (v.pair u x) = u.pair v x := by
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have h := (lift_posDef (hw.posDef e (e.val.map_source hx))).isHermitian
  change star (star (v.coeff e _) ⬝ᵥ lift (metricMatrix w e _) *ᵥ u.coeff e _) =
    star (u.coeff e _) ⬝ᵥ lift (metricMatrix w e _) *ᵥ v.coeff e _
  rw [star_dotProduct, star_mulVec, star_star, ← dotProduct_mulVec, h.eq]

theorem pair_add_left (u v t : PolySection hw f) (x : X) :
    (u + v).pair t x = u.pair t x + v.pair t x := by
  simp only [pair, coeff_add, Pi.add_apply, star_add, add_dotProduct]

theorem pair_smul_left (c : ℂ) (u v : PolySection hw f) (x : X) :
    (c • u).pair v x = star c * u.pair v x := by
  simp only [pair, coeff_smul, Pi.smul_apply, star_smul, smul_dotProduct, smul_eq_mul]

end
end LeanGeometry.Kahler.PolySection
