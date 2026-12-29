module

public import LeanGeometry.Geometry.Kahler.DiracMultiplier
public import LeanGeometry.Geometry.Kahler.DiracLeibniz
public import LeanGeometry.Geometry.Kahler.DiracOperator
public import LeanGeometry.Geometry.Kahler.DiracPairing
import LeanGeometry.Analysis.Matrix.CompactHermitianBounds
import LeanGeometry.Geometry.Kahler.FiberVarianceEnergy
import LeanGeometry.LinearAlgebra.DiracExteriorDerivative
import LeanGeometry.LinearAlgebra.DiracExteriorPosDef

/-!
# The multiplication commutator on smooth exterior sections

The commutator is a matrix of order zero in each chart. Compactness gives
uniform pointwise estimates in the exterior metric, both for multiplication
and for the commutator.
-/

public section
namespace LeanGeometry.Kahler.PolySection

open KAWA Matrix Exterior Filter
open scoped ContDiff Manifold Matrix.Norms.Elementwise Topology ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)} {hw : IsPositiveForm w} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}
local notation "V" => (Fin n → ℂ)
local notation "W" => (Finset (Fin n) → ℂ)
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

/-- The commutator of the global operator with a smooth multiplier in a chart. -/
theorem dirac_multiplier_sub_coeff (h : FunC) (u : PolySection hw f) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) :
    (dirac hw f (multiplier hw f h u) - multiplier hw f h (dirac hw f u)).coeff e z =
      diracSymbol (metricMatrix w e) (h ∘ e.val.symm) z *ᵥ u.coeff e z := by
  rw [coeff_sub, Pi.sub_apply, Pi.sub_apply, dirac_coeff _ e hz, multiplier_coeff,
    dirac_coeff _ e hz]
  have he : (multiplier hw f h u).coeff e =
      fun y ↦ (h ∘ e.val.symm) y • u.coeff e y := funext (multiplier_coeff h u e)
  rw [he, polyDirac_smul _ _ ((smooth_complex_in_chart h e hz).differentiableAt (by simp))
    ((u.smooth e hz).differentiableAt (by simp)), Function.comp_apply, add_sub_cancel_left]

private theorem exists_metric_bound {K : Set V} (hK : IsCompact K) {A H : V → Spin n}
    (hA : ContinuousOn A K) (hH : ContinuousOn H K) (hp : ∀ z ∈ K, (H z).PosDef) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ∀ v : W,
      (star (A z *ᵥ v) ⬝ᵥ H z *ᵥ A z *ᵥ v).re ≤ C * (star v ⬝ᵥ H z *ᵥ v).re := by
  let B (z : V) := H z + (A z)ᴴ * H z * A z
  have hb : ContinuousOn B K := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hH.domRestrict.add
      ((hA.domRestrict.matrix_conjTranspose.matrix_mul hH.domRestrict).matrix_mul hA.domRestrict)
  have hbp (z : V) (hz : z ∈ K) : (B z).PosDef :=
    (hp z hz).add_posSemidef ((hp z hz).posSemidef.conjTranspose_mul_mul_same _)
  obtain ⟨c, hc, _, _, hlow⟩ := hK.exists_pos_bounds_re_dotProduct_mulVec hH hp
  obtain ⟨_, _, C, hC, hupp⟩ := hK.exists_pos_bounds_re_dotProduct_mulVec hb hbp
  have hcC := (div_pos hC hc).le
  refine ⟨C / c, hcC, fun z hz v ↦ ?_⟩
  calc
    _ ≤ (star v ⬝ᵥ B z *ᵥ v).re := by
      rw [show B z = H z + (A z)ᴴ * H z * A z from rfl, Matrix.add_mulVec, dotProduct_add,
        Complex.add_re, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec]
      exact le_add_of_nonneg_left ((hp z hz).posSemidef.re_dotProduct_nonneg v)
    _ ≤ C * ∑ i, ‖v i‖ ^ 2 := (hupp z hz v).2
    _ = (C / c) * (c * ∑ i, ‖v i‖ ^ 2) := by rw [← mul_assoc, div_mul_cancel₀ _ hc.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (hlow z hz v).1 hcC

variable [CompactSpace X]

omit [IsManifold 𝓘(ℂ, V) ω X] in
private theorem exists_pair_bound (T : PolySection hw f → PolySection hw f)
    (A : Chart n X → V → Spin n) (hA : ∀ e z, z ∈ e.val.target → ContinuousAt (A e) z)
    (hT : ∀ u e z, z ∈ e.val.target → (T u).coeff e z = A e z *ᵥ u.coeff e z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u x, ((T u).pair (T u) x).re ≤ C * (u.pair u x).re := by
  let P (s : Set X) := ∃ C : ℝ, 0 ≤ C ∧ ∀ u, ∀ x ∈ s,
    ((T u).pair (T u) x).re ≤ C * (u.pair u x).re
  suffices h : P Set.univ by
    obtain ⟨C, hC, hbound⟩ := h
    exact ⟨C, hC, fun u x ↦ hbound u x (Set.mem_univ _)⟩
  refine isCompact_univ.induction_on (p := P) ?_ ?_ ?_ ?_
  · exact ⟨0, le_rfl, fun _ _ hx ↦ (Set.notMem_empty _ hx).elim⟩
  · rintro s t hst ⟨C, hC, hb⟩
    exact ⟨C, hC, fun u x hx ↦ hb u x (hst hx)⟩
  · rintro s t ⟨C, hC, hb⟩ ⟨D, _, hd⟩
    refine ⟨max C D, hC.trans (le_max_left _ _), fun u x hx ↦ ?_⟩
    rcases hx with hx | hx
    · exact (hb u x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (u.pair_nonneg x))
    · exact (hd u x hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (u.pair_nonneg x))
  · intro x _
    let e := achart V x
    have hx : x ∈ e.val.source := mem_chart_source _ _
    obtain ⟨K, hK, hmem, hsub⟩ := exists_compact_subset e.val.open_target (e.val.map_source hx)
    let H (z : V) := lift (metricMatrix w e z)
    have hH : ContinuousOn H K := fun z hz ↦
      ((contDiff_lift n).continuous.continuousAt.comp
        (metricMatrix_smooth w e (hsub hz)).continuousAt).continuousWithinAt
    have hpos (z : V) (hz : z ∈ K) : (H z).PosDef := lift_posDef (hw.posDef e (hsub hz))
    have hc : ContinuousOn (A e) K :=
      fun z hz ↦ (hA e z (hsub hz)).continuousWithinAt
    obtain ⟨C, hC, hb⟩ := exists_metric_bound hK hc hH hpos
    refine ⟨e.val.source ∩ e.val ⁻¹' K, mem_nhdsWithin_of_mem_nhds
      (inter_mem (e.val.open_source.mem_nhds hx)
        ((e.val.continuousAt hx).preimage_mem_nhds (mem_interior_iff_mem_nhds.mp hmem))),
      C, hC, fun u y hy ↦ ?_⟩
    have hz := hsub hy.2
    have he (v : PolySection hw f) : v.pair v y =
        star (v.coeff e (e.val y)) ⬝ᵥ H (e.val y) *ᵥ v.coeff e (e.val y) := by
      simpa only [e.val.left_inv hy.1] using v.pair_chart v e hz
    rw [he, he, hT u e _ hz]
    exact hb _ hy.2 _

variable (hw f)

/-- Uniform pointwise bound for a scalar multiplier, in the exterior metric. -/
theorem exists_pair_bound_multiplier (h : FunC) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : PolySection hw f) x,
      ((multiplier hw f h u).pair (multiplier hw f h u) x).re ≤ C * (u.pair u x).re := by
  refine exists_pair_bound (multiplier hw f h) (fun e z ↦ h (e.val.symm z) • 1)
    (fun e _ hz ↦ ?_) (fun u e z _ ↦ ?_)
  · exact (smooth_complex_in_chart h e hz).continuousAt.smul continuousAt_const
  · rw [multiplier_coeff, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- Uniform pointwise bound for the commutator in the exterior metric. -/
theorem exists_pair_bound_dirac_multiplier_sub (h : FunC) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : PolySection hw f) x,
      let v := dirac hw f (multiplier hw f h u) - multiplier hw f h (dirac hw f u)
      (v.pair v x).re ≤ C * (u.pair u x).re := by
  refine exists_pair_bound
    (fun u ↦ dirac hw f (multiplier hw f h u) - multiplier hw f h (dirac hw f u))
    (fun e ↦ diracSymbol (metricMatrix w e) (h ∘ e.val.symm)) (fun e _ hz ↦ ?_)
    (fun u e _ hz ↦ dirac_multiplier_sub_coeff h u e hz)
  exact continuousAt_diracSymbol (metricMatrix_smooth w e hz).continuousAt
    (hw.posDef e hz).isUnit ((smooth_complex_in_chart h e hz).of_le (by simp))

end LeanGeometry.Kahler.PolySection
end
