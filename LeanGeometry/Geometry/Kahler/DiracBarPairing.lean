module

public import LeanGeometry.Geometry.Kahler.DiracSection
public import LeanGeometry.Geometry.Kahler.DiracBochnerOperators
import LeanGeometry.Geometry.Kahler.DiracDolbeaultChange
import LeanGeometry.Geometry.Kahler.DiracLogChange
import LeanGeometry.Geometry.Kahler.DiracLocalAdjointPair

/-! # Hermitian pairing on antiholomorphic derivatives of polyvectors -/

public section
namespace LeanGeometry.Kahler.PolySection

open KAWA Matrix Exterior Filter
open scoped ContDiff Manifold Topology

noncomputable section

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "W" => (Finset (Fin n) → ℂ)

private theorem coeff_change (A B : M n) (u : Fin n → W) (i : Fin n) :
    (∑ j, (A * B) i j • u j) = ∑ k, A i k • ∑ j, B k j • u j := by
  simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

private theorem lower_change (J A : M n) (U : Fin n → W) (j : Fin n) :
    (∑ i, star (J i j) • ∑ k, A i k • ∑ p, J k p • (lift J *ᵥ U p)) =
      lift J *ᵥ ∑ p, (Jᴴ * A * J) j p • U p := by
  simp only [coeff_change, conjTranspose_apply, mulVec_sum, mulVec_smul]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    {hw : IsPositiveForm w} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}

private theorem lower_derivative (u : PolySection hw f) (e q : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (hx : e.val.symm z ∈ q.val.source) (j : Fin n) :
    let H := q.val ∘ e.val.symm
    let J := LinearMap.toMatrix' (fderiv ℂ H z).toLinearMap
    (∑ i, star (J i j) • wirtingerBar (u.coeff q) (H z) (Pi.single i 1)) =
      lift J *ᵥ wirtingerBar (u.coeff e) z (Pi.single j 1) := by
  intro H J
  obtain ⟨hH, hJ, hG, -⟩ := hw.chartLogWeight_change f e q hz hx
  have hc := raisedBar_change (hH.of_le (by simp)) hJ
    ((u.smooth e hz).differentiableAt (by simp))
    ((u.smooth q (q.val.map_source hx)).differentiableAt (by simp))
    (u.change_eventually e q hz hx) hG
  simp only [H, Function.comp_apply] at hc ⊢
  simp only [← hw.metric_raisedBar q (q.val.map_source hx), hc]
  rw [← hw.metric_raisedBar e hz]
  have ht := lower_change J (metricMatrix w q (H z)) (fun p ↦ raisedBar (metricMatrix w e) p
    (u.coeff e) z) j
  rw [← show metricMatrix w e z = Jᴴ * metricMatrix w q (H z) * J from hG] at ht
  exact ht

/-- The full antiholomorphic derivative pairing, with both the tangent
index and the exterior indices measured in the given Hermitian metric. -/
@[expose] def barPair (u v : PolySection hw f) (x : X) : ℂ :=
  let e := achart V x
  let z := e.val x
  ∑ i, star (wirtingerBar (u.coeff e) z (Pi.single i 1)) ⬝ᵥ
    (lift (metricMatrix w e z) *ᵥ raisedBar (metricMatrix w e) i (v.coeff e) z)

theorem barPair_chart (u v : PolySection hw f) (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    u.barPair v (e.val.symm z) = ∑ i, star (wirtingerBar (u.coeff e) z (Pi.single i 1)) ⬝ᵥ
      (lift (metricMatrix w e z) *ᵥ raisedBar (metricMatrix w e) i (v.coeff e) z) := by
  let q := achart V (e.val.symm z)
  let H := q.val ∘ e.val.symm
  let J := LinearMap.toMatrix' (fderiv ℂ H z).toLinearMap
  have hx : e.val.symm z ∈ q.val.source := mem_chart_source _ _
  obtain ⟨hH, hJ, hG, -⟩ := hw.chartLogWeight_change f e q hz hx
  have hc := raisedBar_change (hH.of_le (by simp)) hJ
    ((v.smooth e hz).differentiableAt (by simp))
    ((v.smooth q (q.val.map_source hx)).differentiableAt (by simp))
    (v.change_eventually e q hz hx) hG
  change (∑ i, star (wirtingerBar (u.coeff q) (H z) (Pi.single i 1)) ⬝ᵥ
    (lift (metricMatrix w q (H z)) *ᵥ raisedBar (metricMatrix w q) i (v.coeff q) (H z))) = _
  simp only [H, Function.comp_apply] at hc ⊢
  simp only [hc, mulVec_sum, mulVec_smul, dotProduct_sum, dotProduct_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h := congrArg star (lower_derivative u e q hz hx j)
  simp only [Function.comp_apply] at hG h
  simp only [star_sum, star_smul, star_star, star_mulVec] at h
  simp only [← smul_dotProduct, ← sum_dotProduct]
  rw [h, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
    ← lift_conjTranspose, ← lift_mul, ← lift_mul, ← hG]

theorem barPair_continuous (u v : PolySection hw f) : Continuous (u.barPair v) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  have h := hw.polyBarPair_smooth e hz (contDiffAt_const (c := (0 : ℝ)))
    (u.smooth e hz) (v.smooth e hz)
  apply (h.continuousAt.comp (e.val.continuousAt hx)).congr
  filter_upwards [e.val.open_source.mem_nhds hx] with y hy
  have h' := u.barPair_chart v e (e.val.map_source hy)
  rw [e.val.left_inv hy] at h'
  simpa only [Function.comp_apply, polyBarPair, Real.exp_zero, Complex.ofReal_one,
    one_mul] using h'.symm

omit [IsManifold 𝓘(ℂ, V) ω X] in
theorem barPair_add_left (u v t : PolySection hw f) (x : X) :
    (u + v).barPair t x = u.barPair t x + v.barPair t x := by
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  have hu := (u.smooth e hz).differentiableAt (by simp)
  have hv := (v.smooth e hz).differentiableAt (by simp)
  have h (i : Fin n) :
      wirtingerBar ((u + v).coeff e) (e.val x) (Pi.single i 1) =
        wirtingerBar (u.coeff e) (e.val x) (Pi.single i 1) +
        wirtingerBar (v.coeff e) (e.val x) (Pi.single i 1) := by
    simp only [coeff_add, Pi.add_apply, wirtingerBar, fderiv_add hu hv,
      _root_.add_apply, smul_add]
    abel
  simp only [e] at h
  simp only [barPair, h, star_add, add_dotProduct, Finset.sum_add_distrib]

end
end LeanGeometry.Kahler.PolySection
