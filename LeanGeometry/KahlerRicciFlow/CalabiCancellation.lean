module

public import LeanGeometry.KahlerRicciFlow.CalabiMetric
public import LeanGeometry.KahlerRicciFlow.CalabiVariation
public import LeanGeometry.KahlerRicciFlow.CalabiTensor
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Cancellation of the metric variations in the Calabi heat identity

All three metric variations cancel in the centered frame. What remains
is the pairing of the connection heat operator with the connection
difference, in both orders, minus the full first derivative dissipation.
This precedes the use of the contracted Bianchi identity.
-/

public section
namespace KAWA
open Matrix Complex Filter Set
open scoped ComplexOrder Topology Manifold ContDiff Matrix.Norms.Elementwise
noncomputable section
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 1000000
variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Tns" => (Fin n → Mat)
local notation "Cov" => (Fin n → Fin n → Fin n → ℂ)

private def lowerVariation (G : Mat) (D : Tns) : (Mat × Tns) →ₗ[ℝ] Cov where
  toFun p k := p.1 * D k + G * p.2 k
  map_add' := by
    intro p q
    funext k
    change (p.1 + q.1) * D k + G * (p.2 k + q.2 k) =
      p.1 * D k + G * p.2 k + (q.1 * D k + G * q.2 k)
    rw [Matrix.add_mul, Matrix.mul_add]
    abel
  map_smul' := by
    intro r p
    funext k
    change (r • p.1) * D k + G * (r • p.2 k) = r • (p.1 * D k + G * p.2 k)
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_add]

private def energyVariation (G : Mat) (D : Tns) : (Mat × Tns) →ₗ[ℝ] ℝ where
  toFun p :=
    let A : Cov := fun k ↦ G * D k
    let a := lowerVariation G D p
    fderiv ℝ calabiPair G p.1 A A + calabiPair G a A + calabiPair G A a
  map_add' := by
    intro p q
    simp only [Prod.fst_add, map_add]
    let A : Cov := fun k ↦ G * D k
    let a := lowerVariation G D
    let M := fderiv ℝ calabiPair G
    let B := calabiPair G
    change M p.1 A A + M q.1 A A + (B (a p) A + B (a q) A) +
      (B A (a p) + B A (a q)) =
      M p.1 A A + B (a p) A + B A (a p) + (M q.1 A A + B (a q) A + B A (a q))
    abel
  map_smul' := by
    intro r p
    have h : (r • p).1 = r • p.1 := rfl
    simp only [h, RingHom.id_apply, map_smul, smul_add]
    rfl

private theorem contraction_lower (G : Mat) (hG : G.PosDef) (E F : Tns) :
    calabiPair G (fun k ↦ G * E k) (fun k ↦ G * F k) =
      (calabiContraction G⁻¹ G⁻¹ G F E).re := by
  rw [calabiPair_apply]
  apply congrArg Complex.re
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [conjTranspose_mul, hG.isHermitian.eq, Matrix.mul_assoc _ G⁻¹,
    Matrix.nonsing_inv_mul_cancel_left G _ (isUnit_iff_ne_zero.mpr hG.det_pos.ne')]

private theorem connection_variation (G : Mat) (hG : G.PosDef) (D d : Tns) :
    energyVariation G D (0, d) =
      (calabiContraction G⁻¹ G⁻¹ G d D + calabiContraction G⁻¹ G⁻¹ G D d).re := by
  have he : lowerVariation G D (0, d) = fun k ↦ G * d k := by
    funext k
    change 0 * D k + G * d k = _
    rw [Matrix.zero_mul,zero_add]
  let A : Cov := fun k ↦ G * D k
  change fderiv ℝ calabiPair G 0 A A + calabiPair G (lowerVariation G D (0,d)) A +
    calabiPair G A (lowerVariation G D (0,d)) = _
  rw [he, map_zero, _root_.zero_apply, _root_.zero_apply, zero_add,
    Complex.add_re, ← contraction_lower G hG D d, ← contraction_lower G hG d D]
  exact add_comm _ _

private theorem time_variation (G : Mat) (hG : G.PosDef) (R : Mat) (D d : Tns) :
    let Q := G⁻¹
    let q := Q * R * Q
    (calabiContraction q Q G D D + calabiContraction Q q G D D +
      calabiContraction Q Q (-R) D D + calabiContraction Q Q G d D +
      calabiContraction Q Q G D d).re = energyVariation G D (-R,d) := by
  intro Q q
  have he : lowerVariation G D (-R,0) = fun k ↦ -R * D k := by
    funext k
    change -R * D k + G * 0 = _
    rw [Matrix.mul_zero,add_zero]
  have h : energyVariation G D (-R,0) =
      (calabiContraction q Q G D D + calabiContraction Q q G D D +
        calabiContraction Q Q (-R) D D).re := by
    let A : Cov := fun k ↦ G * D k
    change fderiv ℝ calabiPair G (-R) A A + calabiPair G (lowerVariation G D (-R,0)) A +
      calabiPair G A (lowerVariation G D (-R,0)) = _
    rw [he]
    exact calabiPair_variation G hG R D
  have hp : ((-R,d) : Mat × Tns) = (-R,0) + (0,d) := by simp
  rw [hp, map_add, h, connection_variation G hG D d, add_assoc, Complex.add_re]

private theorem sum_variation (L : (Mat × Tns) →ₗ[ℝ] ℝ)
    (h : V → Mat) (d : V → Tns) (P : Mat) :
    let v := fun a i ↦ P i a
    (∑ a, (L (h (v a), d (v a)) + L (h (I • v a), d (I • v a))) / 4) =
      L (∑ a, (4 : ℝ)⁻¹ • (h (v a) + h (I • v a)),
         ∑ a, (4 : ℝ)⁻¹ • (d (v a) + d (I • v a))) := by
  intro v
  let u := fun a ↦ (4 : ℝ)⁻¹ • ((h (v a),d (v a)) + (h (I • v a),d (I • v a)))
  have he : (∑ a, (4 : ℝ)⁻¹ • (h (v a) + h (I • v a)),
      ∑ a, (4 : ℝ)⁻¹ • (d (v a) + d (I • v a))) = ∑ a, u a := by
    apply Prod.ext
    · rw [Prod.fst_sum]
      rfl
    · rw [Prod.snd_sum]
      rfl
  rw [he, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  unfold u
  rw [map_smul, map_add, smul_eq_mul, div_eq_inv_mul]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {g b : ↥(closedForms n X)} {z : Fin n → ℂ}

/-- The contraction of the component Hessian of the connection difference
in the centered holomorphic frame. -/
@[expose] def connectionFrameLaplacian (b g : ↥(closedForms n X)) (e : Chart n X)
    (z : V) (P : Mat) : Tns :=
  let D : V → Tns := connectionDifferenceFrame b g e z
  let U := fderiv ℝ (fderiv ℝ D) z
  ∑ a : Fin n, (4 : ℝ)⁻¹ •
      (U (fun i ↦ P i a) (fun i ↦ P i a) +
       U (I • (fun i ↦ P i a)) (I • (fun i ↦ P i a)))

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X] in
private theorem connection_center (b g : ↥(closedForms n X)) (e : Chart n X) (z : V) :
    connectionDifferenceFrame b g e z z =
      fun k ↦ chernSymbol g e z k - chernSymbol b e z k := by
  funext k
  simp only [connectionDifferenceFrame, chernFrame_center, inv_one, Matrix.one_apply,
    ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Matrix.one_mul, Matrix.mul_one]

private theorem covariant_center (hg : IsKahler g) (b : ↥(closedForms n X))
    (e : Chart n X) (hz : z ∈ e.val.target) :
    let G := metricMatrix g e
    let J := chernFrame G z
    pullThree (J z) (relativeMetricDerivative b g e z) =
      fun k ↦ G z * (chernSymbol g e z k - chernSymbol b e z k) := by
  intro G J
  funext k
  have hi := isUnit_iff_ne_zero.mpr (metricMatrix_posDef hg e hz).det_pos.ne'
  simp only [pullThree, J, chernFrame_center, conjTranspose_one, Matrix.one_apply,
    ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Matrix.one_mul, Matrix.mul_one]
  unfold G relativeMetricDerivative chernSymbol
  rw [Matrix.mul_sub, Matrix.mul_nonsing_inv_cancel_left _ _ hi]

private theorem second_variation (hb : IsKahler b) (hg : IsKahler g)
    (e : Chart n X) (hz : z ∈ e.val.target) (v : V) :
    let G := metricMatrix g e
    let J := chernFrame G z
    let H := fun y ↦ (J y)ᴴ * G y * J y
    let D := connectionDifferenceFrame b g e z
    calabiSecond b g e z v = energyVariation (G z) (D z)
      (fderiv ℝ (fderiv ℝ H) z v v, fderiv ℝ (fderiv ℝ D) z v v) := by
  intro G J H D
  let A : V → Cov := fun y ↦ pullThree (J y) (relativeMetricDerivative b g e y)
  have he : H z = G z := by
    unfold H J
    rw [chernFrame_center, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  have ha : A z = fun k ↦ G z * D z k := by
    unfold D
    rw [connection_center]
    exact covariant_center hg b e hz
  let h := fderiv ℝ (fderiv ℝ H) z v v
  let a := fderiv ℝ (fderiv ℝ A) z v v
  have hv : a = lowerVariation (G z) (D z) (h, fderiv ℝ (fderiv ℝ D) z v v) :=
    calabi_tensor_second hb hg e hz v
  change fderiv ℝ calabiPair (H z) h (A z) (A z) + calabiPair (H z) a (A z) +
    calabiPair (H z) (A z) a = _
  rw [he, ha, hv]
  rfl

private theorem spatial_variation (hb : IsKahler b) (hg : IsKahler g)
    (e : Chart n X) (hz : z ∈ e.val.target) {P : Mat} (hP : (metricMatrix g e z)⁻¹ = P * Pᴴ) :
    let G := metricMatrix g e z
    let D := fun k ↦ chernSymbol g e z k - chernSymbol b e z k
    (∑ a : Fin n, (calabiSecond b g e z (fun i ↦ P i a) +
        calabiSecond b g e z (I • (fun i ↦ P i a))) / 4) =
      energyVariation G D (-metricMatrix (ricciForm g hg) e z,
        connectionFrameLaplacian b g e z P) := by
  intro G D
  let J := chernFrame (metricMatrix g e) z
  let H := fun y ↦ (J y)ᴴ * metricMatrix g e y * J y
  let C := connectionDifferenceFrame b g e z
  let h := fun v ↦ fderiv ℝ (fderiv ℝ H) z v v
  let d := fun v ↦ fderiv ℝ (fderiv ℝ C) z v v
  have he (v : V) : calabiSecond b g e z v = energyVariation G D (h v, d v) := by
    have hu := second_variation hb hg e hz v
    dsimp only at hu
    rw [connection_center] at hu
    exact hu
  simp only [he]
  refine (sum_variation (energyVariation G D) h d P).trans ?_
  exact congrArg (fun m ↦ energyVariation G D (m, connectionFrameLaplacian b g e z P))
    (sum_frame_hessian_chernFrame_metric hg e hz hP)

/-- The heat operator on the squared norm reduces to the heat operator
on the connection difference and the negative dissipation. This equality
does not assume an evolution inequality or a curvature bound. -/
theorem IsKahlerRicciFlow.calabi_heat_connection
    {w₀ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {t T : ℝ}
    (hw : IsKahlerRicciFlow w₀ w T) (ht : t ∈ Ioo 0 T)
    (hb : IsKahler b) (hg : IsKahler (w t)) (e : Chart n X)
    (hz : z ∈ e.val.target) {P : Mat} (hP : (metricMatrix (w t) e z)⁻¹ = P * Pᴴ) :
    let G := metricMatrix (w t) e z
    let D := fun k ↦ chernSymbol (w t) e z k - chernSymbol b e z k
    let d := deriv (fun s k ↦ chernSymbol (w s) e z k - chernSymbol b e z k) t
    let E := d - connectionFrameLaplacian b (w t) e z P
    deriv (fun s ↦ calabiEnergy b (w s) e z) t -
        complexLaplacian hg (calabiFunction hb hg) (e.val.symm z) =
      (calabiContraction G⁻¹ G⁻¹ G E D + calabiContraction G⁻¹ G⁻¹ G D E).re -
      calabiDissipation b (w t) e z P := by
  intro G D d E
  let R := metricMatrix (ricciForm (w t) hg) e
  let L := connectionFrameLaplacian b (w t) e z P
  have hp : G.PosDef := metricMatrix_posDef hg e hz
  have hd : d = fun k ↦ G⁻¹ *
      (R z * chernSymbol (w t) e z k - wirtinger R z (Pi.single k 1)) :=
    (hw.hasDerivAt_connectionDifference ht hg b e hz).deriv
  rw [hw.calabi_heat_identity ht hb hg e hz hP, spatial_variation hb hg e hz hP,
    time_variation G hp (R z) D, ← hd, ← map_sub]
  have hs : ((-R z,d) : Mat × Tns) - (-R z,L) = (0,E) := by
    rw [Prod.mk_sub_mk, sub_self]
  rw [hs, connection_variation G hp D E]

private theorem contraction_le (G : Mat) (hG : G.PosDef) (D E : Tns) :
    (calabiContraction G⁻¹ G⁻¹ G E D + calabiContraction G⁻¹ G⁻¹ G D E).re ≤
      connectionSquare G D + connectionSquare G E := by
  let U : Cov := fun k ↦ G * D k
  let W : Cov := fun k ↦ G * E k
  let B := calabiPair G
  have h : 0 ≤ B (U - W) (U - W) := by
    unfold B
    rw [calabiPair_self]
    exact (Complex.nonneg_iff.mp (traceTensorSquare_nonneg hG hG (U - W))).1
  have he : B (U - W) (U - W) = B U U - B W U - (B U W - B W W) := by
    rw [map_sub, map_sub]
    rfl
  rw [he] at h
  change _ ≤ (calabiContraction G⁻¹ G⁻¹ G D D).re + (calabiContraction G⁻¹ G⁻¹ G E E).re
  rw [Complex.add_re, ← contraction_lower G hG D E, ← contraction_lower G hG E D,
    ← contraction_lower G hG D D, ← contraction_lower G hG E E]
  change B U W + B W U ≤ B U U + B W W
  linarith only [h]

/-- A pointwise estimate in terms of the remaining connection heat
operator. The dissipation is the full sum of both gradient squares. -/
theorem IsKahlerRicciFlow.calabi_heat_le_connection
    {w₀ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {t T : ℝ}
    (hw : IsKahlerRicciFlow w₀ w T) (ht : t ∈ Ioo 0 T)
    (hb : IsKahler b) (hg : IsKahler (w t)) (e : Chart n X)
    (hz : z ∈ e.val.target) {P : Mat} (hP : (metricMatrix (w t) e z)⁻¹ = P * Pᴴ) :
    let G := metricMatrix (w t) e z
    let d := deriv (fun s k ↦ chernSymbol (w s) e z k - chernSymbol b e z k) t
    let E := d - connectionFrameLaplacian b (w t) e z P
    let S := calabiFunction hb hg
    deriv (fun s ↦ calabiEnergy b (w s) e z) t - complexLaplacian hg S (e.val.symm z) ≤
      S (e.val.symm z) + connectionSquare G E - calabiDissipation b (w t) e z P := by
  intro G d E S
  unfold S
  rw [hw.calabi_heat_connection ht hb hg e hz hP, calabiFunction_apply hb hg e hz,
    calabiEnergy_connection hg e hz]
  exact sub_le_sub (contraction_le G (metricMatrix_posDef hg e hz) _ E) le_rfl

end
end KAWA
