module

public import LeanGeometry.KahlerRicciFlow.CalabiConnection
public import LeanGeometry.KahlerRicciFlow.ScalarEvolution
import all LeanGeometry.KahlerRicciFlow.ScalarEvolution
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Abel

/-!
# Time derivative of the connection in the Calabi estimate

For the unnormalized flow the connection evolves by the negative
covariant derivative of the Ricci endomorphism. See Phong–Sesum–Sturm,
arXiv:math/0611794v2, (2.46)–(2.48). The background is fixed in time.
-/
public section
namespace KAWA
open Matrix Complex Set Filter
open scoped Topology Manifold ContDiff ComplexOrder Matrix.Norms.Elementwise
noncomputable section

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {g b w₀ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)}
  {z : Fin n → ℂ} {t T : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

private theorem time_wirtinger (hw : IsKahlerRicciFlow w₀ w T) (ht : t ∈ Ioo 0 T)
    (hp : IsKahler (w t)) (e : Chart n X) (hz : z ∈ e.val.target) (v : V) :
    HasDerivAt (fun s ↦ wirtinger (metricMatrix (w s) e) z v)
      (-wirtinger (metricMatrix (ricciForm (w t) hp) e) z v) t := by
  let R := metricMatrix (ricciForm (w t) hp) e
  have h := Ico_mem_nhds ht.1 ht.2
  have hr : ∀ᶠ y in 𝓝 z, HasDerivAt (fun s ↦ metricMatrix (w s) e y) ((-R) y) t :=
    (e.val.open_target.eventually_mem hz).mono fun _ hy ↦
      (hw.hasDerivWithinAt_metricMatrix ⟨ht.1.le,ht.2⟩ hp e hy).hasDerivAt h
  have hd := hasDerivAt_fderiv_space (f := fun s ↦ metricMatrix (w s) e) (g := -R)
    (((hw.1 e).interior h (e.val.open_target.mem_nhds hz)).of_le (by simp)) hr
  have ha (a : V) : HasDerivAt (fun s ↦ fderiv ℝ (metricMatrix (w s) e) z a)
      (-fderiv ℝ R z a) t := by
    have h' := hd.clm_apply (hasDerivAt_const t a)
    simp only [map_zero,add_zero,fderiv_neg,_root_.neg_apply] at h'
    exact h'
  have hb := ((ha v).sub ((ha (I • v)).const_smul I)).const_smul (2 : ℂ)⁻¹
  have he : (2 : ℂ)⁻¹ • (-(fderiv ℝ R z v) - I • -(fderiv ℝ R z (I • v))) =
      -wirtinger R z v := by
    unfold wirtinger
    rw [smul_neg,neg_sub_neg,← smul_neg,neg_sub]
    rfl
  rw [he] at hb
  exact hb

/-- Differentiate the Chern symbol for a fixed chart at an interior
space-time point. The two terms include the inverse metric variation. -/
theorem IsKahlerRicciFlow.hasDerivAt_chernSymbol (hw : IsKahlerRicciFlow w₀ w T)
    (ht : t ∈ Ioo 0 T) (hp : IsKahler (w t)) (e : Chart n X)
    (hz : z ∈ e.val.target) (k : Fin n) :
    let G := metricMatrix (w t) e z
    let R := metricMatrix (ricciForm (w t) hp) e
    HasDerivAt (fun s ↦ chernSymbol (w s) e z k)
      (G⁻¹ * (R z * chernSymbol (w t) e z k - wirtinger R z (Pi.single k 1))) t := by
  intro G R
  have h := Ico_mem_nhds ht.1 ht.2
  have hd := (hw.hasDerivWithinAt_metricMatrix ⟨ht.1.le,ht.2⟩ hp e hz).hasDerivAt h
  have hu : ∀ᶠ s in 𝓝 t, IsUnit (metricMatrix (w s) e z).det := by
    filter_upwards [h] with s hs
    exact isUnit_iff_ne_zero.mpr (metricMatrix_posDef (hw.2.2.choose s hs) e hz).det_pos.ne'
  have hi := matrix_inverse_deriv hd hu
  have hr := matrix_product_deriv hi (time_wirtinger hw ht hp e hz (Pi.single k 1))
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg] at hr
  unfold G R chernSymbol
  rw [Matrix.mul_sub,sub_eq_add_neg]
  simp only [Matrix.mul_assoc] at hr ⊢
  exact hr

/-- In the difference of connections the fixed background makes no
contribution to the time derivative. -/
theorem IsKahlerRicciFlow.hasDerivAt_connectionDifference (hw : IsKahlerRicciFlow w₀ w T)
    (ht : t ∈ Ioo 0 T) (hp : IsKahler (w t)) (b : ↥(closedForms n X))
    (e : Chart n X) (hz : z ∈ e.val.target) :
    let G := metricMatrix (w t) e z
    let R := metricMatrix (ricciForm (w t) hp) e
    HasDerivAt (fun s k ↦ chernSymbol (w s) e z k - chernSymbol b e z k)
      (fun k ↦ G⁻¹ * (R z * chernSymbol (w t) e z k - wirtinger R z (Pi.single k 1))) t := by
  intro G R
  exact hasDerivAt_pi.mpr fun k ↦ (hw.hasDerivAt_chernSymbol ht hp e hz k).sub_const _

local notation "Tns" => (Fin n → Mat)

/-- Two upper metric factors and one lower metric factor contract
the holomorphic connection tensor with its conjugate. -/
@[expose] def calabiContraction (U W G : Mat) (D E : Tns) : ℂ :=
  ∑ k, ∑ l, U k l * (W * ((E l)ᴴ * G * D k)).trace

private theorem contraction_deriv {Q G : ℝ → Mat} {D : ℝ → Tns}
    {q g' : Mat} {d : Tns} (hQ : HasDerivAt Q q t) (hG : HasDerivAt G g' t)
    (hD : HasDerivAt D d t) :
    HasDerivAt (fun r ↦ calabiContraction (Q r) (Q r) (G r) (D r) (D r))
      (calabiContraction q (Q t) (G t) (D t) (D t) +
       calabiContraction (Q t) q (G t) (D t) (D t) +
       calabiContraction (Q t) (Q t) g' (D t) (D t) +
       calabiContraction (Q t) (Q t) (G t) d (D t) +
       calabiContraction (Q t) (Q t) (G t) (D t) d) t := by
  simp only [calabiContraction, ← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.fun_sum fun l _ ↦ ?_
  let L : Mat →L[ℝ] Mat := (starL ℝ).toContinuousLinearMap
  have hE : HasDerivAt (fun r ↦ (D r l)ᴴ) ((d l)ᴴ) t :=
    L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mp hD l)
  have h := matrix_product_deriv hQ
    (matrix_product_deriv (matrix_product_deriv hE hG) (hasDerivAt_pi.mp hD k))
  let tr := (Matrix.traceLinearMap (Fin n) ℝ ℂ).toContinuousLinearMap
  have hl : HasDerivAt (fun r ↦ Q r k l) (q k l) t :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hQ k) l
  have hh := hl.mul (tr.hasFDerivAt.comp_hasDerivAt t h)
  convert hh using 1
  · rfl
  have htr (m : Mat) : tr m = m.trace := rfl
  simp only [Function.comp_apply, htr, Matrix.add_mul, Matrix.mul_add]
  erw [htr _]
  simp only [Matrix.trace_add]
  ring

/-- Time variation of the three metric factors and both tensor factors,
before cancellation against the spatial Laplacian. -/
theorem IsKahlerRicciFlow.hasDerivAt_calabiEnergy (hw : IsKahlerRicciFlow w₀ w T)
    (ht : t ∈ Ioo 0 T) (hp : IsKahler (w t)) (b : ↥(closedForms n X))
    (e : Chart n X) (hz : z ∈ e.val.target) :
    let G := metricMatrix (w t) e z
    let Q := G⁻¹
    let R := metricMatrix (ricciForm (w t) hp) e
    let q := Q * R z * Q
    let D := fun k ↦ chernSymbol (w t) e z k - chernSymbol b e z k
    let d := fun k ↦ Q * (R z * chernSymbol (w t) e z k - wirtinger R z (Pi.single k 1))
    HasDerivAt (fun r ↦ calabiEnergy b (w r) e z)
      (calabiContraction q Q G D D + calabiContraction Q q G D D +
       calabiContraction Q Q (-R z) D D + calabiContraction Q Q G d D +
       calabiContraction Q Q G D d).re t := by
  intro G Q R q D d
  have h := Ico_mem_nhds ht.1 ht.2
  have hd := (hw.hasDerivWithinAt_metricMatrix ⟨ht.1.le,ht.2⟩ hp e hz).hasDerivAt h
  have hu : ∀ᶠ s in 𝓝 t, IsUnit (metricMatrix (w s) e z).det := by
    filter_upwards [h] with s hs
    exact isUnit_iff_ne_zero.mpr (metricMatrix_posDef (hw.2.2.choose s hs) e hz).det_pos.ne'
  have hi := matrix_inverse_deriv hd hu
  rw [Matrix.mul_neg,Matrix.neg_mul,neg_neg] at hi
  have hS := contraction_deriv hi hd (hw.hasDerivAt_connectionDifference ht hp b e hz)
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hS).congr_of_eventuallyEq ?_
  filter_upwards [h] with s hs
  exact calabiEnergy_connection (b := b) (hw.2.2.choose s hs) e hz

end
end KAWA
