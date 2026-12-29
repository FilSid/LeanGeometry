module

public import LeanGeometry.KahlerRicciFlow.HeatDomain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-!
# Recovering a flow from the chartwise perturbation

The smoothness input is only on the shorter interval used for the flow.
The trial and the solution of the perturbation problem need not each
be globally smooth in time. Determinant densities are transported before
using positivity of the resulting Kähler form.
-/

public section
namespace KAWA
open Matrix Set Filter
open scoped Manifold Topology ContDiff ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯

omit [T2Space X] [CompactSpace X] in
private theorem determinant_density_change (a : ↥(closedForms n X)) (Ω : PositiveVolume n X)
    (e j : Chart n X) {z : V} (hz : z ∈ e.val.target) (hx : e.val.symm z ∈ j.val.source) :
    (n.factorial : ℝ) * (metricMatrix a e z).det.re / Ω.density e z =
      n.factorial * (metricMatrix a j (j.val (e.val.symm z))).det.re /
        Ω.density j (j.val (e.val.symm z)) := by
  have he : (metricMatrix a e z).det.re =
      Complex.normSq (chartJac e j z) * (metricMatrix a j (j.val (e.val.symm z))).det.re := by
    rw [metricMatrix_det_change_complex a e j hz hx, Complex.re_ofReal_mul]
    rfl
  rw [he,Ω.change e j z hz hx,mul_left_comm,mul_div_mul_left _ _
    (Complex.normSq_pos.mpr (chartJac_ne_zero e j hz hx)).ne']

private theorem add_log_det (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) :
    Real.log (a * b / d) + Real.log (c / b) = Real.log (a * c / d) := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  congr 1
  field_simp

/-- A smooth sum on any shorter positive interval suffices. Input from the
perturbation is required only on the original finite cover. The conclusion
uses the original initial metric and the rescaled time. -/
theorem solvesKRF_of_trial_variation (g₀ : KahlerMetric n X)
    {c ε T : ℝ} (hc : 0 < c) (hT : 0 < T) (htε : T ≤ ε) (hε : ε ≤ 1)
    {s : Finset X} {e : X → Chart n X} {K : X → Set V}
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hcov : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (ψ : ℝ → FunR) (u : X × ℝ → ℝ)
    (hf : SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ ψ p.2 p.1 + u p) T)
    (h0 : ∀ x, ψ 0 x + u (x,0) = 0) :
    let g := fun t : ℝ ↦ c • g₀.val + t • (-ricciForm g₀.val g₀.property) + ddC n X (ψ t)
    let Ω := kahlerVolume (c • g₀.val) (g₀.property.smul hc)
    (∀ t ∈ Ico 0 T, IsKahler (g t)) →
    (∀ p : ChartPoints s K,
      let t := p.2.val.1
      let x := (chartPoint e p).1
      let A := metricMatrix (g t) (e p.1) p.2.val.2
      let Y := chartLevi (fun y ↦ u (y,t)) (e p.1) p.2.val.2
      (A + Y).PosDef ∧ (t ≤ ε →
        HasDerivWithinAt (fun r ↦ ψ r x + u (x,r))
          (kahlerLog (g t) Ω x + Real.log ((A + Y).det.re / A.det.re)) (Icc 0 ε) t)) →
    ∃! w, SolvesKRF (mul_pos (inv_pos.mpr hc) hT) g₀ w := by
  intro g Ω hg hd
  refine solvesKRF_of_dilated_log g₀ hc hT hf h0 ?_
  intro t ht j z hz
  let x := j.val.symm z
  obtain ⟨i,hi,hx,hy⟩ := hcov x
  let y := (e i).val x
  have hy' : y ∈ (e i).val.target := (hK i).2 (interior_subset hy)
  have hte := ht.2.le.trans htε
  let p : ChartPoints s K := ⟨⟨i,hi⟩,⟨(t,y),⟨ht.1, hte.trans hε⟩, interior_subset hy⟩⟩
  let A := metricMatrix (g t) (e i) y
  let Y := chartLevi (fun a ↦ u (a,t)) (e i) y
  have hp : (A + Y).PosDef := (hd p).1
  have h : HasDerivWithinAt (fun r ↦ ψ r ((e i).val.symm y) + u ((e i).val.symm y,r))
      (kahlerLog (g t) Ω ((e i).val.symm y) + Real.log ((A + Y).det.re / A.det.re))
      (Icc 0 ε) t := (hd p).2 hte
  let φ : FunR := ⟨fun a ↦ ψ t a + u (a,t), hf.contMDiff_slice ht⟩
  let W := c • g₀.val + t • (-ricciForm g₀.val g₀.property) + ddC n X φ
  have hW : W = g t + ddC n X (φ - ψ t) := by
    unfold W g
    rw [map_sub]
    abel
  have hφ : ⇑(φ - ψ t) = fun a ↦ u (a,t) := by
    funext a
    change ψ t a + u (a,t) - ψ t a = _
    abel
  have hm : metricMatrix W (e i) y = A + Y := by
    rw [hW,metricMatrix_add,metricMatrix_ddC _ _ hy',hφ]
    rfl
  have hl : kahlerLog (g t) Ω ((e i).val.symm y) + Real.log ((A + Y).det.re / A.det.re) =
      Real.log (n.factorial * (metricMatrix W j z).det.re / Ω.density j z) := by
    rw [kahlerLog_chart (hg t ht) Ω _ hy',determinant_density_change W Ω j (e i) hz hx]
    change Real.log (n.factorial * A.det.re / Ω.density (e i) y) + _ =
      Real.log (n.factorial * (metricMatrix W (e i) y).det.re / Ω.density (e i) y)
    rw [hm]
    exact add_log_det _ _ _ _ (factorial_pos_real n) (metricMatrix_det_pos (hg t ht) _ hy')
      (Complex.pos_iff.mp hp.det_pos).1 (Ω.positive _ _ hy')
  rw [hl,show (e i).val.symm y = x from (e i).val.left_inv hx] at h
  unfold W at h
  rw [metricMatrix_add,metricMatrix_add,metricMatrix_smul t,metricMatrix_ddC _ j hz] at h
  have hsub : Ico 0 T ⊆ Icc 0 ε := fun _ hr ↦ ⟨hr.1, hr.2.le.trans htε⟩
  exact h.mono hsub

end KAWA
