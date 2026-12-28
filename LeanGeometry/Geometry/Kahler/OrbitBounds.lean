module

public import LeanGeometry.Geometry.Kahler.ConeContraction
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Propagation of a single bound near the attracting vertex

A regular function whose orbital derivative extends continuously only
needs a bound near the vertex. Each finite orbit increment extends to
a continuous ambient function, even at other singular points.
-/

public section
namespace Flow

open Filter Real Set Topology

/-- Transfer a bound in one ambient neighborhood of the vertex to a
neighborhood of every point by following the ambient action. -/
theorem locally_bounded_of_vertex {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (Ψ : Flow ℝ Y) (Φ : Flow ℝ X) {j : X → Y}
    (he : ∀ t x, j (Φ t x) = Ψ t (j x))
    {d : ℕ} {q : Y → Fin d → ℂ} (hq : IsInducing q) {o : Y} (ho : q o = 0)
    {β : Fin d → ℝ} (hβ : ∀ k, 0 < β k)
    (hscale : ∀ y t k, q (Ψ t y) k = (exp (β k * t) : ℂ) * q y k)
    {p : X → ℝ} {H : Y → ℝ} (hc : Continuous H)
    (hd : ∀ x t, HasDerivAt (fun s ↦ p (Φ s x)) (H (j (Φ t x))) t)
    (hb : ∃ D : ℝ, ∀ᶠ z in 𝓝 o, ∀ x, j x = z → |p x| ≤ D) (y : Y) :
    ∃ D : ℝ, ∀ᶠ z in 𝓝 y, ∀ x, j x = z → |p x| ≤ D := by
  obtain ⟨D,hD⟩ := hb
  obtain ⟨U,hU,hop,hoU⟩ := mem_nhds_iff.mp hD
  obtain ⟨t,ht⟩ := ((Ψ.tendsto_vertex (j := id) hq ho hβ hscale y).eventually
    (hop.eventually_mem hoU)).exists
  let B (z : Y) (s : ℝ) := H (Ψ s z)
  let A (z : Y) := ∫ s in t..0, B z s
  have hB : Continuous (Function.uncurry B) := hc.comp (Ψ.continuous continuous_snd continuous_fst)
  have hA : Continuous A :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := B) hB t 0
  have hinc (x : X) : A (j x) = p x - p (Φ t x) := by
    have hd' (s : ℝ) (_ : s ∈ uIcc t 0) : HasDerivAt (fun u ↦ p (Φ u x)) (B (j x) s) s := by
      simpa only [B, he] using hd x s
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd'
      ((hB.uncurry_left (j x)).intervalIntegrable t 0)
    rw [Φ.map_zero_apply] at h
    exact h
  refine ⟨|A y| + 1 + D, ?_⟩
  have ht' : ∀ᶠ z in 𝓝 y, Ψ t z ∈ U :=
    (Ψ.continuous (continuous_const (y := t)) continuous_id).continuousAt.eventually
      (hop.eventually_mem ht)
  filter_upwards [ht', hA.abs.continuousAt.eventually (gt_mem_nhds (lt_add_one |A y|))]
    with z hz ha
  rintro x rfl
  have hu : |p (Φ t x)| ≤ D := hU hz _ (he _ _)
  rw [← sub_add_cancel (p x) (p (Φ t x)), ← hinc]
  exact (abs_add_le _ _).trans (add_le_add (le_of_lt ha) hu)

end Flow
