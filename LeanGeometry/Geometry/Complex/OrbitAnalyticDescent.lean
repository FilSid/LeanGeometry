module

public import LeanGeometry.Geometry.Complex.OrbitCauchyKernel
import LeanGeometry.Analysis.ExteriorCauchyIntegral
import LeanGeometry.Analysis.AnalyticTorusPairing
import LeanGeometry.Geometry.Complex.OrbitPolydisc
import LeanGeometry.Analysis.TorusIntegralSum
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Data.Fintype.BigOperators
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-! # Analytic descent at an arbitrary point of a finite linear quotient -/

public section
namespace LeanGeometry

open Filter Topology Metric Set Complex
open scoped Classical

variable {H : Type*} [Group H] [Fintype H] [DecidableEq H] {n : ℕ}
    (ρ : ContRepresentation ℂ H (Fin n → ℂ))

local notation "E" => (Fin n → ℂ)
local notation "Y" => ((H ⊕ H → Option (Fin n)) → ℂ)

/-- An analytic germ invariant under the stabilizer of its base point
is induced by an ambient analytic germ in the finite orbit coordinates.
The contour separates the given point from the rest of its orbit. -/
theorem exists_analyticAt_comp_orbitMoments {c : E} {f : E → ℂ}
    (hf : AnalyticAt ℂ f c)
    (hi : ∀ g : H, ρ g c = c → ∀ᶠ z in 𝓝 c, f (ρ g z) = f z) :
    ∃ F : Y → ℂ, AnalyticAt ℂ F (orbitMoments ρ c) ∧
      ∀ᶠ z in 𝓝 c, F (orbitMoments ρ z) = f z := by
  obtain ⟨R, hR, hu, hn⟩ := exists_polydisc_orbit_stabilizer ρ c
    (U := {w | AnalyticAt ℂ f w}) hf.eventually_analyticAt
  let T₀ := univ.pi fun i ↦ sphere (c i) (R i)
  let B := univ.pi fun i ↦ closedBall (c i) (R i)
  have ht : T₀ ⊆ B := fun _ hw i h ↦ sphere_subset_closedBall (hw i h)
  have ha (w : E) (hw : w ∈ T₀) : AnalyticAt ℂ f w := hu (ht hw)
  have hd : DifferentiableOn ℂ f B :=
    fun w hw ↦ (show AnalyticAt ℂ f w from hu hw).differentiableAt.differentiableWithinAt
  have hne (z : E) (hz : ∀ g : H, ∀ i, dist (ρ g z i) (c i) ≠ R i)
      (w : E) (hw : w ∈ T₀) (g : H) (i : Fin n) : w i ≠ ρ g z i := by
    intro e
    exact hz g i (e ▸ (show dist (w i) (c i) = R i from hw i (mem_univ i)))
  obtain ⟨K, hK⟩ := exists_analyticAt_orbitCauchyKernel ρ
  let L := fun y : Y ↦ ∯ w in T(c, R), K (y, w) • f w
  have hL : AnalyticAt ℂ L (orbitMoments ρ c) :=
    analyticAt_torusIntegral_smul_of_pos (K := K) hR
      (fun w hw ↦ (hK c w (hne c (fun g ↦ (hn.self_of_nhds g).1) w hw)).1) ha
  let S := Finset.univ.filter fun g : H ↦ ρ g c = c
  have hs : S.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [map_one]; rfl⟩⟩
  let b : ℂ := (2 * Real.pi * Complex.I) ^ n
  have hb : b ≠ 0 := by
    unfold b
    exact pow_ne_zero _ (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  have hsb : (S.card : ℂ) * b ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hs).ne') hb
  refine ⟨fun y ↦ ((S.card : ℂ) * b)⁻¹ * L y, analyticAt_const.mul hL, ?_⟩
  have hi' : ∀ᶠ z in 𝓝 c, ∀ g : H, ρ g c = c → f (ρ g z) = f z := by
    refine eventually_all.mpr fun g ↦ ?_
    by_cases hg : ρ g c = c
    · exact (hi g hg).mono fun _ he _ ↦ he
    · exact Eventually.of_forall fun _ h ↦ (hg h).elim
  filter_upwards [hn, hi'] with z hz hzi
  let G := fun (g : H) (w : E) ↦ (∏ i, (w i - ρ g z i))⁻¹ • f w
  have hd₀ (g : H) (w : E) (hw : w ∈ T₀) : (∏ i, (w i - ρ g z i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr (hne z (fun g ↦ (hz g).1) w hw g i)
  have hc (g : H) : ContinuousOn (G g) T₀ := by
    have h₁ : Continuous (fun w : E ↦ ∏ i, (w i - ρ g z i)) := by fun_prop
    exact (h₁.continuousOn.inv₀ (hd₀ g)).smul (hd.continuousOn.mono ht)
  have he : L (orbitMoments ρ z) = ∑ g, (∯ w in T(c, R), G g w) := by
    refine torusIntegral_eq_sum_of_eqOn c R hR _ G hc fun w hw ↦ ?_
    rw [(hK z w (hne z (fun g ↦ (hz g).1) w hw)).2, Finset.sum_smul]
  have hval (g : H) : (∯ w in T(c, R), G g w) = if ρ g c = c then b * f z else 0 := by
    split
    next hg =>
      have h := hd.torusIntegral_prod_sub_inv_smul ((hz g).2.mpr hg)
      rw [hzi g hg] at h
      exact h
    next hg =>
      exact torusIntegral_prod_sub_inv_smul_eq_zero_of_notMem_pi_ball
        hR hd (hz g).1 (mt (hz g).2.mp hg)
  have hl : L (orbitMoments ρ z) = ((S.card : ℂ) * b) * f z := by
    rw [he]
    simp_rw [hval]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  exact (congrArg (((S.card : ℂ) * b)⁻¹ * ·) hl).trans (inv_mul_cancel_left₀ hsb _)

end LeanGeometry
