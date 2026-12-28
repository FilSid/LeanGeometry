module

import LeanGeometry.Geometry.Kahler.CanonicalCoefficients
import LeanGeometry.Geometry.Kahler.CanonicalDensity
import Mathlib.Util.AssertNoSorry
import Mathlib.Tactic.FieldSimp

/-! One weight component gives a Ricci-flat volume and the opposite dual character. -/

open LeanGeometry.Kahler KAWA Topology
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
    {m : ℕ} {j : X → Y} {Φ : Flow ℝ X} {Ψ : Flow ℝ Y} {o : Y}
    {E : Y → Type*} [∀ y, AddCommMonoid (E y)] [∀ y, Module ℂ (E y)]
    {I : Type*} [Fintype I] {r : I → ℝ}
local notation "V" => (Fin n → ℂ)

example (A : AnticanonicalFamily (n := n) m j Φ Ψ o E r) (hm : 0 < m)
    {d : ℕ} {ι : Y → Fin d → ℂ} {α : Fin d → ℝ}
    (hι : IsInducing ι) (ho : ι o = 0) (hα : ∀ i, 0 < α i)
    (hscale : ∀ y t i, ι (Ψ t y) i = (Real.exp (α i * t) : ℂ) * ι y i)
    (hequiv : ∀ t x, j (Φ t x) = Ψ t (j x)) :
    ∃ (i : I) (τ : Chart n X → V → ℂ) (Ω : PositiveVolume n X),
      (∀ y, A.σ i y ≠ 0) ∧ ricciVolume Ω = 0 ∧
      (∀ e z, z ∈ e.val.target →
        Real.log (Ω.density e z) = Real.log (Complex.normSq (τ e z)) / (m : ℝ)) ∧
      ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ t, Φ t (e.val.symm z) ∈ e.val.source →
        let F := e.val ∘ Φ t ∘ e.val.symm
        τ e (F z) * (LinearMap.toMatrix' (fderiv ℂ F z).toLinearMap).det ^ m =
          (Real.exp (-r i * t) : ℂ) * τ e z := by
  obtain ⟨i, s, hi, _, hs, hn, hc, hd⟩ := A.exists_coefficients hι ho hα hscale hequiv
  obtain ⟨ha, hb, hj⟩ := canonical_frame_of_anticanonical m s hs hn hc
  obtain ⟨Ω, hr, hlog⟩ := exists_canonical_density m hm (fun e ↦ (s e)⁻¹) ha hb hj
  refine ⟨i, fun e ↦ (s e)⁻¹, Ω, hi, hr, hlog, ?_⟩
  intro e z hz t ht F
  have hp : s e (F z) ≠ 0 := hn e _ (e.val.map_source ht)
  have hq := hn e z hz
  have hw : (Real.exp (r i * t) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  simp only [Pi.inv_apply, neg_mul, Real.exp_neg, Complex.ofReal_inv]
  apply mul_left_cancel₀ hp
  rw [← mul_assoc, mul_inv_cancel₀ hp, one_mul, hd e z hz t ht]
  field_simp
  rfl

assert_no_sorry LeanGeometry.Kahler.AnticanonicalFamily
assert_no_sorry LeanGeometry.Kahler.AnticanonicalFamily.exists_coefficients
