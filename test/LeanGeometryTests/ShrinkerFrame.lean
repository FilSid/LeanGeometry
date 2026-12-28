module

import LeanGeometry.Geometry.Kahler.CanonicalFrame
import LeanGeometry.Geometry.Kahler.CanonicalDensity
import Mathlib.Util.AssertNoSorry

/-! The chosen weight component gives both the density and its dual character. -/

open LeanGeometry.Kahler KAWA Topology
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
local notation "V" => (Fin n → ℂ)

example {Y : Type*} [TopologicalSpace Y] (j : X → Y)
    (Ψ : Flow ℝ Y) {d : ℕ} {ι : Y → Fin d → ℂ} {o : Y} {α : Fin d → ℝ}
    (hι : IsInducing ι) (ho : ι o = 0) (hα : ∀ i, 0 < α i)
    (hscale : ∀ y t i, ι (Ψ t y) i = (Real.exp (α i * t) : ℂ) * ι y i)
    {E : Y → Type*} [∀ y, AddCommMonoid (E y)] [∀ y, Module ℂ (E y)]
    {I : Type*} [Fintype I] (σ : I → ∀ y, E y)
    (L : ∀ t y, E y →ₗ[ℂ] E (Ψ t y)) (r : I → ℝ) (hv : ∑ i, σ i o ≠ 0)
    (hc : ∀ i, IsClosed {y | σ i y = 0})
    (he : ∀ i t y, σ i (Ψ t y) = (Real.exp (r i * t) : ℂ) • L t y (σ i y))
    (m : ℕ) (hm : 0 < m) (s : I → Chart n X → V → ℂ) (U : Chart n X → V → V)
    (hs : ∀ i (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (s i e) z)
    (hz : ∀ i (e : Chart n X) z, z ∈ e.val.target →
      (s i e z = 0 ↔ σ i (j (e.val.symm z)) = 0))
    (ht : ∀ i (e g : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ g.val.source →
      s i e z * chartJac e g z ^ m = s i g (g.val (e.val.symm z)))
    (hd : ∀ i (e : Chart n X) z, z ∈ e.val.target →
      fderiv ℂ (s i e) z (U e z) - (m : ℂ) *
        (LinearMap.toMatrix' (fderiv ℂ (U e) z).toLinearMap).trace * s i e z =
          (r i : ℂ) * s i e z) :
    ∃ (i : I) (Ω : PositiveVolume n X), (∀ y, σ i y ≠ 0) ∧ ricciVolume Ω = 0 ∧
      ∀ e z, z ∈ e.val.target →
        Real.log (Ω.density e z) = Real.log (Complex.normSq ((s i e z)⁻¹)) / (m : ℝ) ∧
        fderiv ℂ (s i e)⁻¹ z (U e z) + (m : ℂ) *
          (LinearMap.toMatrix' (fderiv ℂ (U e) z).toLinearMap).trace * (s i e z)⁻¹ =
            ((-r i : ℝ) : ℂ) * (s i e z)⁻¹ := by
  obtain ⟨i, hi⟩ := Ψ.exists_nowhere_zero_eigensection hι ho hα hscale σ L r hv hc he
  have hn (e : Chart n X) (z : V) (h : z ∈ e.val.target) : s i e z ≠ 0 :=
    mt (hz i e z h).mp (hi _)
  obtain ⟨ha, hb, hj⟩ := canonical_frame_of_anticanonical m (s i) (hs i) hn (ht i)
  obtain ⟨Ω, hr, hlog⟩ := exists_canonical_density m hm (fun e ↦ (s i e)⁻¹) ha hb hj
  refine ⟨i, Ω, hi, hr, fun e z h ↦ ⟨hlog e z h, ?_⟩⟩
  exact canonical_eigen_of_anticanonical m (r i) (s i e) (U e)
    ((hs i e z h).differentiableAt (by simp)) (hn e z h) (hd i e z h)

assert_no_sorry Flow.exists_nowhere_zero_eigensection
assert_no_sorry LeanGeometry.Kahler.canonical_frame_of_anticanonical
assert_no_sorry LeanGeometry.Kahler.canonical_eigen_of_anticanonical
