module

import LeanGeometry.Geometry.Kahler.ConeVertex
import Mathlib.Util.AssertNoSorry

open Real Set Topology

example {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {d : ℕ} {q : Y → Fin d → ℂ} {o : Y} {β : Fin d → ℝ}
    (Ψ : Flow ℝ Y) (Φ : Flow ℝ X)
    {j : X → Y} (hd : DenseRange j) (he : ∀ t x, j (Φ t x) = Ψ t (j x))
    (hq : IsEmbedding q) (ho : q o = 0) (hβ : ∀ k, 0 < β k)
    (hscale : ∀ y t k, q (Ψ t y) k = (exp (β k * t) : ℂ) * q y k)
    {F : Y → ℝ} (hF : IsProperMap F) (hlow : ∃ a, ∀ y, a ≤ F y)
    (c : ℝ) (hg : ∀ x t, c + F (j (Φ t x)) = exp (2 * t) * (c + F (j x))) :
    let G := fun y ↦ c + F y
    let P := {y : Y // y ≠ o}
    G o = 0 ∧ (∀ y, 0 < G y ↔ y ≠ o) ∧
      ∃ e : (Ioi (0 : ℝ) × {y : P // √(2 * G y.val) = 1}) ≃ₜ P,
        (∀ r p, (e (r,p)).val = Ψ (log r.val) p.val.val) ∧
        (∀ x, (e.symm x).1.val = √(2 * G x.val)) ∧
        (∀ x, (e.symm x).2.val.val = Ψ (-log (√(2 * G x.val))) x.val) := by
  obtain ⟨hz,hp,hs⟩ := Ψ.extend_homogeneous_potential Φ hd he hq ho hβ hscale hF hlow c hg
  exact ⟨hz,hp,Ψ.punctured_homeomorph (continuous_const.add hF.continuous) hp hs⟩

assert_no_sorry Flow.extend_homogeneous_potential
assert_no_sorry Flow.punctured_homeomorph
