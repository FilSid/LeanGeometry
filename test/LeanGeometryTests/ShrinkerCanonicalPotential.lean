module

import LeanGeometry.Geometry.Kahler.CanonicalPotential
import LeanGeometry.Geometry.Kahler.CanonicalCoefficients
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Topology
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
    {m : ℕ} {j : X → Y} {Φ : Flow ℝ X} {Ψ : Flow ℝ Y} {o : Y}
    {E : Y → Type*} [∀ y, AddCommMonoid (E y)] [∀ y, Module ℂ (E y)]
    {I : Type*} [Fintype I] {r : I → ℝ}
local notation "V" => (Fin n → ℂ)

local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example {w : ↥(closedForms n X)} (hw : IsPositiveForm w) {f : FunR}
    (heq : hw.ricci + ddC n X f = w)
    (ha : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (hw.chartGradient f e) z)
    (hflow : ∀ x t (e : Chart n X), Φ t x ∈ e.val.source →
      HasDerivAt (fun u ↦ e.val (Φ u x)) (hw.chartGradient f e (e.val (Φ t x))) t)
    (hreg : ∀ (t : ℝ) (e g : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ g.val.source →
      let F := fun u ↦ g.val ∘ Φ u ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    (A : AnticanonicalFamily (n := n) m j Φ Ψ o E r) (hm : 0 < m)
    {d : ℕ} {ι : Y → Fin d → ℂ} {α : Fin d → ℝ}
    (hι : IsInducing ι) (ho : ι o = 0) (hα : ∀ i, 0 < α i)
    (hscale : ∀ y t i, ι (Ψ t y) i = (Real.exp (α i * t) : ℂ) * ι y i)
    (hequiv : ∀ t x, j (Φ t x) = Ψ t (j x)) :
    ∃ (i : I) (Ω : PositiveVolume n X), (∀ y, A.σ i y ≠ 0) ∧ ricciVolume Ω = 0 ∧
      ddC n X (hw.conePotential f Ω) = w ∧
      ∀ (e : Chart n X) z, z ∈ e.val.target →
        fderiv ℝ (hw.conePotential f Ω ∘ e.val.symm) z (Complex.I • hw.chartGradient f e z) = 0 := by
  obtain ⟨i,s,hi,_,hs,hn,hc,he⟩ := A.exists_coefficients hι ho hα hscale hequiv
  obtain ⟨Ω,hΩ,_,hp,hrot⟩ := hw.exists_volume_of_anticanonical heq ha Φ hflow hreg
    hm (r i) s hs hn hc he
  exact ⟨i,Ω,hi,hΩ,hp,hrot⟩

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_volume_of_anticanonical
