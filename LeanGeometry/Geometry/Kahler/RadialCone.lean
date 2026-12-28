module

public import LeanGeometry.Geometry.Kahler.ConeExtension
public import LeanGeometry.Geometry.Kahler.ConeMetric

/-! # Radial geometry of the normalized potential

Use the original complex action on both spaces. The radial potential
is normalized to vanish at the vertex. In the unit link parametrization
the metric equation includes radial and angular components together.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Filter Set Real Topology
open scoped Manifold ContDiff

variable {n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- The rescaling action, extension, link homeomorphism and cone
metric for r² = 2G. The equation involving L below tests the radial
metric on arbitrary radial components and arbitrary tangent vectors
to the unit level, in any pair of regular charts. -/
@[expose] def IsRadialCone (hw : IsPositiveForm w) (j : X → Y) (o : Y)
    (P : Flow ℂ Y) (Q : Flow ℂ X) (G : Y → ℝ) (g : FunR) : Prop :=
    let Φ := realTime Q
    hw.ricci = 0 ∧ ddC n X g = w ∧
    (∀ z x, j (Q z x) = P z (j x)) ∧
    (∀ x t (e : Chart n X), Φ t x ∈ e.val.source →
      HasDerivAt (fun u ↦ e.val (Φ u x)) (hw.chartGradient g e (e.val (Φ t x))) t) ∧
    Continuous G ∧ IsProperMap G ∧
    (∀ y, ∃ B : ℝ, ∀ᶠ z in 𝓝 y, |G z| ≤ B) ∧
    (∀ y, G y = limsup G (𝓝[range j] y)) ∧
    (∀ H : Y → ℝ, Continuous H → (∀ x, H (j x) = G (j x)) → H = G) ∧
    G o = 0 ∧ (∀ y, 0 < G y ↔ y ≠ o) ∧
    (∀ y z, G (P z y) = exp (2 * z.re) * G y) ∧
    (∀ x, G (j x) = g x) ∧ (∀ x, hw.gradientSq g x = 2 * g x) ∧
    (∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target → Φ t (e.val.symm z) ∈ q.val.source →
      let H := q.val ∘ Φ t ∘ e.val.symm
      ∀ u v, w.val q (H z) ![fderiv ℂ H z u, fderiv ℂ H z v] = exp (2*t) * w.val e z ![u,v]) ∧
    (∀ (e a : Chart n X) z, z ∈ e.val.target → 2 * g (e.val.symm z) = 1 →
      ∀ s : ℝ, 0 < s → Φ (log s) (e.val.symm z) ∈ a.val.source →
      ∀ (b d : ℝ) (u v : V), fderiv ℝ (g ∘ e.val.symm) z u = 0 →
      fderiv ℝ (g ∘ e.val.symm) z v = 0 →
      let B := fun p : ℝ × V ↦ a.val (Φ (log p.1) (e.val.symm p.2))
      let L := fderiv ℝ B (s,z)
      w.val a (B (s,z)) ![L (b,u), Complex.I • L (d,v)] =
        b * d + s ^ 2 * w.val e z ![u, Complex.I • v]) ∧
    let P := {x : X // 0 < g x}
    ∃ e : (Ioi (0 : ℝ) × {x : P // √(2 * g x.val) = 1}) ≃ₜ P,
      (∀ s p, (e (s,p)).val = Φ (log s.val) p.val.val) ∧
      (∀ x, (e.symm x).1.val = √(2 * g x.val)) ∧
      (∀ x, (e.symm x).2.val.val = Φ (-log (√(2 * g x.val))) x.val)

/-- The normalized extension is nonnegative at singular points too. -/
theorem IsRadialCone.nonneg {hw : IsPositiveForm w} {j : X → Y} {o : Y}
    {P : Flow ℂ Y} {Q : Flow ℂ X} {G : Y → ℝ} {g : FunR}
    (h : hw.IsRadialCone j o P Q G g) (y : Y) : 0 ≤ G y := by
  obtain ⟨_,_,_,_,_,_,_,_,_,ho,hpos,_⟩ := h
  by_cases hy : y = o
  · rw [hy,ho]
  exact ((hpos y).mpr hy).le

end LeanGeometry.Kahler.IsPositiveForm
