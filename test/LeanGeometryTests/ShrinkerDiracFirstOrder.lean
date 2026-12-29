module

import Mathlib.Util.AssertNoSorry
import LeanGeometry.Geometry.Kahler.DiracFirstOrder

/-! # Coordinate representation of the graded Dirac operator -/

open LeanGeometry.Kahler LeanGeometry.Exterior KAWA Complex Filter DiracSmoothing
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise

variable {n a b : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "W" => (Finset (Fin n) → ℂ)
variable {z : Fin n → ℂ} {u : (Fin n → ℂ) → Finset (Fin n) → ℂ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {w : ↥(closedForms n X)}

example : PolyIndex n b = {J : Finset (Fin n) // J.card % 2 = b} := rfl

example (n : ℕ) (d : Fin n × Bool) :
    polyDirection n d = if d.2 then I • Pi.single d.1 1 else Pi.single d.1 1 := rfl

example (G : V → M n) (i : PolyIndex n b) (j : PolyIndex n a)
    (d : Fin n × Bool) (z : V) :
    polyPrincipal G i j d z =
      let c := ∑ h, create h i.val j.val * (G z)⁻¹ h d.1
      let p := annihilate d.1 i.val j.val
      if d.2 then (2 : ℂ)⁻¹ * I * (c + p) else (2 : ℂ)⁻¹ * (c - p) := rfl

example (L : V → ℝ) (i : PolyIndex n b) (j : PolyIndex n a) (z : V) :
    polyLower L i j z =
      -(∑ h, annihilate h i.val j.val * wirtinger (fun y ↦ (L y : ℂ)) z (Pi.single h 1)) := rfl

example (hw : IsPositiveForm w) (e : Chart n X)
    (i : PolyIndex n b) (j : PolyIndex n a) (d : Fin n × Bool) :
    ContDiffOn ℝ ∞ (polyPrincipal (metricMatrix w e) i j d) e.val.target :=
  hw.polyPrincipal_smooth e i j d

example [IsManifold 𝓘(ℂ, V) ω X] (hw : IsPositiveForm w)
    (f : C^∞⟮𝓘(ℝ, V), X; ℝ⟯) (e : Chart n X) (i : PolyIndex n b) (j : PolyIndex n a) :
    ContDiffOn ℝ ∞ (polyLower (chartLogWeight w f e) i j) e.val.target :=
  hw.polyLower_smooth f e i j

example (G : V → M n) (L : V → ℝ) (hu : DifferentiableAt ℝ u z)
    (hgrade : ∀ᶠ y in 𝓝 z, ∀ J : Finset (Fin n), J.card % 2 ≠ a → u y J = 0)
    (i : PolyIndex n b) :
    polyDirac G L u z i.val = firstOrder (polyDirection n) (polyPrincipal G) (polyLower L)
      (fun (j : PolyIndex n a) y ↦ u y j.val) i z :=
  polyDirac_eq_firstOrder G L hu hgrade i

example {hw : IsPositiveForm w} {f : C^∞⟮𝓘(ℝ, V), X; ℝ⟯}
    (s : PolySection hw f) (hs : s ∈ PolySection.grade hw f a)
    (e : Chart n X) (hz : z ∈ e.val.target) (i : PolyIndex n b) :
    polyDirac (metricMatrix w e) (chartLogWeight w f e) (s.coeff e) z i.val =
      firstOrder (polyDirection n) (polyPrincipal (metricMatrix w e))
        (polyLower (chartLogWeight w f e)) (fun (j : PolyIndex n a) y ↦ s.coeff e y j.val) i z :=
  s.polyDirac_eq_firstOrder hs e hz i

example {hw : IsPositiveForm w} {f : C^∞⟮𝓘(ℝ, V), X; ℝ⟯}
    (s : PolySection hw f) (hs : s ∈ PolySection.grade hw f 0)
    (e : Chart n X) (hz : z ∈ e.val.target) (i : {J : Finset (Fin n) // J.card % 2 = 1}) :
    polyDirac (metricMatrix w e) (chartLogWeight w f e) (s.coeff e) z i.val =
      firstOrder (polyDirection n) (polyPrincipal (metricMatrix w e))
        (polyLower (chartLogWeight w f e))
        (fun (j : {J : Finset (Fin n) // J.card % 2 = 0}) y ↦ s.coeff e y j.val) i z :=
  s.polyDirac_eq_firstOrder hs e hz i

variable {v : PolyIndex n a → (Fin n → ℂ) → ℂ}

example (z : V) (J : Finset (Fin n)) :
    polyOfGrade v z J = if h : J.card % 2 = a then v ⟨J, h⟩ z else 0 := rfl

example (z : V) (j : PolyIndex n a) : polyOfGrade v z j.val = v j z :=
  polyOfGrade_apply v z j

example (z : V) (J : Finset (Fin n)) (h : J.card % 2 ≠ a) : polyOfGrade v z J = 0 :=
  polyOfGrade_zero v z J h

example (hv : ∀ j, ContDiff ℝ ∞ (v j)) : ContDiff ℝ ∞ (polyOfGrade v) :=
  contDiff_polyOfGrade hv

example {K : Set V} (hK : IsClosed K) (hv : ∀ j, tsupport (v j) ⊆ K) :
    tsupport (polyOfGrade v) ⊆ K :=
  tsupport_polyOfGrade_subset hK hv

example (G : V → M n) (L : V → ℝ) (hv : ∀ j, DifferentiableAt ℝ (v j) z) (i : PolyIndex n b) :
    polyDirac G L (polyOfGrade v) z i.val =
      firstOrder (polyDirection n) (polyPrincipal G) (polyLower L) v i z :=
  polyDirac_polyOfGrade G L hv i

assert_no_sorry LeanGeometry.Kahler.PolyIndex
assert_no_sorry LeanGeometry.Kahler.polyDirection
assert_no_sorry LeanGeometry.Kahler.polyPrincipal
assert_no_sorry LeanGeometry.Kahler.polyLower
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.polyPrincipal_smooth
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.polyLower_smooth
assert_no_sorry LeanGeometry.Kahler.polyDirac_eq_firstOrder
assert_no_sorry LeanGeometry.Kahler.PolySection.polyDirac_eq_firstOrder
assert_no_sorry LeanGeometry.Kahler.polyOfGrade
assert_no_sorry LeanGeometry.Kahler.polyOfGrade_apply
assert_no_sorry LeanGeometry.Kahler.polyOfGrade_zero
assert_no_sorry LeanGeometry.Kahler.contDiff_polyOfGrade
assert_no_sorry LeanGeometry.Kahler.tsupport_polyOfGrade_subset
assert_no_sorry LeanGeometry.Kahler.polyDirac_polyOfGrade
