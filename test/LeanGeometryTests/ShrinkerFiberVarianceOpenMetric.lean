module

import LeanGeometry.Bridges.Kahler.FiberVarianceOpenMetric
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler Matrix Filter TopologicalSpace
open scoped ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    {w : ↥(closedForms n X)}

example (hw : IsPositiveForm w) (U : Opens X) [hU : Nonempty U]
    (e : Chart n U) (g : Chart n X) (he : e.val = g.val.subtypeRestr hU)
    {z : V(n)} (hz : z ∈ e.val.target) :
    (positive_restrictClosed hw U).volume.density e z = hw.volume.density g z :=
  hw.volume_restrictClosed_density U e g he hz

variable [IsManifold I(n) ω X]

example (hw : IsPositiveForm w) (U : Opens X) [hU : Nonempty U]
    (e : Chart n U) (g : Chart n X) (he : e.val = g.val.subtypeRestr hU)
    {z : V(n)} (hz : z ∈ e.val.target) :
    (positive_restrictClosed hw U).ricci.val e z = hw.ricci.val g z :=
  hw.ricci_restrictClosed_chart U e g he hz

example (hw : IsPositiveForm w) (U : Opens X) [hU : Nonempty U]
    (p : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯) (e : Chart n U) (g : Chart n X) (he : e.val = g.val.subtypeRestr hU)
    {z : V(n)} (hz : z ∈ e.val.target) :
    (ricciVolume (scaleVolume (positive_restrictClosed hw U).volume (primitiveOn U p))).val e z =
      (ricciVolume (scaleVolume hw.volume p)).val g z :=
  hw.ricciVolume_scale_restrictClosed_chart U p e g he hz

variable [T3Space X] {φ : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}

example (hs : IsKahlerRicciShrinker w φ a) (U : Opens X) [hU : Nonempty U] :
    (positive_restrictClosed hs.positive U).ricci + ddC n U (primitiveOn U φ) =
      a • restrictClosed w U :=
  hs.restrict_form_equation U

variable {m d : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace V(m) Y]

example (hs : IsKahlerRicciShrinker w φ a) (U : Opens X) [Nonempty U]
    {q : U → Y} {y : Y} {P : V(n) ≃L[ℂ] (V(m) × V(d))}
    [ChartedSpace V(d) {x // q x = y}] [IsManifold I(d) ω {x // q x = y}]
    (A : Chart d {x // q x = y} → OpenPartialHomeomorph U V(n))
    (hA : ∀ e, IsFiberSlice q y P (A e) e.val) :
    IsPositiveForm (fiberMetric (positive_restrictClosed hs.positive U).volume A hA (primitiveOn U φ) a) :=
  hs.openFiberMetric_positive U A hA

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.volume_restrictClosed_density
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.ricci_restrictClosed_chart
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.ricciVolume_scale_restrictClosed_chart
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.restrict_form_equation
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.openFiberMetric_positive
