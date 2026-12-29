module

import LeanGeometry.Geometry.Kahler.HorizontalTranslationRestriction
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA
open scoped Manifold ContDiff

local notation "V(" n ")" => (Fin n → ℂ)
local notation "N(" Z ")" => {x // Z x = 0}
variable {n m d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold 𝓘(ℂ, V(n)) ω X] {w : ↥(closedForms n X)}
    {Z : X → V(d)} [ChartedSpace V(m) N(Z)] [IsManifold 𝓘(ℂ, V(m)) ω N(Z)]
    {P : V(n) ≃L[ℂ] (V(d) × V(m))} {b : ↥(closedForms m N(Z))}

example
    (A : Chart m N(Z) → OpenPartialHomeomorph X V(n))
    (hA : ∀ g, IsFiberSlice Z 0 P (A g) g.val)
    (hpair : ∀ (g : Chart m N(Z)) (q : Chart n X) (v : V(m)),
      v ∈ g.val.target → (g.val.symm v).val ∈ q.val.source →
      ∀ u t, b.val g v ![u,t] = w.val q (q.val (g.val.symm v).val)
        ![fderiv ℂ (fun y ↦ q.val (g.val.symm y).val) v u,
          fderiv ℂ (fun y ↦ q.val (g.val.symm y).val) v t])
    (D : X → X) (E : N(Z) → N(Z)) (hDE : ∀ x, (E x).val = D x.val)
    (hE : ContMDiff 𝓘(ℂ, V(m)) 𝓘(ℂ, V(m)) ω E)
    (hD : ∀ (e q : Chart n X) z, z ∈ e.val.target → D (e.val.symm z) ∈ q.val.source →
      let F := q.val ∘ D ∘ e.val.symm
      ContDiffAt ℂ ω F z ∧ ∀ u v, w.val e z ![u,v] =
        w.val q (F z) ![fderiv ℂ F z u,fderiv ℂ F z v]) :
    ∀ (e q : Chart m N(Z)) z, z ∈ e.val.target → E (e.val.symm z) ∈ q.val.source →
      let F := q.val ∘ E ∘ e.val.symm
      ContDiffAt ℂ ω F z ∧ ∀ u v, b.val e z ![u,v] =
        b.val q (F z) ![fderiv ℂ F z u,fderiv ℂ F z v] :=
  isometry_zero_fiber_of_isometry A hA hpair D E hDE hE hD

assert_no_sorry LeanGeometry.Kahler.isometry_zero_fiber_of_isometry
