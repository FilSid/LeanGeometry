module

import LeanGeometry.Geometry.Kahler.DiracExtension
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler LeanGeometry.Kahler.PolySection Filter
open scoped ContDiff Manifold Topology

noncomputable section

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] {w : ↥(closedForms n X)}
  (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯) (e : Chart n X)
  (u : (Fin n → ℂ) → Finset (Fin n) → ℂ) (hsm : ContDiff ℝ ∞ u)
  (hc : HasCompactSupport u) (hs : tsupport u ⊆ e.val.target)

example : PolySection hw f := extend hw f e u hsm hc hs

example : (extend hw f e u hsm hc hs).coeff e = u := extend_coeff hw f e u hsm hc hs

example (q : Chart n X) {z : Fin n → ℂ} (hz : z ∈ q.val.target)
    (hout : q.val.symm z ∉ e.val.symm '' tsupport u) :
    (extend hw f e u hsm hc hs).coeff q =ᶠ[𝓝 z] 0 :=
  extend_coeff_eventually_eq_zero hw f e u hsm hc hs q hz hout

example (q : Chart n X) {z : Fin n → ℂ} (hz : z ∈ q.val.target)
    (hout : q.val.symm z ∉ e.val.source ∨ e.val (q.val.symm z) ∉ tsupport u) :
    (extend hw f e u hsm hc hs).coeff q z = 0 :=
  extend_coeff_eq_zero hw f e u hsm hc hs q hz hout

example (v : (Fin n → ℂ) → Finset (Fin n) → ℂ) (hsm' : ContDiff ℝ ∞ v)
    (hc' : HasCompactSupport v) (hs' : tsupport v ⊆ e.val.target) :
    extend hw f e (u + v) (hsm.add hsm') (hc.add hc')
      ((tsupport_add u v).trans (Set.union_subset hs hs')) =
    extend hw f e u hsm hc hs + extend hw f e v hsm' hc' hs' :=
  extend_add hw f e u hsm hc hs v hsm' hc' hs'

example (c : ℂ) :
    extend hw f e (c • u) (hsm.const_smul c) hc.smul_left
      ((tsupport_smul_subset_right (fun _ ↦ c) u).trans hs) =
    c • extend hw f e u hsm hc hs :=
  extend_smul hw f e u hsm hc hs c

example {b : ℕ} (hu : ∀ z (I : Finset (Fin n)), I.card % 2 ≠ b → u z I = 0) :
    extend hw f e u hsm hc hs ∈ grade hw f b :=
  extend_mem_grade hw f e u hsm hc hs hu

example {z : Fin n → ℂ} (hz : z ∈ e.val.target) :
    (dirac hw f (extend hw f e u hsm hc hs)).coeff e z =
      polyDirac (metricMatrix w e) (chartLogWeight w f e) u z := by
  rw [dirac_coeff _ e hz, extend_coeff]

assert_no_sorry extend
assert_no_sorry extend_coeff
assert_no_sorry extend_coeff_eventually_eq_zero
assert_no_sorry extend_coeff_eq_zero
assert_no_sorry extend_add
assert_no_sorry extend_smul
assert_no_sorry extend_mem_grade

end
