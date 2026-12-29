module

import LeanGeometry.Geometry.Kahler.SubmersionBochner
import LeanGeometry.Bridges.Kahler.HorizontalTranslationOrdered
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Complex
open scoped Manifold ContDiff RealInnerProductSpace

variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "C" => (Fin d → ℂ)
local notation "T" => euclideanModelEquiv n

example (hw : IsPositiveForm w) (hc : IsCompleteMetric w)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v, 0 ≤ hw.ricci.val e z ![v,I • v])
    (Z : X → C)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (hsub : ∀ (e : Chart n X) z, z ∈ e.val.target →
      let D := fderiv ℂ (Z ∘ e.val.symm) z
      let H := {v | ∀ u, D u = 0 → realMetricPairing (w.val e z) (T u) (T v) = 0}
      (∀ u v, v ∈ H → realMetricPairing (w.val e z) (T u) (T v) =
        ⟪euclideanModelEquiv d (D u), euclideanModelEquiv d (D v)⟫) ∧
      Set.SurjOn D H Set.univ) :
    ∃ (s : Fin d → C^∞⟮𝓘(ℝ, V), X; ℝ⟯) (A B : C → X → X),
      (∀ i (e : Chart n X) z, z ∈ e.val.target →
        fderiv ℂ (Z ∘ e.val.symm) z (hw.chartGradient (s i) e z) = Pi.single i 1) ∧
      (∀ x, A 0 x = x) ∧ (∀ u x, A u (B u x) = x) ∧ (∀ u x, B u (A u x) = x) ∧
      (∀ u x, Z (A u x) = Z x + u) ∧ (∀ u x, Z (B u x) = Z x - u) ∧
      ∀ u (e q : Chart n X) z, z ∈ e.val.target → A u (e.val.symm z) ∈ q.val.source →
        let F := fun p : C × V ↦ q.val (A p.1 (e.val.symm p.2))
        ContDiffAt ℂ ω F (u,z) ∧ ∃ D : V →L[ℂ] V,
          (∀ v b, w.val q (F (u,z)) ![D v,D b] = w.val e z ![v,b]) ∧
          ∀ a v, fderiv ℂ F (u,z) (a,v) =
            D (v + ∑ i, a i • hw.chartGradient (s i) e z) := by
  obtain ⟨s,r,hz,hi,hs,hr,hss,hrr,hsr,hd⟩ :=
    hw.exists_parallel_frame_of_holomorphic_submersion hR Z hh
      (fun e z h ↦ ⟨_, (hsub e z h).1, (hsub e z h).2⟩)
  obtain ⟨A,B,_,_,hab,hba,hza,hzb,ha,_,h0⟩ :=
    hw.exists_ordered_translations hc s r Z hz hi hs hr hss hrr hsr
  exact ⟨s,A,B,hd,h0,hab,hba,hza,hzb,ha⟩

assert_no_sorry IsPositiveForm.exists_parallel_frame_of_holomorphic_submersion
assert_no_sorry IsPositiveForm.exists_ordered_translations
#print axioms IsPositiveForm.exists_parallel_frame_of_holomorphic_submersion
#print axioms IsPositiveForm.exists_ordered_translations
