module

import LeanGeometry.Bridges.Kahler.KahlerSymplecticAction
import Mathlib.Util.AssertNoSorry

/-! Verify the underlying real symplectic form, its sign and equivariant Darboux charts. -/

open LeanGeometry.Kahler KAWA TauCeti Set
open scoped ContDiff Manifold

attribute [local instance] KAWA.real_smooth_manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
local notation "V" => (Fin n → ℂ)
local notation "IC" => 𝓘(ℂ, V)
local notation "J" => 𝓘(ℝ, V)

variable (w : ↥(closedForms n X))

noncomputable example : SmoothTwoForm J X := kahlerTwoForm w

example (x : X) (u v : TangentSpace J x) :
    (kahlerTwoForm w).eval₂ x u v = w.val (achart V x) (chartAt V x x) ![u, v] :=
  kahlerTwoForm_eval₂ w x u v

example (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (u v : V) :
    (kahlerTwoForm w).eval₂ (e.val.symm z)
      (mfderiv J J e.val.symm z u) (mfderiv J J e.val.symm z v) = w.val e z ![u, v] :=
  kahlerTwoForm_chart w e hz u v

example : (kahlerTwoForm w).IsClosed := isClosed_kahlerTwoForm w

example {P : X → X} (hs : ContMDiff J J ∞ P) (hh : ContMDiff IC IC ω P)
    (hp : ∀ (e : Chart n X) z, z ∈ e.val.target →
      ∀ u v, pullbackPairing w P e z u v = w.val e z ![u, v]) :
    SmoothForm.mpullback P hs (kahlerTwoForm w) = kahlerTwoForm w :=
  mpullback_kahlerTwoForm w hs hh hp

variable {w}

example (hw : IsPositiveForm w) : (kahlerTwoForm w).IsSymplectic :=
  hw.isSymplectic_kahlerTwoForm

example (hw : IsPositiveForm w) (u : C^∞⟮J, X; ℝ⟯) (x : X) (v : TangentSpace J x) :
    (kahlerTwoForm w).eval₂ x
      (Complex.I • hw.chartGradient u (achart V x) (chartAt V x x)) v = -mvfderiv J u x v :=
  hw.kahlerTwoForm_rotated_gradient u x v

example {hw : IsPositiveForm w} {u : C^∞⟮J, X; ℝ⟯} {γ : ℝ → X} {s : Set ℝ}
    (hγ : hw.IsRotatedGradientCurveOn u γ s) {t : ℝ} (ht : t ∈ s) (v : TangentSpace J (γ t)) :
    (kahlerTwoForm w).eval₂ (γ t) (mfderiv 𝓘(ℝ) J γ t (1 : ℝ)) v = -mvfderiv J u (γ t) v :=
  hγ.kahlerTwoForm_mfderiv ht v

example {EG HG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
    {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless] [TopologicalSpace G] [ChartedSpace HG G]
    [IsManifold IG ∞ G] [Group G] [IsTopologicalGroup G] [CompactSpace G] [MulAction G X]
    [ContMDiffSMul IG J ∞ G X] (hw : IsPositiveForm w)
    (hh : ∀ g : G, ContMDiff IC IC ω (fun x : X ↦ g • x))
    (hp : ∀ (g : G) (e : Chart n X) z, z ∈ e.val.target →
      ∀ u v, pullbackPairing w (fun x : X ↦ g • x) e z u v = w.val e z ![u, v])
    {p : X} (hfix : ∀ g : G, g • p = p) :
    ∃ c : PartialDiffeomorph J J X V ∞, p ∈ c.source ∧ c p = 0 ∧
      (∀ g : G, ∀ x ∈ c.source,
        g • x ∈ c.source ∧ c (g • x) = mfderiv J J (g • ·) p (c x)) ∧
      (∀ x ∈ c.source, ∀ u v : TangentSpace J x,
        (kahlerTwoForm w).eval₂ x u v =
          (kahlerTwoForm w).eval₂ p (mvfderiv J c x u) (mvfderiv J c x v)) ∧
      ∀ x ∈ c.source,
        (∀ g : G, g • x = x) ↔ ∀ g : G, mfderiv J J (g • ·) p (c x) = c x :=
  hw.exists_equivariant_darbouxChart (IG := IG) hh hp hfix

assert_no_sorry LeanGeometry.Kahler.kahlerTwoForm
assert_no_sorry LeanGeometry.Kahler.kahlerTwoForm_eval₂
assert_no_sorry LeanGeometry.Kahler.kahlerTwoForm_chart
assert_no_sorry LeanGeometry.Kahler.isClosed_kahlerTwoForm
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.isSymplectic_kahlerTwoForm
assert_no_sorry LeanGeometry.Kahler.mpullback_kahlerTwoForm
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.kahlerTwoForm_rotated_gradient
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.IsRotatedGradientCurveOn.kahlerTwoForm_mfderiv
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_equivariant_darbouxChart
