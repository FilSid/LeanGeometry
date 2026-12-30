module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranch
public import LeanGeometry.Bridges.Kahler.ShrinkerCircleDensity
public import LeanGeometry.Geometry.Kahler.FlowPairing
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # The global correction in the Ricci equation for a circle reduction

The squared gradient length of the Hamiltonian is constant on each
circle orbit. On a regular level it is positive, so its logarithm
minus the soliton potential descends continuously to the orbit space.
In the finite quotient charts this is precisely the smooth correction
of Sun–Zhang (3.4).
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA MulAction Complex
open scoped Manifold ContDiff

section
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
local notation "V" => (Fin n → ℂ)

variable (hw : IsPositiveForm w) (u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯)
    (hgen : ∀ (x : X) (e : Chart n X), x ∈ e.val.source →
      HasDerivAt (fun r ↦ e.val (Circle.exp r • x)) (I • hw.chartGradient u e (e.val x)) 0)
    (f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯)
    (hhol : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω (fun x : X ↦ g • x))
    (hf : ∀ (g : Circle) (x : X), f (g • x) = f x)
    (hp : ∀ (g : Circle) (e : Chart n X) z, z ∈ e.val.target →
      ∀ v r, pullbackPairing w (fun x : X ↦ g • x) e z v r = w.val e z ![v,r])
    (t : ℝ) (hreg : TauCeti.IsRegularValue 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ) u t)

include hgen hhol hp in
/-- A holomorphic Hamiltonian circle preserving the form preserves the
length of the gradient, including at fixed points. -/
theorem gradientSq_circle_smul (g : Circle) (x : X) :
    hw.gradientSq u (g • x) = hw.gradientSq u x := by
  let e := achart V x
  let q := achart V (g • x)
  have he : x ∈ e.val.source := mem_chart_source _ _
  have hq : g • x ∈ q.val.source := mem_chart_source _ _
  have h := hp g e (e.val x) (e.val.map_source he)
    (hw.chartGradient u e (e.val x)) (I • hw.chartGradient u e (e.val x))
  simp only [pullbackPairing, Function.comp_apply, e.val.left_inv he, map_smul] at h
  rw [hw.gradient_smul u hhol hgen g x e q he hq] at h
  exact h

local notation "L" => (hw.circleLevel u hgen t)
local notation "Q" => (orbitRel.Quotient Circle L)

/-- The correction on the ordinary orbit space, with the additive sign
convention of Sun–Zhang (3.4). Regularity ensures a positive log argument. -/
@[expose] noncomputable def circleRicciCorrection : C(Q, ℝ) := by
  let F : L → ℝ := fun x ↦ Real.log (hw.gradientSq u x.val) - f x.val
  have hF (g : Circle) (x : L) : F (g • x) = F x := by
    change Real.log (hw.gradientSq u (g • x.val)) - f (g • x.val) = _
    rw [hw.gradientSq_circle_smul u hgen hhol hp, hf]
  have hn (x : L) : hw.gradientSq u x.val ≠ 0 := by
    let e := achart V x.val
    have he : x.val ∈ e.val.source := mem_chart_source _ _
    exact (hw e _ (e.val.map_source he) _
      (hw.chartGradient_ne_zero_of_regular u t hreg x.val x.property e he)).ne'
  refine ⟨TauCeti.MulAction.orbitRelQuotientLift F hF, ?_⟩
  have hq : Topology.IsQuotientMap (Quotient.mk (orbitRel Circle L)) := isQuotientMap_quot_mk
  rw [hq.continuous_iff, TauCeti.MulAction.orbitRelQuotientLift_comp_mk]
  exact (((hw.gradientSq_continuous u).comp continuous_subtype_val).log hn).sub
    (f.contMDiff.continuous.comp continuous_subtype_val)

/-- Every lift of an orbit computes the same value of the correction. -/
theorem circleRicciCorrection_mk (x : L) :
    hw.circleRicciCorrection u hgen f hhol hf hp t hreg (Quotient.mk (orbitRel Circle L) x) =
      Real.log (hw.gradientSq u x.val) - f x.val := by
  exact TauCeti.MulAction.orbitRelQuotientLift_mk _

include hhol hf hp hreg in
theorem ricciCorrection_eq_of_orbit_eq {x y : L}
    (h : Quotient.mk (orbitRel Circle L) x = Quotient.mk (orbitRel Circle L) y) :
    Real.log (hw.gradientSq u x.val) - f x.val =
      Real.log (hw.gradientSq u y.val) - f y.val := by
  rw [← hw.circleRicciCorrection_mk u hgen f hhol hf hp t hreg x,
    ← hw.circleRicciCorrection_mk u hgen f hhol hf hp t hreg y, h]

end

namespace CircleQuotientChart

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 1) → ℂ) ω X] {w : ↥(closedForms (m + 1) X)}
    [MulAction Circle X] [ContinuousSMul Circle X] {hw : IsPositiveForm w}
    {u : C^∞⟮𝓘(ℝ, Fin (m + 1) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 1) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)
    (f : C^∞⟮𝓘(ℝ, Fin (m + 1) → ℂ), X; ℝ⟯)
    (hhol : ∀ g : Circle,
      ContMDiff 𝓘(ℂ, Fin (m + 1) → ℂ) 𝓘(ℂ, Fin (m + 1) → ℂ) ω (fun x : X ↦ g • x))
    (hf : ∀ (g : Circle) (x : X), f (g • x) = f x)
    (hp : ∀ (g : Circle) (e : Chart (m + 1) X) z, z ∈ e.val.target →
      ∀ v r, pullbackPairing w (fun x : X ↦ g • x) e z v r = w.val e z ![v,r])
    (hreg : TauCeti.IsRegularValue 𝓘(ℝ, Fin (m + 1) → ℂ) 𝓘(ℝ) u t)

/-- The correction on a uniformizing chart is the pullback of the same
continuous function on the ordinary quotient. -/
theorem circleRicciCorrection_proj (z : Fin m → ℂ) :
    hw.circleRicciCorrection u hgen f hhol hf hp t hreg (C.proj z) = C.ricciCorrection f z :=
  hw.circleRicciCorrection_mk u hgen f hhol hf hp t hreg (C.σ z)

/-- Smoothness in the transverse coordinates includes points with isotropy. -/
theorem contDiffAt_circleRicciCorrection_proj {z : Fin m → ℂ} (hz : z ∈ C.U) :
    ContDiffAt ℝ ∞ (hw.circleRicciCorrection u hgen f hhol hf hp t hreg ∘ C.proj) z := by
  have he : hw.circleRicciCorrection u hgen f hhol hf hp t hreg ∘ C.proj = C.ricciCorrection f :=
    funext (C.circleRicciCorrection_proj f hhol hf hp hreg)
  rw [he]
  exact C.contDiffAt_ricciCorrection f hz

end CircleQuotientChart

end LeanGeometry.Kahler.IsPositiveForm
