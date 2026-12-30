module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleRicciCorrection
import LeanGeometry.Bridges.Kahler.ShrinkerSolitonCircle
import Mathlib.Util.AssertNoSorry

open KAWA MulAction Complex LeanGeometry.Kahler
open scoped Manifold ContDiff

section
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    [MulAction Circle X] [ContinuousSMul Circle X]

variable (hw : IsPositiveForm w) (u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯)
    (hgen : ∀ (x : X) (e : Chart n X), x ∈ e.val.source →
      HasDerivAt (fun r ↦ e.val (Circle.exp r • x)) (I • hw.chartGradient u e (e.val x)) 0)
    (f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯)
    (hhol : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω (fun x : X ↦ g • x))
    (hf : ∀ (g : Circle) (x : X), f (g • x) = f x)
    (hp : ∀ (g : Circle) (e : Chart n X) z, z ∈ e.val.target →
      ∀ v r, pullbackPairing w (fun x : X ↦ g • x) e z v r = w.val e z ![v,r])
    (t : ℝ) (hreg : TauCeti.IsRegularValue 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ) u t)

local notation "L" => (hw.circleLevel u hgen t)
local notation "Q" => (orbitRel.Quotient Circle L)

example (g : Circle) (x : X) (e q : Chart n X)
    (he : x ∈ e.val.source) (hq : g • x ∈ q.val.source) :
    fderiv ℂ (q.val ∘ (fun z : X ↦ g • z) ∘ e.val.symm) (e.val x)
      (hw.chartGradient u e (e.val x)) = hw.chartGradient u q (q.val (g • x)) :=
  hw.gradient_smul u hhol hgen g x e q he hq

example (g : Circle) (x : X) : hw.gradientSq u (g • x) = hw.gradientSq u x :=
  hw.gradientSq_circle_smul u hgen hhol hp g x

example : Continuous (hw.circleRicciCorrection u hgen f hhol hf hp t hreg : C(Q, ℝ)) :=
  (hw.circleRicciCorrection u hgen f hhol hf hp t hreg).continuous

example (x : L) :
    hw.circleRicciCorrection u hgen f hhol hf hp t hreg (Quotient.mk (orbitRel Circle L) x) =
      Real.log (hw.gradientSq u x.val) - f x.val :=
  hw.circleRicciCorrection_mk u hgen f hhol hf hp t hreg x

example {x y : L} (h : Quotient.mk (orbitRel Circle L) x = Quotient.mk (orbitRel Circle L) y) :
    Real.log (hw.gradientSq u x.val) - f x.val =
      Real.log (hw.gradientSq u y.val) - f y.val :=
  hw.ricciCorrection_eq_of_orbit_eq u hgen f hhol hf hp t hreg h

end

section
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

example (z : Fin m → ℂ) :
    hw.circleRicciCorrection u hgen f hhol hf hp t hreg (C.proj z) = C.ricciCorrection f z :=
  C.circleRicciCorrection_proj f hhol hf hp hreg z

example {z : Fin m → ℂ} (hz : z ∈ C.U) :
    ContDiffAt ℝ ∞ (hw.circleRicciCorrection u hgen f hhol hf hp t hreg ∘ C.proj) z :=
  C.contDiffAt_circleRicciCorrection_proj f hhol hf hp hreg hz

end

-- Apply the descent and the finite quotient chart construction to the
-- actual regular levels supplied by the soliton circle.
variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 1) → ℂ) ω X] {w : ↥(closedForms (m + 1) X)}
    [T3Space X] [ConnectedSpace X] [NoncompactSpace X]
    {f : C^∞⟮𝓘(ℝ, Fin (m + 1) → ℂ), X; ℝ⟯} {a : ℝ}
local notation "W" => (Fin (m + 1) → ℂ)

example (hs : IsKahlerRicciShrinker w f a) :
    ∃ (_ : MulAction Circle X) (_ : ContinuousSMul Circle X) (u : C^∞⟮𝓘(ℝ, W), X; ℝ⟯)
        (hgen : ∀ (x : X) (q : Chart (m + 1) X), x ∈ q.val.source →
          HasDerivAt (fun t ↦ q.val (Circle.exp t • x))
            (I • hs.positive.chartGradient u q (q.val x)) 0),
    ∃ δ > 0, ∀ t ∈ Set.Ioo 0 δ, TauCeti.IsRegularValue 𝓘(ℝ, W) 𝓘(ℝ) u t ∧
      ∃ F : C(orbitRel.Quotient Circle (hs.positive.circleLevel u hgen t), ℝ),
        ∀ x : hs.positive.circleLevel u hgen t,
          F (Quotient.mk (orbitRel Circle _) x) =
            Real.log (hs.positive.gradientSq u x.val) - f x.val ∧
          ∃ D : hs.positive.CircleQuotientChart u hgen t x, ∀ z ∈ D.U,
            F (D.proj z) = D.ricciCorrection f z ∧ ContDiffAt ℝ ∞ (F ∘ D.proj) z := by
  obtain ⟨A, hc, u, hgen, hfaith, hhol, hf, hp, _, _, _, _, _, _, δ, hδ, hreg⟩ :=
    hs.exists_regular_hamiltonian_circle
  refine ⟨A, hc, u, hgen, δ, hδ, fun t ht ↦ ?_⟩
  have hr := (hreg t ht).1
  refine ⟨hr, hs.positive.circleRicciCorrection u hgen f hhol hf hp t hr, fun x ↦ ?_⟩
  obtain ⟨D⟩ := hs.positive.nonempty_circleQuotientChart u hgen hhol t hr x
  exact ⟨hs.positive.circleRicciCorrection_mk u hgen f hhol hf hp t hr x, D,
    fun z hz ↦ ⟨D.circleRicciCorrection_proj f hhol hf hp hr z,
      D.contDiffAt_circleRicciCorrection_proj f hhol hf hp hr hz⟩⟩

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.gradient_smul
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.gradientSq_circle_smul
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.circleRicciCorrection
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.circleRicciCorrection_mk
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.ricciCorrection_eq_of_orbit_eq
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.circleRicciCorrection_proj
assert_no_sorry
  LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.contDiffAt_circleRicciCorrection_proj
