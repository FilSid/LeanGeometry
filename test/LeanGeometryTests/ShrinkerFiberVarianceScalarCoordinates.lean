module

import LeanGeometry.Bridges.Kahler.FiberVarianceScalarCoordinates
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler Matrix Complex
open scoped Manifold ContDiff ComplexConjugate

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))

section Matrix

variable {n d : ℕ} {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    [ChartedSpace V(n) X] [ChartedSpace V(d) Z]

example (B : ↥(closedForms d Z)) (C : ↥(closedForms n X))
    (e : Chart d Z) (g : Chart n X) {z : V(d)} {y : V(n)} (hy : y ∈ g.val.target)
    (D : V(d) →L[ℂ] V(n))
    (h : ∀ u v : V(d), B.val e z ![u,v] = C.val g y ![D u,D v]) :
    let J := LinearMap.toMatrix' D.toLinearMap
    metricMatrix B e z = Jᴴ * metricMatrix C g y * J :=
  metricMatrix_eq_of_pullback_eval B C e g hy D h

example (C : ↥(closedForms n X)) (g : Chart n X)
    {z : V(n)} (hz : z ∈ g.val.target) (u v : V(n)) :
    C.val g z ![u, I • v] = 2 * (star u ⬝ᵥ (metricMatrix C g z *ᵥ v)).re :=
  metricMatrix_eval_mul_I C g hz u v

end Matrix

section Fiber

variable {n m d : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace V(n) X] [ChartedSpace V(m) Y] [IsManifold I(n) ω X]
  {f : X → Y} {y : Y} {P : V(n) ≃L[ℂ] (V(m) × V(d))}
  [ChartedSpace V(d) {p // f p = y}] [IsManifold I(d) ω {p // f p = y}]

example (Ω : PositiveVolume n X)
    (A : Chart d {p // f p = y} → OpenPartialHomeomorph X V(n))
    (hA : ∀ e, IsFiberSlice f y P (A e) e.val)
    (e : Chart d {p // f p = y}) (g : Chart n X) {z : V(d)}
    (hz : z ∈ e.val.target) (hg : (e.val.symm z).val ∈ g.val.source) :
    let J := LinearMap.toMatrix'
      (fderiv ℂ (fun t ↦ g.val (e.val.symm t).val) z).toLinearMap
    metricMatrix (ricciVolume (inducedFiberVolume Ω A hA)) e z =
      Jᴴ * metricMatrix (ricciVolume Ω) g (g.val (e.val.symm z).val) * J :=
  metricMatrix_ricciVolume_inducedFiber Ω A hA e g hz hg

end Fiber

section Shrinker

variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X] [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {φ : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}

example (hs : IsKahlerRicciShrinker w φ a) :
    ContMDiff 𝓘(ℝ, V(n)) 𝓘(ℝ, ℝ) ∞ hs.positive.scalar :=
  hs.contMDiff_scalar

example (hs : IsKahlerRicciShrinker w φ a) (g : Chart n X)
    {F : V(d) → V(n)} {z : V(d)} (hz : F z ∈ g.val.target)
    (hF : DifferentiableAt ℂ F z) (b : ℝ) :
    let J := LinearMap.toMatrix' (fderiv ℂ F z).toLinearMap
    let R := metricMatrix hs.positive.ricci g (F z)
    let Q := hs.positive.chartGradient φ g (F z)
    barCoeffs (fun t ↦ ((hs.positive.scalar (g.val.symm (F t)) - b : ℝ) : ℂ)) z =
      Jᴴ *ᵥ (R *ᵥ Q) :=
  hs.barCoeffs_scalar_comp g hz hF b

end Shrinker

assert_no_sorry KAWA.metricMatrix_eq_of_pullback_eval
assert_no_sorry KAWA.metricMatrix_eval_mul_I
assert_no_sorry KAWA.metricMatrix_ricciVolume_inducedFiber
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.contMDiff_scalar
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.barCoeffs_scalar_comp
