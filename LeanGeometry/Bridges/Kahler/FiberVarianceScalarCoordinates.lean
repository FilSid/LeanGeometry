module

public import LeanGeometry.Geometry.Kahler.PrimitiveFiberMetric
public import LeanGeometry.Geometry.Kahler.ScalarDifferential
public import LeanGeometry.Geometry.Kahler.FiberVarianceDerivative
import LeanGeometry.Bridges.Kahler.FiberVariancePullback

/-! # The pullback of the scalar differential and the volume curvature

The Ricci form of the full induced volume pulls back on each adapted
fiber. The scalar differential of a shrinker gives the mixed Ricci
column along any holomorphic coordinate map.
-/

public section

open KAWA Matrix Complex Filter
open scoped Manifold ContDiff ComplexConjugate

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))

namespace KAWA

variable {n d : ℕ} {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    [ChartedSpace V(n) X] [ChartedSpace V(d) Z]

/-- A pullback identity for real two-form evaluations gives the
conjugate-transpose formula for their coefficient matrices. -/
theorem metricMatrix_eq_of_pullback_eval (B : ↥(closedForms d Z)) (C : ↥(closedForms n X))
    (e : Chart d Z) (g : Chart n X) {z : V(d)} {y : V(n)} (hy : y ∈ g.val.target)
    (D : V(d) →L[ℂ] V(n))
    (h : ∀ u v : V(d), B.val e z ![u,v] = C.val g y ![D u,D v]) :
    let J := LinearMap.toMatrix' D.toLinearMap
    metricMatrix B e z = Jᴴ * metricMatrix C g y * J := by
  intro J
  have hJ (u : V(d)) : J *ᵥ u = D u := LinearMap.toMatrix'_mulVec D.toLinearMap u
  refine metricMatrix_eq_of_eval B e fun u v ↦ ?_
  rw [h, metricMatrix_eval C g hy, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec (star u) Jᴴ, ← star_mulVec, hJ, hJ]

/-- Rotating the second vector gives twice the real part of the matrix pairing. -/
theorem metricMatrix_eval_mul_I (C : ↥(closedForms n X)) (g : Chart n X)
    {z : V(n)} (hz : z ∈ g.val.target) (u v : V(n)) :
    C.val g z ![u, I • v] = 2 * (star u ⬝ᵥ (metricMatrix C g z *ᵥ v)).re := by
  rw [metricMatrix_eval C g hz, mulVec_smul, dotProduct_smul, smul_eq_mul, I_mul_im]

section Fiber

variable {m : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace V(m) Y]
    [IsManifold I(n) ω X] {f : X → Y} {y : Y} {P : V(n) ≃L[ℂ] (V(m) × V(d))}
    [ChartedSpace V(d) {p // f p = y}] [IsManifold I(d) ω {p // f p = y}]

/-- The matrix of the Ricci form of the induced density is the pullback
of the ambient Ricci matrix by the rectangular inclusion differential. -/
theorem metricMatrix_ricciVolume_inducedFiber (Ω : PositiveVolume n X)
    (A : Chart d {p // f p = y} → OpenPartialHomeomorph X V(n))
    (hA : ∀ e, IsFiberSlice f y P (A e) e.val)
    (e : Chart d {p // f p = y}) (g : Chart n X) {z : V(d)}
    (hz : z ∈ e.val.target) (hg : (e.val.symm z).val ∈ g.val.source) :
    let J := LinearMap.toMatrix'
      (fderiv ℂ (fun t ↦ g.val (e.val.symm t).val) z).toLinearMap
    metricMatrix (ricciVolume (inducedFiberVolume Ω A hA)) e z =
      Jᴴ * metricMatrix (ricciVolume Ω) g (g.val (e.val.symm z).val) * J :=
  metricMatrix_eq_of_pullback_eval (ricciVolume (inducedFiberVolume Ω A hA)) (ricciVolume Ω)
    e g (g.val.map_source hg) _ (ricciVolume_inducedFiber_apply Ω A hA e g hz hg)

end Fiber
end KAWA

namespace LeanGeometry.Kahler.IsKahlerRicciShrinker

variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X] [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {φ : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}

/-- The complex scalar of the shrinker is smooth in the real model. -/
theorem contMDiff_scalar (hs : IsKahlerRicciShrinker w φ a) :
    ContMDiff 𝓘(ℝ, V(n)) 𝓘(ℝ, ℝ) ∞ hs.positive.scalar := by
  intro x
  rw [contMDiffAt_iff_source, ModelWithCorners.range_eq_univ,
    contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt]
  let e := achart V(n) x
  exact (hs.scalar_differential e (e.val.map_source (mem_chart_source _ _))).1

/-- The antiholomorphic coefficient of the scalar score composed with
a holomorphic coordinate map is the pullback of the mixed Ricci column. -/
theorem barCoeffs_scalar_comp (hs : IsKahlerRicciShrinker w φ a) (g : Chart n X)
    {F : V(d) → V(n)} {z : V(d)} (hz : F z ∈ g.val.target)
    (hF : DifferentiableAt ℂ F z) (b : ℝ) :
    let J := LinearMap.toMatrix' (fderiv ℂ F z).toLinearMap
    let R := metricMatrix hs.positive.ricci g (F z)
    let Q := hs.positive.chartGradient φ g (F z)
    barCoeffs (fun t ↦ ((hs.positive.scalar (g.val.symm (F t)) - b : ℝ) : ℂ)) z =
      Jᴴ *ᵥ (R *ᵥ Q) := by
  intro J R Q
  let s (t : V(n)) := hs.positive.scalar (g.val.symm t) - b
  have hs₀ := ((hs.scalar_differential g hz).1).differentiableAt (by simp)
  have hsd : DifferentiableAt ℝ s (F z) := hs₀.sub (differentiableAt_const b)
  refine barCoeffs_eq_of_curvature_differential (metricMatrix_isHermitian _ g hz) J Q fun v ↦ ?_
  change fderiv ℝ (ofRealCLM ∘ s ∘ F) z v = _
  rw [fderiv_comp z ofRealCLM.differentiableAt (hsd.comp z (hF.restrictScalars ℝ)),
    ContinuousLinearMap.fderiv, fderiv_comp z hsd (hF.restrictScalars ℝ),
    hF.fderiv_restrictScalars ℝ]
  change ((fderiv ℝ s (F z) (fderiv ℂ F z v) : ℝ) : ℂ) = _
  have hJ : J *ᵥ v = fderiv ℂ F z v := LinearMap.toMatrix'_mulVec _ v
  have hsD : fderiv ℝ s (F z) = fderiv ℝ (hs.positive.scalar ∘ g.val.symm) (F z) := by
    change fderiv ℝ (fun t ↦ (hs.positive.scalar ∘ g.val.symm) t - b) (F z) = _
    rw [fderiv_fun_sub hs₀ (differentiableAt_const b), fderiv_const_apply, sub_zero]
  rw [hsD, (hs.scalar_differential g hz).2, metricMatrix_eval_mul_I _ g hz, hJ]

end LeanGeometry.Kahler.IsKahlerRicciShrinker
