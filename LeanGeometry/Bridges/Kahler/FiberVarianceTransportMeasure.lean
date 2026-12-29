module

public import LeanGeometry.Geometry.Kahler.PrimitiveFiberMetric

/-! # Scaling the full density before inducing the fiber volume -/

public section
namespace KAWA

open Set
open scoped ContDiff Manifold

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))

variable {n m d : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace V(n) X] [ChartedSpace V(m) Y] [IsManifold I(n) ω X]
    {f : X → Y} {y : Y} {P : V(n) ≃L[ℂ] (V(m) × V(d))}
    [ChartedSpace V(d) {p // f p = y}] [IsManifold I(d) ω {p // f p = y}]

/-- Multiplying the ambient density by a smooth exponential multiplies
the induced fiber volume by the restricted exponential. -/
theorem inducedFiberVolume_scaleVolume (Ω : PositiveVolume n X)
    (A : Chart d {p // f p = y} → OpenPartialHomeomorph X V(n))
    (hA : ∀ e, IsFiberSlice f y P (A e) e.val) (p : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯) :
    inducedFiberVolume (scaleVolume Ω p) A hA =
      scaleVolume (inducedFiberVolume Ω A hA) (fiberPotential A hA p) := by
  apply volume_ext
  intro e z hz
  rw [inducedFiberVolume_density _ A hA e hz]
  change (scaleVolume Ω p).atlasDensity (A e) (e.val.symm z).val =
    Real.exp (fiberPotential A hA p (e.val.symm z)) * (inducedFiberVolume Ω A hA).density e z
  rw [inducedFiberVolume_density Ω A hA e hz, fiberPotential_apply]
  let x := (e.val.symm z).val
  let g := achart V(n) x
  have hg : x ∈ g.val.source := mem_chart_source _ _
  change Complex.normSq (canonicalTransition (A e) g.val x) *
    (Real.exp (p (g.val.symm (g.val x))) * Ω.density g (g.val x)) =
      Real.exp (p x) * (Complex.normSq (canonicalTransition (A e) g.val x) * Ω.density g (g.val x))
  rw [g.val.left_inv hg, mul_left_comm]

end KAWA
