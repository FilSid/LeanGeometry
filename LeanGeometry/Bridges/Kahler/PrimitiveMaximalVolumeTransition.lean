module

public import LeanGeometry.Bridges.Kahler.PrimitiveMaximalVolume

/-! # Euclidean coordinate changes for maximal charts -/

public section
namespace LeanGeometry.Kahler

open KAWA Set Function IsManifold
open scoped Manifold ContDiff Topology
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold I(n) ω X] {z u : OpenPartialHomeomorph X V(n)}

/-- A maximal complex chart expressed in the real Euclidean model. -/
@[expose] noncomputable def maximalEuclideanChart (z : OpenPartialHomeomorph X V(n)) :
    OpenPartialHomeomorph X E(n) := z.transHomeomorph (euclideanModelEquiv n).toHomeomorph

/-- A transition between maximal charts is real differentiable on its open
source, with Jacobian density equal to the volume coefficient ratio. -/
theorem maximalEuclideanChart_transition (Ω : PositiveVolume n X)
    (hz : z ∈ maximalAtlas I(n) ω X) (hu : u ∈ maximalAtlas I(n) ω X)
    {q : E(n)} (hq : q ∈ ((maximalEuclideanChart z).symm.trans (maximalEuclideanChart u)).source) :
    let a := maximalEuclideanChart z
    let b := maximalEuclideanChart u
    let F := b ∘ a.symm
    DifferentiableAt ℝ F q ∧
      Ω.atlasDensity z (a.symm q) =
        (fderiv ℝ F q).det * Ω.atlasDensity u (a.symm q) := by
  let a := maximalEuclideanChart z
  let b := maximalEuclideanChart u
  let E := euclideanModelEquiv n
  have hq' : q ∈ a.target ∧ a.symm q ∈ b.source := hq
  have hx : a.symm q ∈ z.source := a.map_target hq'.1
  have hx' : a.symm q ∈ u.source := hq'.2
  have he : E (z (a.symm q)) = q := a.right_inv hq'.1
  have hd := (analytic_maximal_transition hz hu hx hx').differentiableAt (by simp)
  have hd' := hd.restrictScalars ℝ
  have hd'' : DifferentiableAt ℝ (u ∘ z.symm) (E.symm (E (z (a.symm q)))) := by
    simpa only [E.symm_apply_apply] using hd'
  have hc : DifferentiableAt ℝ ((u ∘ z.symm) ∘ E.symm) (E (z (a.symm q))) :=
    DifferentiableAt.comp (f := E.symm) (g := u ∘ z.symm) _ hd'' E.symm.differentiableAt
  have hF : DifferentiableAt ℝ (fun t : E(n) ↦ E (u (z.symm (E.symm t)))) (E (z (a.symm q))) :=
    E.differentiableAt.comp _ hc
  rw [he] at hF
  constructor
  · exact hF
  · have hc := Ω.atlasDensity_change_euclidean hz hu hx hx'
    rw [he] at hc
    exact hc

end LeanGeometry.Kahler
