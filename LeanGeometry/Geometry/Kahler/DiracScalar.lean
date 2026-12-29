module

public import LeanGeometry.Geometry.Kahler.DiracOperator
public import LeanGeometry.Geometry.Kahler.DiracPairing

/-! # The scalar component of a smooth polyvector

The projection onto exterior degree zero is the Hermitian pairing with the
unit section. It is a global smooth complex function.
-/

public section
namespace LeanGeometry.Kahler.PolySection
open KAWA Matrix Exterior Filter IsManifold
open scoped ContDiff Manifold Topology

noncomputable section

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)} {hw : IsPositiveForm w} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}

local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯
local notation "FunC" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℂ), ℂ⟯

private theorem pair_vacuum_chart (u : PolySection hw f) (e : Chart n X) {z : V}
    (hz : z ∈ e.val.target) :
    (vacuum hw f).pair u (e.val.symm z) = u.coeff e z ∅ := by
  have he (A : M n) : (lift A).col ∅ = Pi.single ∅ 1 := by
    funext I
    rw [Matrix.col_apply, lift_apply_empty, Pi.single_apply]
  rw [← pair_conj, pair_chart _ _ e hz, vacuum_coeff hw f e hz, mulVec_single_one,
    he, dotProduct_single, mul_one, Pi.star_apply, star_star]

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

/-- Projection onto the scalar component in exterior degree zero. -/
def scalar (u : PolySection hw f) : FunC where
  val := (vacuum hw f).pair u
  property := by
    let : IsManifold 𝓘(ℝ, V) ∞ X := real_smooth_manifold
    intro x
    let e : Chart n X := achart V x
    have hx : x ∈ e.val.source := mem_chart_source _ _
    have he := subset_maximalAtlas (I := 𝓘(ℝ, V)) (n := ∞) e.property
    have hd := contMDiffAt_iff_contDiffAt.mpr
      (contDiffAt_pi.mp (u.smooth e (e.val.map_source hx)) ∅)
    apply (hd.comp x (contMDiffAt_of_mem_maximalAtlas he hx)).congr_of_eventuallyEq
    filter_upwards [e.val.open_source.eventually_mem hx] with y hy
    have hy' := pair_vacuum_chart u e (e.val.map_source hy)
    rw [e.val.left_inv hy] at hy'
    exact hy'

theorem scalar_apply (u : PolySection hw f) (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    u.scalar (e.val.symm z) = u.coeff e z ∅ := pair_vacuum_chart u e hz

theorem pair_vacuum_left (u : PolySection hw f) (x : X) :
    (vacuum hw f).pair u x = u.scalar x := by rfl

theorem pair_vacuum_right (u : PolySection hw f) (x : X) :
    u.pair (vacuum hw f) x = star (u.scalar x) :=
  (pair_conj _ _ x).symm

theorem scalar_vacuum (hw : IsPositiveForm w) (f : FunR) (x : X) :
    (vacuum hw f).scalar x = 1 := by
  let e : Chart n X := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have h := scalar_apply (vacuum hw f) e (e.val.map_source hx)
  rwa [e.val.left_inv hx, vacuum_coeff hw f e (e.val.map_source hx), Pi.single_eq_same] at h

theorem scalar_eq_zero_of_mem_grade_one {u : PolySection hw f} (hu : u ∈ grade hw f 1)
    (x : X) : u.scalar x = 0 := by
  let e : Chart n X := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have h := scalar_apply u e (e.val.map_source hx)
  rw [e.val.left_inv hx] at h
  exact h.trans (hu e _ (e.val.map_source hx) ∅ (by simp))

end
end LeanGeometry.Kahler.PolySection
