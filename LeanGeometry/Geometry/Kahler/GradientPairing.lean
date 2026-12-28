module

public import LeanGeometry.Geometry.Kahler.ConeGradient
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Linarith

/-! # Mixed gradient pairings on the regular locus

The weak test equation uses dp(∇q) for two potentials associated to the
same metric. Chart compatibility, symmetry and the Cauchy–Schwarz bound
hold pointwise, including at critical points of either potential.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Complex Filter
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- The directional derivative dp(∇q), computed in the preferred chart. -/
@[expose] noncomputable def gradientPair (hw : IsPositiveForm w) (p q : FunR) (x : X) : ℝ :=
  let e : Chart n X := achart V x
  fderiv ℝ (p ∘ e.val.symm) (e.val x) (hw.chartGradient q e (e.val x))

theorem gradientPair_apply (hw : IsPositiveForm w) (p q : FunR) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) :
    hw.gradientPair p q (e.val.symm z) =
      fderiv ℝ (p ∘ e.val.symm) z (hw.chartGradient q e z) := by
  let r := achart V (e.val.symm z)
  have hx : e.val.symm z ∈ r.val.source := mem_chart_source _ _
  rw [← hw.chartGradient_pairing p e hz, w.property.2.2 e r z hz hx, map_smul,
    hw.chartGradient_change p e r hz hx, hw.chartGradient_change q e r hz hx,
    hw.chartGradient_pairing p r (r.val.map_source hx)]
  rfl

theorem gradientPair_continuous (hw : IsPositiveForm w) (p q : FunR) :
    Continuous (hw.gradientPair p q) := by
  rw [continuous_iff_continuousAt]
  intro x
  let e : Chart n X := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  have hd := ((smooth_in_chart p e hz).fderiv_right (m := ∞) (by simp)).clm_apply
    (hw.chartGradient_smooth q e hz)
  apply (hd.continuousAt.comp (e.val.continuousAt hx)).congr
  filter_upwards [e.val.open_source.eventually_mem hx] with y hy
  have h := hw.gradientPair_apply p q e (e.val.map_source hy)
  rw [e.val.left_inv hy] at h
  exact h.symm

omit [IsManifold 𝓘(ℂ, V) ω X] in
private theorem pair_symm (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (u v : V) :
    w.val e z ![u, I • v] = w.val e z ![v, I • u] := by
  obtain ⟨A, hA, ha⟩ := (w.property.2.1 e z hz).2.2
  rw [ha, ha, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, I_mul_im, I_mul_im, ← star_hermitian_pairing hA,
    Complex.star_def, conj_re]

theorem gradientPair_comm (hw : IsPositiveForm w) (p q : FunR) (x : X) :
    hw.gradientPair p q x = hw.gradientPair q p x := by
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  change fderiv ℝ (p ∘ e.val.symm) (e.val x) (hw.chartGradient q e (e.val x)) =
    fderiv ℝ (q ∘ e.val.symm) (e.val x) (hw.chartGradient p e (e.val x))
  rw [← hw.chartGradient_pairing p e hz, ← hw.chartGradient_pairing q e hz, pair_symm e hz]

theorem gradientPair_self (hw : IsPositiveForm w) (p : FunR) (x : X) :
    hw.gradientPair p p x = hw.gradientSq p x := by
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  exact (hw.chartGradient_pairing p e (e.val.map_source hx) _).symm

private theorem pair_linear (A : V [⋀^Fin 2]→L[ℝ] ℝ) (x u v : V) (a : ℝ) :
    A ![a • x + u, I • v] = a * A ![x, I • v] + A ![u, I • v] := by
  change A.curryLeft (a • x + u) ![I • v] = _
  rw [map_add, map_smul, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rfl

omit [IsManifold 𝓘(ℂ, V) ω X] in
/-- Cauchy–Schwarz on arbitrary real tangent vectors in a holomorphic chart. -/
theorem chartPairing_sq_le (hw : IsPositiveForm w) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (u v : V) :
    w.val e z ![u, I • v] ^ 2 ≤ w.val e z ![u, I • u] * w.val e z ![v, I • v] := by
  have hn (y : V) : 0 ≤ w.val e z ![y, I • y] := by
    by_cases hy : y = 0
    · rw [hy, (w.val e z).map_coord_zero (0 : Fin 2) rfl]
    exact (hw e z hz y hy).le
  have h (a : ℝ) : 0 ≤ w.val e z ![u, I • u] * (a * a) +
      (2 * w.val e z ![u, I • v]) * a + w.val e z ![v, I • v] := by
    have ht := hn (a • u + v)
    rw [pair_linear, pair_symm e hz u, pair_linear, pair_symm e hz v (a • u + v),
      pair_linear, pair_symm e hz v u] at ht
    linarith only [ht]
  have hd := discrim_le_zero h
  rw [discrim] at hd
  linarith only [hd]

/-- The mixed gradient term is bounded by the two energies. -/
theorem gradientPair_sq_le (hw : IsPositiveForm w) (p q : FunR) (x : X) :
    (hw.gradientPair p q x) ^ 2 ≤ hw.gradientSq p x * hw.gradientSq q x := by
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  change (fderiv ℝ (p ∘ e.val.symm) (e.val x) (hw.chartGradient q e (e.val x))) ^ 2 ≤ _
  rw [← hw.chartGradient_pairing p e hz]
  exact hw.chartPairing_sq_le e hz _ _

end LeanGeometry.Kahler.IsPositiveForm
