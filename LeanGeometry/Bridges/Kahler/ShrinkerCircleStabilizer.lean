module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleReduction
public import LeanGeometry.Topology.CircleStabilizer

/-! # Stabilizers on regular Hamiltonian levels

For the circle reduction in Sun–Zhang §3, the generator cannot vanish
on a regular level. Each stabilizer is finite cyclic, with a uniform
order bound on a compact level. No freeness or effectiveness is assumed.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Set MulAction
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯)
local notation "V" => (Fin n → ℂ)

/-- On a regular level the gradient is nonzero in every chart through the point. -/
theorem chartGradient_ne_zero_of_regular (t : ℝ)
    (hreg : TauCeti.IsRegularValue 𝓘(ℝ, V) 𝓘(ℝ, ℝ) f t)
    (x : X) (hx : f x = t) (e : Chart n X) (he : x ∈ e.val.source) :
    hw.chartGradient f e (e.val x) ≠ 0 := by
  intro hzero
  let q := achart V x
  have hq : x ∈ q.val.source := mem_chart_source _ _
  have h := hw.chartGradient_change f e q (e.val.map_source he) (by rwa [e.val.left_inv he])
  rw [hzero, map_zero, e.val.left_inv he] at h
  have hs : Function.Surjective (fderiv ℝ (f ∘ q.val.symm) (q.val x)) :=
    (hreg.isRegularPoint hx).surjective_fderiv_comp_extChartAt_symm
  obtain ⟨v,hv⟩ := hs 1
  rw [← hw.chartGradient_pairing f q (q.val.map_source hq), ← h,
    (w.val q (q.val x)).map_coord_zero (0 : Fin 2) rfl] at hv
  exact zero_ne_one hv

variable [T2Space X] [MulAction Circle X] [ContinuousSMul Circle X]
    (hgen : ∀ (y : X) (e : Chart n X), y ∈ e.val.source →
      HasDerivAt (fun t ↦ e.val (Circle.exp t • y)) (Complex.I • hw.chartGradient f e (e.val y)) 0)
    (t : ℝ) (hreg : TauCeti.IsRegularValue 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) f t)

include hgen hreg

omit [T2Space X] [ContinuousSMul Circle X] in
private theorem exists_smul_ne_of_regular (x : X) (hx : f x = t) :
    ∃ a : Circle, a • x ≠ x := by
  by_contra! h
  let e := achart V x
  have he : x ∈ e.val.source := mem_chart_source _ _
  have hd := hgen x e he
  simp only [h] at hd
  have hz := hd.unique (hasDerivAt_const 0 (e.val x))
  exact (smul_ne_zero Complex.I_ne_zero (hw.chartGradient_ne_zero_of_regular f t hreg x hx e he)) hz

/-- Every point of a regular level has finite cyclic stabilizer, including
on a noncompact level. -/
theorem finite_isCyclic_stabilizer_of_regular (x : X) (hx : f x = t) :
    Finite (stabilizer Circle x) ∧ IsCyclic (stabilizer Circle x) := by
  obtain ⟨_,h⟩ := exists_bound_stabilizer_circle_of_no_fixedPoint (isCompact_singleton (x := x))
    (fun y hy ↦ hw.exists_smul_ne_of_regular f hgen t hreg y (mem_singleton_iff.mp hy ▸ hx))
  exact ⟨(h x rfl).1, (h x rfl).2.1⟩

/-- Finiteness for use as an instance in a slice construction. -/
theorem finite_stabilizer_of_regular (x : X) (hx : f x = t) : Finite (stabilizer Circle x) :=
  (hw.finite_isCyclic_stabilizer_of_regular f hgen t hreg x hx).1

/-- On a compact regular level the induced action has finite cyclic
stabilizers of uniformly bounded order. -/
theorem exists_bound_stabilizer_circleLevel (hc : IsCompact {x | f x = t}) :
    ∃ N : ℕ, ∀ x : hw.circleLevel f hgen t, Finite (stabilizer Circle x) ∧
      IsCyclic (stabilizer Circle x) ∧ Nat.card (stabilizer Circle x) ≤ N := by
  obtain ⟨N,h⟩ := exists_bound_stabilizer_circle_of_no_fixedPoint hc
    (hw.exists_smul_ne_of_regular f hgen t hreg)
  refine ⟨N, fun x ↦ ?_⟩
  rw [SubMulAction.stabilizer_of_subMul]
  exact h x x.property

end LeanGeometry.Kahler.IsPositiveForm
