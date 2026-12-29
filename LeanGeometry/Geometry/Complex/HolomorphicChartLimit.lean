module

public import LeanGeometry.Geometry.Complex.HolomorphicLimit
public import LeanGeometry.Geometry.Complex.ClosedForms

/-! # Holomorphic convergence in charts

A jointly convergent family eventually takes a neighborhood of a fixed
point into the chosen target chart. This allows the holomorphic limit
and the convergence of the differentials to use those same two charts.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Set Filter
open scoped ContDiff Topology

variable {n m : ℕ} {X Y ι : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [TopologicalSpace Y] [ChartedSpace (Fin m → ℂ) Y]

/-- The chart expression of the limit is holomorphic and its complex
derivative is the limit of the coordinate derivatives in every direction. -/
theorem holomorphic_chart_limit {l : Filter ι} [l.NeBot] {F : ι → X → Y} {R : X → Y}
    (hc : Continuous R)
    (ht : ∀ x, Tendsto (fun a : ι × X ↦ F a.1 a.2) (l ×ˢ 𝓝 x) (𝓝 (R x)))
    (e : Chart n X) (q : Chart m Y)
    (hd : ∀ᶠ i in l, ∀ y ∈ e.val.target, F i (e.val.symm y) ∈ q.val.source →
      DifferentiableAt ℂ (q.val ∘ F i ∘ e.val.symm) y)
    {z} (hz : z ∈ e.val.target) (hq : R (e.val.symm z) ∈ q.val.source) :
    ContDiffAt ℂ ω (q.val ∘ R ∘ e.val.symm) z ∧
    ∀ v, Tendsto (fun i ↦ fderiv ℂ (q.val ∘ F i ∘ e.val.symm) z v) l
      (𝓝 (fderiv ℂ (q.val ∘ R ∘ e.val.symm) z v)) := by
  have hx (y) (hy : y ∈ e.val.target) :
      Tendsto (fun a : ι × (Fin n → ℂ) ↦ F a.1 (e.val.symm a.2)) (l ×ˢ 𝓝 y)
        (𝓝 (R (e.val.symm y))) :=
    (ht _).comp (tendsto_fst.prodMk ((e.val.continuousAt_symm hy).tendsto.comp tendsto_snd))
  obtain ⟨A,hA,B,hB,h⟩ := tendsto_prod_iff.mp (hx z hz) _ (q.val.open_source.mem_nhds hq)
  have hr := ((hc.continuousAt.comp (e.val.continuousAt_symm hz)).eventually
    (q.val.open_source.eventually_mem hq))
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp (inter_mem (inter_mem hB
    (e.val.open_target.mem_nhds hz)) hr)
  refine contDiffAt_and_tendsto_fderiv_apply_of_tendsto_prod
    (F := fun i ↦ q.val ∘ F i ∘ e.val.symm) (f := q.val ∘ R ∘ e.val.symm) ho ?_ ?_ hu
  · intro y hy
    exact (q.val.continuousAt (hU hy).2).tendsto.comp (hx y (hU hy).1.2)
  filter_upwards [hd,hA] with i hi ha y hy
  exact hi y (hU hy).1.2 (h i y ha (hU hy).1.1)

end LeanGeometry.Kahler
