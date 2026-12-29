module

public import LeanGeometry.Geometry.Kahler.HorizontalBackwardExtension
public import LeanGeometry.Geometry.Kahler.HorizontalParallelChange
public import LeanGeometry.Bridges.Kahler.HorizontalParallelLocal

/-! # Parallel extension in the image of a flat projection

On a simply connected Kähler manifold a holomorphic self-adjoint
projection of fixed rank, annihilated by curvature, has global parallel
fields extending each prescribed horizontal vector. The local fields
come from the radial parallel transport equation in a single chart.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Filter Set
open scoped Manifold ContDiff Topology Matrix.Norms.Elementwise

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

private theorem parallelAt_of_chart (hw : IsPositiveForm w) (e : Chart n X)
    {x : X} (he : x ∈ e.val.source) {W : E → E} (hW : ContDiffAt ℝ ∞ W (T (e.val x)))
    (hp : ∀ u, chartRealCovDeriv w e W (T (e.val x)) u = 0) :
    IsParallelAt w (fun y ↦ chartRealTransition e (achart V y) y (W (T (e.val y)))) x := by
  let Z := fun y ↦ chartRealTransition e (achart V y) y (W (T (e.val y)))
  intro q hq
  let F := (T) ∘ (q.val ∘ e.val.symm) ∘ S
  let G := (T) ∘ (e.val ∘ q.val.symm) ∘ S
  let Wq := fun z ↦ fderiv ℝ F (G z) (W (G z))
  have hz : S (T (q.val x)) ∈ q.val.target := by
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact q.val.map_source hq
  have ht : Tendsto (q.val.symm ∘ S) (𝓝 (T (q.val x))) (𝓝 x) := by
    have hh := (q.val.continuousAt_symm hz).tendsto.comp ((S).continuous.tendsto _)
    rwa [ContinuousLinearEquiv.symm_apply_apply, q.val.left_inv hq] at hh
  have h : chartRealField Z q =ᶠ[𝓝 (T (q.val x))] Wq := by
    filter_upwards [ht.eventually (e.val.open_source.eventually_mem he),
      ht.eventually (q.val.open_source.eventually_mem hq)] with z he' hq'
    let y := q.val.symm (S z)
    exact chartRealTransition_comp e (achart V y) q he' (mem_chart_source _ _) hq' _
  have hd := hw.chartRealCovDeriv_transition e q he hq hW hp
  refine ⟨hd.1.congr_of_eventuallyEq h, fun u ↦ ?_⟩
  change chartRealCovDeriv w q (chartRealField Z q) _ _ = 0
  rw [chartRealCovDeriv_apply, h.fderiv_eq, h.eq_of_nhds]
  exact hd.2 u

omit [IsManifold 𝓘(ℂ, V) ω X] in
private theorem preconnected_domain (e : Chart n X) {U : Set E}
    (hc : IsPreconnected U) (ht : ∀ z ∈ U, S z ∈ e.val.target) :
    IsPreconnected (e.val.source ∩ e.val ⁻¹' ((T) ⁻¹' U)) := by
  have he : e.val.source ∩ e.val ⁻¹' ((T) ⁻¹' U) = (e.val.symm ∘ S) '' U := by
    ext x
    constructor
    · rintro ⟨hx,hu⟩
      refine ⟨T (e.val x), hu, ?_⟩
      rw [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply, e.val.left_inv hx]
    · rintro ⟨y,hy,rfl⟩
      refine ⟨e.val.map_target (ht y hy), ?_⟩
      change T (e.val (e.val.symm (S y))) ∈ U
      rwa [e.val.right_inv (ht y hy), ContinuousLinearEquiv.apply_symm_apply]
  rw [he]
  exact hc.image _ (e.val.continuousOn_symm.comp (S).continuous.continuousOn ht)

/-- A prescribed horizontal vector has a global parallel extension
with values in the image of the same projection at every point. -/
theorem IsPositiveForm.exists_parallel_of_flat_projection [SimplyConnectedSpace X]
    (hw : IsPositiveForm w) (b : ↥(closedForms n X)) {d : ℕ}
    (hi : ∀ (e : Chart n X) z, z ∈ e.val.target →
      let P := (metricMatrix w e z)⁻¹ * metricMatrix b e z
      P ^ 2 = P ∧ P.trace = (d : ℂ))
    (hbar : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      wirtingerBar (fun y ↦ (metricMatrix w e y)⁻¹ * metricMatrix b e y) z v = 0)
    (hR : ∀ (e : Chart n X) x, S x ∈ e.val.target → ∀ u v p,
      chartRealCurvature w e x u v
        (T (((metricMatrix w e (S x))⁻¹ * metricMatrix b e (S x)) *ᵥ S p)) = 0)
    (x₀ : X) (v₀ : E) :
    let P := fun x ↦ let e := achart V x
      (metricMatrix w e (e.val x))⁻¹ * metricMatrix b e (e.val x)
    P x₀ *ᵥ S v₀ = S v₀ → ∃ W : X → E, W x₀ = v₀ ∧
      ∀ y, P y *ᵥ S (W y) = S (W y) ∧ IsParallelAt w W y := by
  intro P hv
  have hP (x) : P x ^ 2 = P x ∧ (P x).trace = (d : ℂ) :=
    hi (achart V x) _ ((achart V x).val.map_source (mem_chart_source _ _))
  refine hw.exists_global_parallel_of_local P (fun x ↦ (hP x).1) (fun x ↦ (hP x).2) ?_ x₀ v₀ hv
  intro x
  let e := achart V x
  have he : x ∈ e.val.source := mem_chart_source _ _
  have hy : S (T (e.val x)) ∈ e.val.target := by
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact e.val.map_source he
  obtain ⟨U,ho,hc,hx,ht,hw'⟩ :=
    hw.exists_local_parallel_of_wirtingerBar_eq_zero b e (hbar e) (hR e) hy
  refine ⟨e.val.source ∩ e.val ⁻¹' ((T) ⁻¹' U),
    e.val.isOpen_inter_preimage (ho.preimage (T).continuous), preconnected_domain e hc ht,
    ⟨he,hx⟩,?_⟩
  intro v hv
  obtain ⟨W,hW,hs,hW'⟩ := hw' v (by
    dsimp only
    rw [ContinuousLinearEquiv.symm_apply_apply]
    change T (P x *ᵥ S v) = v
    rw [hv, ContinuousLinearEquiv.apply_symm_apply])
  refine ⟨fun y ↦ chartRealTransition e (achart V y) y (W (T (e.val y))), ?_, ?_⟩
  · exact (chartRealTransition_self e he _).trans hW
  intro y hy
  have hu : T (e.val y) ∈ U := hy.2
  obtain ⟨hfix,hpar⟩ := hW' _ hu
  refine ⟨?_, parallelAt_of_chart hw e hy.1 (hs.contDiffAt (ho.mem_nhds hu)) hpar⟩
  have hh := hw.chartRealTransition_raised b e (achart V y) hy.1
    (mem_chart_source _ _) (W (T (e.val y)))
  dsimp only at hh hfix
  rw [ContinuousLinearEquiv.symm_apply_apply] at hfix
  rw [hfix] at hh
  apply (T).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact hh

end LeanGeometry.Kahler
