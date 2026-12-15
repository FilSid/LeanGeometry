module

public import LeanGeometry.Ilmanen1995.LocalC1HalfGraph
public import LeanGeometry.Ilmanen1995.WeakShrinkerChart
public import LeanGeometry.Ilmanen1995.IntegerDensityNeighborhoods
import Mathlib.Tactic.Positivity

/-! # The dense open graph locus of an integral weak shrinker -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {W : Measure (SurfaceVarifoldPoint E)} {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E}
    {U : Set E} {p : E →L[ℝ] Plane} {V : Set Plane} {G : Plane → E} {m : ℝ}

/-- A whole-support graph near the center, with its positive integer
weight, half-Hölder derivative, weak vector equation, and exact marked
and unmarked area formulas. The point is required to lie on the patch. -/
@[expose] public def HasWeakShrinkerGraphAt (W : Measure (SurfaceVarifoldPoint E))
    (θ : E → ℝ) (x : E) : Prop :=
  ∃ (U : Set E) (p : E →L[ℝ] Plane) (V : Set Plane) (G : Plane → E) (K : ℝ) (n : ℕ)
    (h : IsProjectedSurfaceChart (surfaceVarifoldMass W).support U p V G),
    x ∈ (surfaceVarifoldMass W).support ∩ U ∧
    0 < n ∧ θ x = n ∧ (∀ z ∈ V, θ (G z) = θ x) ∧ 0 ≤ K ∧
    (∀ a ∈ V, ∀ b ∈ V, ‖fderiv ℝ G b - fderiv ℝ G a‖ ≤ K * Real.sqrt ‖b-a‖) ∧
    IsWeakShrinkerChartOn V G ∧
    (surfaceVarifoldMass W).restrict U = ENNReal.ofReal (θ x) •
      ((volume.withDensity (coareaAreaDensity G V)).restrict V).map G ∧
    W.restrict (Prod.fst ⁻¹' U) = ENNReal.ofReal (θ x) •
      ((volume.withDensity (coareaAreaDensity G V)).comap (Subtype.val : V → Plane)).map
        h.marked

variable {x : E}

/-- A local graph with its actual multiplicity
at every relative minimum of the density on the support. -/
public theorem IsWeakStaticSurfaceShrinker.exists_weak_graph_of_local_min
    (hw : IsWeakStaticSurfaceShrinker W) (hg : HasSurfaceTangentGraph W A θ τ)
    (hθ : HasIntegralPlaneTangents W θ)
    (hx : x ∈ (surfaceVarifoldMass W).support)
    (hmin : ∀ᶠ y in 𝓝 x, y ∈ (surfaceVarifoldMass W).support → θ x ≤ θ y) :
    HasWeakShrinkerGraphAt W θ x := by
  let : W.Regular := hg.1
  obtain ⟨L,U,r,K,F,_,hk,hU,h,hf,_,hc,hK,_⟩ := hw.exists_c1_half_graph_of_local_min hθ hx hmin
  let e : Plane ≃L[ℝ] L := ContinuousLinearEquiv.ofFinrankEq
    (by simp [Module.finrank_prod,h.1])
  obtain ⟨hj,hjK⟩ := h.projected_chart hf e hk hK
  obtain ⟨n,hn,he⟩ := (hθ x hx).1
  have hm : ∀ z ∈ e ⁻¹' Metric.ball (L.orthogonalProjectionOnto x) r, θ ((F ∘ e) z) = θ x :=
    fun z hz ↦ (hc _ hz).1
  exact ⟨U,_,_,_,_,n,hj,⟨hx,hU⟩,hn,he,hm,by positivity,hjK,
    hw.weak_shrinker_chart hg hj hm (by rw [he]; positivity),
    hg.restrict_projected_chart hj hm,hg.restrict_marked_chart hj hm⟩

/-- At each such point the strong tangent exists and is unique. Spatial
and marked tangents converge along all positive scales tending to zero. -/
public theorem HasWeakShrinkerGraphAt.unique_tangent [IsFiniteMeasureOnCompacts W]
    (hx : HasWeakShrinkerGraphAt W θ x)
    (hw : IsWeakStaticSurfaceShrinker W) (hθ : HasIntegralPlaneTangents W θ) :
    ∃ P : SurfacePlane E,
      (∀ Q, HasStrongSurfaceTangent (surfaceVarifoldMass W).support x Q ↔ Q = P) ∧
      VagueMeasureTendsto (fun r ↦ parabolicAreaRescale x r (surfaceVarifoldMass W))
        (𝓝[>] 0) (ENNReal.ofReal (θ x) • P.area) ∧
      VagueMeasureTendsto (fun r ↦ parabolicSurfaceVarifoldRescale x r W)
        (𝓝[>] 0) (ENNReal.ofReal (θ x) • P.markedArea) := by
  obtain ⟨U,p,V,G,_,n,h,hx,hn,he,_⟩ := hx
  obtain ⟨hz,hz'⟩ := h.regular.1 x hx
  let P := chartSurfacePlane G (p x) (h.regular.2.2 _ hz).2.2.2
  have ht : HasStrongSurfaceTangent (surfaceVarifoldMass W).support x P :=
    (congrArg (fun z ↦ HasStrongSurfaceTangent (surfaceVarifoldMass W).support z P) hz').mp
      (h.strong_tangent hz)
  have hp : 0 < θ x := by rw [he]; positivity
  have hd := (hθ x hx.1).2.1
  refine ⟨P,fun Q ↦ ⟨fun hQ ↦ hQ.unique_of_weakStaticShrinker hw hp hd ht,
    fun e ↦ e.symm ▸ ht⟩,ht.vague_tendsto_area_of_weakStaticShrinker hw hp hd,?_⟩
  rw [SurfacePlane.markedArea,← Measure.map_smul]
  · exact ht.vague_tendsto_plane_of_weakStaticShrinker hw hp hd
  · exact (measurable_id.prodMk measurable_const).aemeasurable

omit [BorelSpace E] in
/-- On a graph patch the density is relatively locally constant. -/
public theorem HasWeakShrinkerGraphAt.eventually_eq (hx : HasWeakShrinkerGraphAt W θ x) :
    ∀ᶠ y in 𝓝 x, y ∈ (surfaceVarifoldMass W).support → θ y = θ x := by
  obtain ⟨U,p,V,G,_,_,h,hx,_,_,hm,_⟩ := hx
  filter_upwards [h.1.mem_nhds hx.2] with y hy
  intro hys
  obtain ⟨hz,he⟩ := h.regular.1 y ⟨hys,hy⟩
  exact he ▸ hm _ hz

/-- The locus of the constant-weight graphs is relatively open and
dense. It contains all density-one points. Its exact criterion on the
support is relative minimality of the actual ball density. -/
public theorem IsWeakStaticSurfaceShrinker.dense_weak_graphs
    (hw : IsWeakStaticSurfaceShrinker W) (hg : HasSurfaceTangentGraph W A θ τ)
    (hθ : HasIntegralPlaneTangents W θ) :
    ∃ O : Set E, IsOpen O ∧
      (surfaceVarifoldMass W).support ⊆ closure ((surfaceVarifoldMass W).support ∩ O) ∧
      ∀ x ∈ (surfaceVarifoldMass W).support, (θ x = 1 → x ∈ O) ∧
        (x ∈ O ↔ ∀ᶠ y in 𝓝 x, y ∈ (surfaceVarifoldMass W).support → θ x ≤ θ y) ∧
        (x ∈ O ↔ HasWeakShrinkerGraphAt W θ x) := by
  let : W.Regular := hg.1
  let B := (surfaceVarifoldMass W).support
  let O := ⋃ m : ℝ, interior {y | y ∈ B → θ y = m}
  have he (x : E) (hx : x ∈ B) :
      x ∈ O ↔ ∀ᶠ y in 𝓝 x, y ∈ B → θ y = θ x := by
    constructor
    · intro hx'
      obtain ⟨m,hm⟩ := mem_iUnion.mp hx'
      have hh : ∀ᶠ y in 𝓝 x, y ∈ B → θ y = m := mem_interior_iff_mem_nhds.mp hm
      rw [hh.self_of_nhds hx]
      exact hh
    · exact fun hh ↦ mem_iUnion.mpr ⟨θ x,mem_interior_iff_mem_nhds.mpr hh⟩
  have ⟨_,_,_,_,_,_,_,_,_,_,hball,_⟩ := hg
  have hu := hw.upperSemicontinuous_density (θ := θ) (fun y ↦ (hball y).2.2)
  refine ⟨O,isOpen_iUnion (fun _ ↦ isOpen_interior),?_,?_⟩
  · intro y hy
    rw [Metric.mem_closure_iff]
    intro r hr
    obtain ⟨z,hz,hz'⟩ := hθ.exists_locally_constant_density hu hy hr
    exact ⟨z,⟨hz.2,(he z hz.2).mpr hz'⟩,by rw [dist_comm]; exact hz.1⟩
  · intro y hy
    have hle (h : y ∈ O) : ∀ᶠ z in 𝓝 y, z ∈ B → θ y ≤ θ z :=
      ((he y hy).mp h).mono fun _ hh hz ↦ (hh hz).ge
    refine ⟨fun hy' ↦ (he y hy).mpr ?_,⟨hle,fun h ↦
      (he y hy).mpr (hw.eventually_constant_of_local_min hθ hy h)⟩,
      ⟨fun h ↦ hw.exists_weak_graph_of_local_min hg hθ hy (hle h),
        fun h ↦ (he y hy).mpr h.eventually_eq⟩⟩
    rw [hy']
    exact hθ.eventually_one hu hy hy'

end LeanGeometry.Ilmanen1995
