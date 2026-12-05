module

public import LeanGeometry.Ilmanen1995.RegularSphereComponentPeriods
public import LeanGeometry.Ilmanen1995.RegularLevelNativeChartArcs
public import LeanGeometry.Ilmanen1995.FiniteIntervalPiecewisePeriods
public import LeanGeometry.Ilmanen1995.CoordinateBallScores
import all LeanGeometry.Ilmanen1995.RegularSphereComponentPeriodsParam

/-! # Closed C² phases of the actual regular material sphere periods -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Filter Function Set Topology
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "I" => unitInterval
local notation "I°" => Ioo (0 : ℝ) 1

namespace ProperImmersedSurfaceSlice

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [CM : ChartedSpace Plane M]
    [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : ProperImmersedSurfaceSlice M E)

local notation "MC" => @ProperImmersedSurfaceSlice.charts M E _ CM _ _ _ S
local notation "MA" => @nativeMaterialAtlas M E _ CM _ _ _ S

omit [T2Space M] in
/-- On a genuine regular-level chart, every other native material chart
containing the physical point reads a C² regular ordinary curve. -/
public theorem regularLevelChart_nativeCoordinates_smooth_nonzero
    {P : Set M} {a : ℝ} (c : OpenPartialHomeomorph P ℝ) (e : OpenPartialHomeomorph M Plane)
    (hTar : c.target = {s | (a,s) ∈ e.target})
    (hRead : ∀ s ∈ c.target, (c.symm s).val = e.symm (a,s))
    (hDiff : letI := MA; ContMDiffOn IP IP 2 e e.source)
    (hInv : letI := MA; ContMDiffOn IP IP 2 e.symm e.target)
    (j : ℕ) {s : ℝ} (hs : s ∈ c.target) (hj : (c.symm s).val ∈ (MC j).source) :
    ContDiffAt ℝ 2 (fun t ↦ MC j (c.symm t).val) s ∧
      deriv (fun t ↦ MC j (c.symm t).val) s ≠ 0 := by
  let _ := MA
  let _ := @isManifold_nativeMaterialAtlas M E _ CM _ _ _ S
  have hZ : (a,s) ∈ e.target := by
    rw [hTar] at hs
    exact hs
  have hAt : e.symm (a,s) ∈ (MC j).source := hRead s hs ▸ hj
  have hAtlas : MC j ∈ atlas Plane M := mem_range_self j
  have hChart : ContMDiffAt IP IP 2 (MC j : M → Plane) (e.symm (a,s)) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hAtlas) hAt
  have hInvAt := hInv.contMDiffAt (e.open_target.mem_nhds hZ)
  have hC : ContDiffAt ℝ 2 (MC j ∘ e.symm) (a,s) := (hChart.comp (a,s) hInvAt).contDiffAt
  have hJ : Injective (fderiv ℝ (MC j ∘ e.symm) (a,s)) := by
    have hCj : (MC j).MDifferentiable IP IP := mdifferentiable_of_mem_atlas hAtlas
    have hE : e.MDifferentiable IP IP :=
      ⟨hDiff.mdifferentiableOn (by decide),hInv.mdifferentiableOn (by decide)⟩
    have hComp := mfderiv_comp (a,s) (hCj.mdifferentiableAt hAt) (hE.mdifferentiableAt_symm hZ)
    rw [mfderiv_eq_fderiv] at hComp
    change fderiv ℝ (MC j ∘ e.symm) (a,s) = _ at hComp
    rw [hComp]
    exact (hCj.mfderiv_injective hAt).comp (hE.symm.mfderiv_injective hZ)
  have hEq : (fun t ↦ MC j (c.symm t).val) =ᶠ[𝓝 s] (fun t ↦ (MC j ∘ e.symm) (a,t)) :=
    (c.open_target.eventually_mem hs).mono fun t ht ↦ congrArg (MC j) (hRead t ht)
  refine ⟨?_,?_⟩
  · have hLine : ContDiff ℝ 2 (fun t : ℝ ↦ (a,t)) := contDiff_const.prodMk contDiff_id
    exact (hC.comp s hLine.contDiffAt).congr_of_eventuallyEq hEq
  · rw [hEq.deriv_eq]
    exact deriv_regular_level_curve_ne_zero (hC.differentiableAt (by decide)) hJ

variable [FiniteDimensional ℝ E]

/-- Each genuine sphere component admits a continuous once-around phase
with integer period and closed coordinate pieces. Every piece extends in
its own level chart, and reads C² with nonzero tangent in every native
material coordinate chart at all points of the closed parameter interval.
The endpoint phases agree literally with the full periodic trace. -/
public theorem exists_piecewiseC2_periodicSphereComponentTraces (y : E) {r : ℝ} (hr : 0 ≤ r)
    (hReg : ∀ j x, x ∈ (MC j).source → ‖S.position x - y‖ ^ 2 = r ^ 2 →
      fderiv ℝ (fun z ↦ ‖S.position (S.inverse j z) - y‖ ^ 2) (MC j x) ≠ 0) :
    let L := S.position ⁻¹' Metric.sphere y r
    let K := ConnectedComponents ↥L
    Finite K ∧ ∃ (β : K → ℝ → ↥L) (N : K → ℕ),
      (∀ k, 0 < N k ∧ Continuous (β k) ∧ Periodic (β k) (N k : ℝ) ∧
        InjOn (β k) (Ioc 0 (N k : ℝ)) ∧ β k '' Ioc 0 (N k : ℝ) = ConnectedComponents.mk ⁻¹' {k}) ∧
      ∀ (k : K) (i : Fin (N k)), ∃ γ : ℝ → ↥L,
        (∀ t ∈ Icc (0 : ℝ) 1, β k ((i.val : ℝ) + t) = γ t) ∧
        ∀ j t, t ∈ Icc (0 : ℝ) 1 → (γ t).val ∈ (MC j).source →
          ContDiffAt ℝ 2 (fun u ↦ materialComplexChart (MC j) (γ u).val) t ∧
          deriv (fun u ↦ materialComplexChart (MC j) (γ u).val) t ≠ 0 := by
  intro L K
  obtain ⟨hComp,A,hA,_,_,_,hFin,_,hNative⟩ := S.exists_sphereLevel_components y hr hReg
  let : ChartedSpace ℝ ↥L := A
  let : CompactSpace ↥L := isCompact_iff_compactSpace.mp hComp
  obtain ⟨V,hV,hFinV,C,hEnds,hOpen,hCNative⟩ := LineChartArc.exists_finite_native_chartArc_decomposition (X := ↥L)
  let : Finite (ConnectedComponents ↥(Vᶜ)) := hFinV
  let κ := ConnectedComponents ↥(Vᶜ)
  let δ (e : κ) := (C e).parameter
  have hEndAt (d : κ × Bool) : δ d.1 (if d.2 then 1 else 0) ∈ V :=
    hEnds d.1 (by cases d.2 <;> simp [δ,LineChartArc.ends])
  have hAway (e : κ) (t : I°) : δ e (MaterialCutOpen.openUnitParam t) ∉ V := by
    have h := (C e).parameter_mem_openArc t
    rw [hOpen] at h
    obtain ⟨u,_,he⟩ := h
    intro hu
    exact u.property (he.symm ▸ hu)
  have hVertex (x : ↥L) (hx : x ∈ V) : Nonempty (Bool ≃ {d : κ × Bool // δ d.1 (if d.2 then 1 else 0) = x}) := by
    have heq (d : κ × Bool) : δ d.1 (if d.2 then 1 else 0) = (C d.1).endpoint d.2 := by
      rcases d with ⟨e,b⟩
      cases b <;> simp [δ,LineChartArc.endpoint]
    simpa only [heq] using LineChartArc.exists_endpointPorts_equiv C hOpen hV x hx
  obtain ⟨β,N,edge,start,hTrace⟩ := exists_piecewise_periodic_component_traces_of_interval_fibers
    δ (fun e ↦ (C e).continuous_parameter) hEndAt hAway hVertex (fun x hx ↦ LineChartArc.existsUnique_openParameter C hOpen hx)
  refine ⟨hFin,β,N,fun k ↦ ⟨(hTrace k).1,(hTrace k).2.1,(hTrace k).2.2.1,
    (hTrace k).2.2.2.1,(hTrace k).2.2.2.2.1⟩,?_⟩
  intro k i
  let arc := C (edge k i)
  let b := start (edge k i)
  let τ (t : ℝ) := if b then 1-t else t
  let h (t : ℝ) := arc.left + (arc.right-arc.left)*τ t
  let γ (t : ℝ) := arc.chart (h t)
  have hτ (t : ℝ) (ht : t ∈ Icc 0 1) : τ t ∈ Icc 0 1 := by
    cases hb : b
    · simpa only [τ,hb,Bool.false_eq_true,ite_false] using ht
    · simpa only [τ,hb,ite_true] using
        (show (1-t) ∈ Icc (0 : ℝ) 1 from ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩)
  have hh (t : ℝ) (ht : t ∈ Icc 0 1) : h t ∈ arc.chart.source :=
    arc.interval_source (arc.affine_mem ⟨τ t,hτ t ht⟩)
  refine ⟨γ,?_,?_⟩
  · intro t ht
    have he := (hTrace k).2.2.2.2.2 i ⟨t,ht⟩
    rw [he]
    change slitDirectedEdgePath δ (edge k i,b) ⟨t,ht⟩ = _
    cases hb : b <;> simp [slitDirectedEdgePath,δ,LineChartArc.parameter,unitInterval.coe_symm_eq,γ,h,τ,hb,arc]
  intro j t ht hj
  obtain ⟨x,hArc⟩ := hCNative (edge k i)
  have hc : arc.chart = (chartAt ℝ x).symm := hArc
  obtain ⟨e,_,hTar,he,he',_,_,hRead⟩ := hNative (chartAt ℝ x) (chart_mem_atlas ℝ x)
  have htC : h t ∈ (chartAt ℝ x).target := by
    change h t ∈ (chartAt ℝ x).symm.source
    rw [← hc]
    exact hh t ht
  have hj' : ((chartAt ℝ x).symm (h t)).val ∈ (MC j).source := by
    change (arc.chart (h t)).val ∈ (MC j).source at hj
    rwa [← hc]
  obtain ⟨hCS,hCD⟩ := S.regularLevelChart_nativeCoordinates_smooth_nonzero (chartAt ℝ x) e hTar hRead he he' j htC hj'
  let F (s : ℝ) := MC j ((chartAt ℝ x).symm s).val
  have hH : HasDerivAt h ((arc.right-arc.left)*(if b then -1 else 1)) t := by
    have hτD : HasDerivAt τ (if b then -1 else 1) t := by
      cases hb : b
      · simp only [τ,hb,Bool.false_eq_true,ite_false]
        exact hasDerivAt_id t
      · simp only [τ,hb,ite_true]
        convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t) using 1
        · exact funext (fun _ ↦ rfl)
        · exact (zero_sub (1 : ℝ)).symm
    simpa only [h] using (hτD.const_mul (arc.right-arc.left)).const_add arc.left
  have hHS : ContDiff ℝ 2 h := by
    have hτS : ContDiff ℝ 2 τ := by
      cases hb : b
      · simp only [τ,hb,Bool.false_eq_true,ite_false]
        exact contDiff_id
      · simpa only [τ,hb,ite_true] using (contDiff_const.sub contDiff_id : ContDiff ℝ 2 (fun t : ℝ ↦ 1-t))
    exact contDiff_const.add (contDiff_const.mul hτS)
  let G (u : ℝ) := MC j (γ u).val
  have hEq : G = F ∘ h := by
    funext u
    change MC j (arc.chart (h u)).val = MC j ((chartAt ℝ x).symm (h u)).val
    rw [hc]
  have hGS : ContDiffAt ℝ 2 G t := hEq.symm ▸ hCS.comp t hHS.contDiffAt
  have hGD : deriv G t ≠ 0 := by
    rw [hEq,((hCS.differentiableAt (by decide)).hasDerivAt.scomp t hH).deriv]
    have hScale : (if b then (-1 : ℝ) else 1) ≠ 0 := by cases b <;> norm_num
    exact smul_ne_zero (mul_ne_zero (sub_ne_zero.mpr arc.lt.ne') hScale) hCD
  have hComplexS := Complex.equivRealProdCLM.symm.contDiff.comp_contDiffAt t hGS
  refine ⟨hComplexS,?_⟩
  have hD := Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    ((hGS.differentiableAt (by decide)).hasDerivAt)
  have hD' : HasDerivAt (Complex.equivRealProdCLM.symm ∘ G)
      (Complex.equivRealProdCLM.symm (deriv G t)) t := hD
  change deriv (Complex.equivRealProdCLM.symm ∘ G) t ≠ 0
  rw [hD'.deriv]
  exact fun hz ↦ hGD (Complex.equivRealProdCLM.symm.injective (hz.trans Complex.equivRealProdCLM.symm.map_zero.symm))

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
