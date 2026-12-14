module

public import LeanGeometry.Ilmanen1995.C1TangentGraphMetric
public import LeanGeometry.Ilmanen1995.LowDefectSurfaceSlice
import LeanGeometry.Ilmanen1995.RegularPlanarLevelNull
import LeanGeometry.Ilmanen1995.ImmersedSurfaceAreaMultiplicity
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Intersections of immersed sheets with different tangent planes -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)
local notation "tangentRange" => fun (F : Plane → _) x ↦ LinearMap.range (ContinuousLinearMap.toLinearMap (fderiv ℝ F x))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem euclideanHausdorffTwo_image_eq_zero_of_planar_volume_eq_zero
    {F : Plane → E} {A : Set Plane} {K : ℝ≥0} (hF : LipschitzOnWith K F A) (hA : volume A = 0) :
    μHE[2] (F '' A) = 0 := by
  let e := Complex.equivRealProdCLM
  have hV : (volume : Measure ℂ) (e ⁻¹' A) = 0 := by
    change (volume : Measure ℂ) (Complex.measurableEquivRealProd ⁻¹' A) = 0
    rw [← Complex.measurableEquivRealProd.measurableEmbedding.map_apply,
      Complex.volume_preserving_equiv_real_prod.map_eq, hA]
  have hLip := hF.comp e.toContinuousLinearMap.lipschitzWith.lipschitzOnWith
    (mapsTo_preimage e A)
  have hBound := euclideanHausdorffMeasure_image_le_of_lipschitzOnWith hLip 2
  have hImg : (F ∘ e.toContinuousLinearMap) '' (e ⁻¹' A) = F '' A := by
    change (F ∘ e) '' (e ⁻¹' A) = _
    rw [image_comp, image_preimage_eq A e.surjective]
  rw [show (μHE[2] : Measure ℂ) = volume by
    rw [← Complex.finrank_real_complex]; exact InnerProductSpace.euclideanHausdorffMeasure_eq_volume,
    hV, mul_zero, hImg] at hBound
  exact nonpos_iff_eq_zero.mp hBound

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem exists_nonzero_normal_component_of_unequal_ranges
    (D₁ D₂ : Plane →L[ℝ] E) (h₁ : Injective D₁) (h₂ : Injective D₂)
    (hNe : D₁.toLinearMap.range ≠ D₂.toLinearMap.range) :
    ∃ w : Plane, (D₂.toLinearMap.range)ᗮ.orthogonalProjectionOnto (D₁ w) ≠ 0 := by
  by_contra! h
  let T := D₂.toLinearMap.range
  have hle : D₁.toLinearMap.range ≤ T := by
    rintro _ ⟨w,rfl⟩
    have hw : D₁ w ∈ Tᗮ.orthogonalProjectionOnto.ker := by
      exact h w
    rwa [Tᗮ.ker_orthogonalProjectionOnto, T.orthogonal_orthogonal] at hw
  have h₁' := (LinearEquiv.ofInjective D₁.toLinearMap h₁).finrank_eq
  have h₂' := (LinearEquiv.ofInjective D₂.toLinearMap h₂).finrank_eq
  exact hNe (Submodule.eq_of_le_of_finrank_le hle (h₂'.symm.trans h₁').le)

set_option maxHeartbeats 900000 in
/-- If two regular immersed charts meet with different derivative ranges,
their local intersection has zero planar material area and zero ambient
two-dimensional Hausdorff area. Near the meeting point the second chart
is a normal graph. A scalar component of its graph equation pulled back
to the first chart has nonzero derivative. -/
public theorem exists_open_null_overlap_of_unequal_tangent
    {F G : Plane → E} {U V : Set Plane} (hU : IsOpen U) (hV : IsOpen V)
    (hF : ContDiffOn ℝ 1 F U) (hG : ContDiffOn ℝ 1 G V)
    {x z : Plane} (hx : x ∈ U) (hz : z ∈ V)
    (hFr : Injective (fderiv ℝ F x)) (hGr : Injective (fderiv ℝ G z))
    (hEq : F x = G z) (hNe : tangentRange F x ≠ tangentRange G z) :
    ∃ U₀ V₀ : Set Plane, IsOpen U₀ ∧ IsOpen V₀ ∧ x ∈ U₀ ∧ z ∈ V₀ ∧ U₀ ⊆ U ∧ V₀ ⊆ V ∧
      volume (U₀ ∩ F ⁻¹' (G '' V₀)) = 0 ∧ μHE[2] ((F '' U₀) ∩ (G '' V₀)) = 0 := by
  let T := tangentRange G z
  let P := T.orthogonalProjectionOnto
  let Q := Tᗮ.orthogonalProjectionOnto
  obtain ⟨r,e,N,hr,hze,heV,het,hez,heC,heS,heP,hN0,hND,hNC,hNL,hGraph,hC',hDer',hLip',hLipP⟩ :=
    exists_c1_tangent_graph_metric (hG.contDiffAt (hV.mem_nhds hz)) hGr
      (hV.mem_nhds hz) (ε := 1) zero_lt_one
  obtain ⟨w,hw⟩ := exists_nonzero_normal_component_of_unequal_ranges
    (fderiv ℝ F x) (fderiv ℝ G z) hFr hGr hNe
  let v := Q (fderiv ℝ F x w)
  have hv : v ≠ 0 := hw
  let p (u : Plane) := P (F u - G z)
  let q (u : Plane) := Q (F u - G z)
  let g : Plane → ℝ := (innerSL ℝ v) ∘ (q - N ∘ p)
  have hp0 : p x = 0 := by simp [p,hEq]
  have hq0 : q x = 0 := by simp [q,hEq]
  have hg0 : g x = 0 := by simp [g,hp0,hq0,hN0]
  have hpC : ContDiffOn ℝ 1 p U := P.contDiff.comp_contDiffOn (hF.sub contDiffOn_const)
  have hqC : ContDiffOn ℝ 1 q U := Q.contDiff.comp_contDiffOn (hF.sub contDiffOn_const)
  let A := U ∩ p ⁻¹' e.target
  have hA : IsOpen A := hpC.continuousOn.isOpen_inter_preimage hU e.open_target
  have hxA : x ∈ A := ⟨hx,by
    change p x ∈ e.target
    rw [hp0,het]
    exact Metric.mem_ball_self hr⟩
  have hgC : ContDiffOn ℝ 1 g A :=
    (innerSL ℝ v).contDiff.comp_contDiffOn
      ((hqC.mono inter_subset_left).sub (hNC.comp (hpC.mono inter_subset_left) inter_subset_right))
  have hD := (hF.contDiffAt (hU.mem_nhds hx)).differentiableAt_one.hasFDerivAt
  have hpD : HasFDerivAt p (P.comp (fderiv ℝ F x)) x :=
    P.hasFDerivAt.comp x (hD.sub_const (G z))
  have hqD : HasFDerivAt q (Q.comp (fderiv ℝ F x)) x :=
    Q.hasFDerivAt.comp x (hD.sub_const (G z))
  have hNp : HasFDerivAt (N ∘ p) (0 : Plane →L[ℝ] Tᗮ) x := by
    have hh : HasFDerivAt N (0 : T →L[ℝ] Tᗮ) (p x) := hp0.symm ▸ hND
    simpa only [ContinuousLinearMap.zero_comp] using hh.comp x hpD
  have hgD : HasFDerivAt g ((innerSL ℝ v).comp (Q.comp (fderiv ℝ F x))) x := by
    simpa only [sub_zero] using (innerSL ℝ v).hasFDerivAt.comp x (hqD.sub hNp)
  have hreg : fderiv ℝ g x ≠ 0 := by
    intro h0
    have hh := DFunLike.congr_fun (hgD.fderiv.symm.trans h0) w
    change ⟪v,v⟫_ℝ = 0 at hh
    exact hv (inner_self_eq_zero.mp hh)
  obtain ⟨W,hW,hxW,hWA,hNull⟩ :=
    exists_isOpen_volume_inter_level_eq_zero_of_fderiv_ne_zero hA hgC hxA hreg
  obtain ⟨K,B,hB,hLip⟩ := (hF.contDiffAt (hU.mem_nhds hx)).exists_lipschitzOnWith
  obtain ⟨W₀,hW₀,hW₀open,hxW₀⟩ := mem_nhds_iff.mp (inter_mem (hW.mem_nhds hxW) hB)
  have hW₀W : W₀ ⊆ W := hW₀.trans inter_subset_left
  have hW₀U : W₀ ⊆ U := hW₀W.trans (hWA.trans inter_subset_left)
  have hSub : W₀ ∩ F ⁻¹' (G '' e.source) ⊆ W ∩ g ⁻¹' {g x} := by
    rintro u ⟨hu,u',hu',hEq'⟩
    have he' := e.map_source hu'
    have hRep : G u' = G z + (e u' : E) + (N (e u') : E) := by
      simpa only [e.left_inv hu'] using hGraph (e u') he'
    have hDiff : F u - G z = (e u' : E) + (N (e u') : E) := by
      rw [← hEq',hRep]
      abel
    have hp' : p u = e u' := by
      change P (F u - G z) = e u'
      rw [hDiff,map_add,T.orthogonalProjectionOnto_mem_subspace_eq_self,
        T.orthogonalProjectionOnto_apply_of_mem_orthogonal (N (e u')).property,add_zero]
    have hq' : q u = N (e u') := by
      change Q (F u - G z) = N (e u')
      rw [hDiff,map_add,
        Tᗮ.orthogonalProjectionOnto_apply_of_mem_orthogonal (T.le_orthogonal_orthogonal (e u').property),
        Tᗮ.orthogonalProjectionOnto_mem_subspace_eq_self,zero_add]
    have hgu : g u = 0 := by
      simp only [g, Function.comp_apply, Pi.sub_apply, hp', hq', sub_self, map_zero]
    exact ⟨hW₀W hu,mem_singleton_iff.mpr (hgu.trans hg0.symm)⟩
  have hNull₀ : volume (W₀ ∩ F ⁻¹' (G '' e.source)) = 0 := measure_mono_null hSub hNull
  have hImg : ((F '' W₀) ∩ (G '' e.source)) ⊆ F '' (W₀ ∩ F ⁻¹' (G '' e.source)) := by
    rintro b ⟨⟨u,hu,rfl⟩,h⟩
    exact ⟨u,⟨hu,h⟩,rfl⟩
  exact ⟨W₀,e.source,hW₀open,e.open_source,hxW₀,hze,hW₀U,heV,hNull₀,measure_mono_null hImg
    (euclideanHausdorffTwo_image_eq_zero_of_planar_volume_eq_zero
      (hLip.mono (inter_subset_left.trans (hW₀.trans inter_subset_right))) hNull₀)⟩

set_option maxHeartbeats 500000 in
/-- Countably many local product neighborhoods cover all meeting pairs
of two regular charts with unequal tangent planes. Their ambient images
therefore form a Hausdorff-null set. -/
public theorem euclideanHausdorffTwo_unequal_tangent_chart_overlap_eq_zero
    {F G : Plane → E} {U V : Set Plane} (hU : IsOpen U) (hV : IsOpen V)
    (hF : ContDiffOn ℝ 1 F U) (hG : ContDiffOn ℝ 1 G V)
    (hFr : ∀ x ∈ U, Injective (fderiv ℝ F x)) (hGr : ∀ z ∈ V, Injective (fderiv ℝ G z)) :
    μHE[2] {y | ∃ x ∈ U, ∃ z ∈ V,
      F x = y ∧ G z = y ∧ tangentRange F x ≠ tangentRange G z} = 0 := by
  classical
  let A : Set (Plane × Plane) :=
    {p | p.1 ∈ U ∧ p.2 ∈ V ∧ F p.1 = G p.2 ∧ tangentRange F p.1 ≠ tangentRange G p.2}
  have hLoc (p : A) : ∃ U₀ V₀ : Set Plane, IsOpen U₀ ∧ IsOpen V₀ ∧ p.1.1 ∈ U₀ ∧
      p.1.2 ∈ V₀ ∧ μHE[2] ((F '' U₀) ∩ (G '' V₀)) = 0 := by
    obtain ⟨U₀,V₀,hU₀,hV₀,hpU,hpV,_,_,_,hArea⟩ :=
      exists_open_null_overlap_of_unequal_tangent hU hV hF hG p.property.1 p.property.2.1
        (hFr _ p.property.1) (hGr _ p.property.2.1) p.property.2.2.1 p.property.2.2.2
    exact ⟨U₀,V₀,hU₀,hV₀,hpU,hpV,hArea⟩
  choose U₀ V₀ hU₀ hV₀ hpU hpV hArea using hLoc
  let W (p : A) := (Subtype.val : A → Plane × Plane) ⁻¹' (U₀ p ×ˢ V₀ p)
  have hN (p : A) : W p ∈ 𝓝 p :=
    (((hU₀ p).prod (hV₀ p)).preimage continuous_subtype_val).mem_nhds ⟨hpU p,hpV p⟩
  obtain ⟨C,hC,hCov⟩ := TopologicalSpace.countable_cover_nhds hN
  let _ : Countable C := hC.to_subtype
  apply measure_mono_null (t := ⋃ p : C, (F '' U₀ p) ∩ (G '' V₀ p))
  · rintro y ⟨x,hx,z,hz,hxy,hzy,hne⟩
    let p : A := ⟨(x,z),hx,hz,hxy.trans hzy.symm,hne⟩
    have hp : p ∈ ⋃ q ∈ C, W q := hCov.symm ▸ mem_univ p
    obtain ⟨q,hq,hW⟩ := mem_iUnion₂.mp hp
    exact mem_iUnion.mpr ⟨⟨q,hq⟩,⟨x,hW.1,hxy⟩,⟨z,hW.2,hzy⟩⟩
  · exact measure_iUnion_null fun q ↦ hArea q

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem tangentSpan_eq_derivative_range (F : Plane → E) (x : Plane) :
    Submodule.span ℝ (range fun i ↦ fderiv ℝ F x (frame i)) = tangentRange F x := by
  have hFrame : frame = (⇑(Module.Basis.finTwoProd ℝ)) := by
    funext i
    fin_cases i <;> simp
  rw [hFrame]
  change Submodule.span ℝ (range ((fderiv ℝ F x).toLinearMap ∘ Module.Basis.finTwoProd ℝ)) = _
  rw [range_comp, ← Submodule.map_span, (Module.Basis.finTwoProd ℝ).span_eq, Submodule.map_top]

namespace ProperImmersedSurfaceSlice

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Ambient points whose material fiber contains two different tangent planes. -/
@[expose] public def tangentMismatch (S : ProperImmersedSurfaceSlice M E) : Set E :=
  {y | ∃ x z : M, S.position x = y ∧ S.position z = y ∧ S.tangentPlane x ≠ S.tangentPlane z}

set_option maxHeartbeats 600000 in
/-- Unequal tangent planes within a fiber occur on a set of ambient
Euclidean two-dimensional Hausdorff measure zero. The countable atlas
also accounts for distinct material sheets passing through the same point. -/
public theorem euclideanHausdorffTwo_tangentMismatch_eq_zero (S : ProperImmersedSurfaceSlice M E) :
    μHE[2] S.tangentMismatch = 0 := by
  let F (i : ℕ) := S.position ∘ S.inverse i
  let U (i : ℕ) := (S.charts i).target
  have hF (i : ℕ) : ContDiffOn ℝ 1 (F i) (U i) := (S.smooth i).of_le (by norm_num)
  have hFr (i : ℕ) (w : Plane) (hw : w ∈ U i) : Injective (fderiv ℝ (F i) w) := by
    have hFrame : frame = (⇑(Module.Basis.finTwoProd ℝ)) := by
      funext j
      fin_cases j <;> simp
    exact LinearMap.injective_of_linearIndependent (f := (fderiv ℝ (F i) w).toLinearMap)
      (by rw [hFrame, (Module.Basis.finTwoProd ℝ).span_eq]) (S.frameIndependent i w hw)
  let A (i j : ℕ) := {y | ∃ u ∈ U i, ∃ v ∈ U j,
    F i u = y ∧ F j v = y ∧ tangentRange (F i) u ≠ tangentRange (F j) v}
  have hA (i j : ℕ) : μHE[2] (A i j) = 0 :=
    euclideanHausdorffTwo_unequal_tangent_chart_overlap_eq_zero
      (S.charts i).open_target (S.charts j).open_target (hF i) (hF j) (hFr i) (hFr j)
  have hProj (i : ℕ) (x : M) (hx : x ∈ (S.charts i).source) :
      (S.tangentPlane x).val = (tangentRange (F i) (S.charts i x)).starProjection := by
    have h := materialSurfacePlane_eq_chart S.charts S.inverse S.cover S.position S.frameIndependent
      S.inverse_eq (fun i j ↦ (S.transitions i j).of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num))
      S.smooth hx
    have hVal := congrArg Subtype.val h
    change (S.tangentPlane x).val =
      (Submodule.span ℝ (range fun j ↦ fderiv ℝ (F i) (S.charts i x) (frame j))).starProjection at hVal
    rw [tangentSpan_eq_derivative_range] at hVal
    exact hVal
  apply measure_mono_null (t := ⋃ i, ⋃ j, A i j)
  · rintro y ⟨x,z,hxy,hzy,hne⟩
    obtain ⟨i,hix⟩ := S.cover x
    obtain ⟨j,hjz⟩ := S.cover z
    let u := S.charts i x
    let v := S.charts j z
    have hu : u ∈ U i := (S.charts i).map_source hix
    have hv : v ∈ U j := (S.charts j).map_source hjz
    have hux : S.inverse i u = x := (S.inverse_eq i hu).trans ((S.charts i).left_inv hix)
    have hvz : S.inverse j v = z := (S.inverse_eq j hv).trans ((S.charts j).left_inv hjz)
    apply mem_iUnion₂.mpr
    refine ⟨i,j,u,hu,v,hv,(congrArg S.position hux).trans hxy,(congrArg S.position hvz).trans hzy,?_⟩
    intro h
    apply hne
    apply Subtype.ext
    rw [hProj i x hix, hProj j z hjz]
    exact congrArg (fun T : Submodule ℝ E ↦ T.starProjection) h
  · exact measure_iUnion_null fun i ↦ measure_iUnion_null (hA i)

variable [T2Space M] [SecondCountableTopology M] [BorelSpace M]

/-- The actual varifold mass of the exceptional ambient fibers is zero. -/
public theorem surfaceVarifoldMass_tangentMismatch_eq_zero (S : ProperImmersedSurfaceSlice M E) :
    surfaceVarifoldMass S.varifold S.tangentMismatch = 0 := by
  rw [S.surfaceVarifoldMass_eq_withDensity_fiber_card.2]
  exact withDensity_absolutelyContinuous _ _ S.euclideanHausdorffTwo_tangentMismatch_eq_zero

/-- For almost every ambient point with respect to the actual varifold
weight, every pair of material preimages has the same tangent plane. -/
public theorem ae_fiber_tangentPlane_agree (S : ProperImmersedSurfaceSlice M E) :
    ∀ᵐ y ∂surfaceVarifoldMass S.varifold, ∀ x z : M,
      S.position x = y → S.position z = y → S.tangentPlane x = S.tangentPlane z := by
  rw [ae_iff]
  refine measure_mono_null (t := S.tangentMismatch) (fun y hy ↦ ?_) S.surfaceVarifoldMass_tangentMismatch_eq_zero
  by_contra h
  exact hy fun x z hx hz ↦ by_contra fun hne ↦ h ⟨x,z,hx,hz,hne⟩

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
