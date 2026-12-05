module

public import LeanGeometry.Ilmanen1995.RegularBallSmoothPositiveBand
public import LeanGeometry.Ilmanen1995.PiecewiseInnerPolygonAnnulus
public import LeanGeometry.Ilmanen1995.CollarOuterTrimAnnulus
public import LeanGeometry.Ilmanen1995.RegularClosedMaterialPhase
import LeanGeometry.Ilmanen1995.ClosedEdgeForwardRectangles
import LeanGeometry.Ilmanen1995.AffineEdgeCollarPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # The polygon inside a genuine shifted band of a regular cut-open face -/

namespace LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement

open Set Function Filter Topology Schoenflies
open scoped ContDiff unitInterval NNReal

local notation "S¹" => AddCircle (1 : ℝ)
local notation "Q" => Schoenflies.Plane
local notation "Plane" => ℝ × ℝ

/-- An exact planar polygon-and-annulus cover obtained from the actual
shifted collar and with the original phase preserved on the seam. -/
@[expose] public def HasPhasePolygon {M : Type*} [TopologicalSpace M] {U : Set M}
    (F : MaterialFaceSlitFamily U) (f : ConnectedComponents ↥U)
    (phase : S¹ ≃ₜ ↥(MaterialCutOpen.boundary (F.finalFace f))) : Prop :=
    let X := MaterialCutOpen (F.finalFace f)
    let V : Set X := {z | z.project.val ∈ F.finalFace f}
    let p (z : X) := complexToSchoenfliesPlane (F.chart f z.project.val)
    ∃ (a : I) (c : S¹ × I → X), 0 < a ∧ a < 1 ∧
      IsClosedEmbedding c ∧ (∀ b, c (b,0) = (phase b).val) ∧
      let K := p '' (V \ c '' ((univ : Set S¹) ×ˢ Iio a))
      (∃ q : X ≃ₜ K, ∀ b, (q (phase b).val).val = p (c (b,a))) ∧
      ∃ (m : ℕ) (P : PrePolygon m) (c' : S¹ × I → Q),
        IsClosedEmbedding c' ∧ (∀ b, c' (b,1) = p (c (b,a))) ∧
        range (fun b : S¹ ↦ c' (b,0)) = P.carrier ∧
        closure (inside P.carrier) ∩ range c' = P.carrier ∧
        closure (inside P.carrier) ∪ range c' = K ∧
        ∃ T : Geometry.SimplicialComplex ℝ Q,
          T.faces.Finite ∧ T.space = closure (inside P.carrier)

/-- The actual signed collar and the forward material rectangles use the
same inward lines. Every sufficiently fine polygon retains its literal
chord parameters and the same physical zero-depth boundary. -/
@[expose] public def HasParametrizedPhasePolygonsFrom {M : Type*}
    [TopologicalSpace M] {U : Set M} (F : MaterialFaceSlitFamily U)
    (f : ConnectedComponents ↥U)
    (phase : S¹ ≃ₜ ↥(MaterialCutOpen.boundary (F.finalFace f)))
    {n : ℕ} (γ : Fin n → ℝ → ℂ) (m₀ : ℕ) : Prop :=
  let X := MaterialCutOpen (F.finalFace f)
  let V : Set X := {z | z.project.val ∈ F.finalFace f}
  let z (t : S¹) := F.chart f (phase t).val.project.val
  let project (x : X) := complexToSchoenfliesPlane (F.chart f x.project.val)
  ∃ (a η : I) (c : S¹ × I → X) (v : S¹ → ℂ), 0 < a ∧ a < 1 ∧ 0 < η ∧
    IsClosedEmbedding c ∧ (∀ t, c (t,0) = (phase t).val) ∧
    Continuous project ∧ InjOn project V ∧ IsOpen (c '' ((univ : Set S¹) ×ˢ Iio a)) ∧
    (∀ (t : S¹) (u : I), c (t,u) ∈ V ↔ 0 < u) ∧
    (∀ t u, project (c (t,u)) = complexToSchoenfliesPlane (z t + (η.val*u.val) • v t)) ∧
    let K := project '' (V \ c '' ((univ : Set S¹) ×ˢ Iio a))
    (∃ q : X ≃ₜ K, ∀ t, (q (phase t).val).val = project (c (t,a))) ∧
    ∃ (δ R h : ℝ) (e : OpenPartialHomeomorph Q (S¹ × ℝ)), 0 < δ ∧ 0 < R ∧
      h ∈ Ioo (-R) 0 ∧ η.val*(a.val+R) < δ ∧
      e.target = (univ : Set S¹) ×ˢ Ioo (a.val-1) a.val ∧
      (univ : Set S¹) ×ˢ Ioo (-R) R ⊆ e.target ∧
      (∀ x ∈ e.target, e.symm x = complexToSchoenfliesPlane
        (z x.1 + (η.val*(a.val-x.2)) • v x.1)) ∧
      K = closure (inside (range (fun t : S¹ ↦ e.symm (t,0)))) ∧
      ∃ P : Fin n → ℝ × ℝ → ℂ,
        (∀ i,
          let B := Ioo (-δ) (1+δ) ×ˢ Ioo (-δ) δ
          ContDiffOn ℝ 2 (P i) B ∧ (∀ x ∈ B, Bijective (fderiv ℝ (P i) x)) ∧
          ∀ (t : I) (s : ℝ),
            P i (t.val,s) = γ i t.val +
              s • v (((((i.val : ℝ)+t.val)/(n : ℝ)) : ℝ) : S¹)) ∧
        ∀ m ≥ m₀, Nonempty (PiecewiseCollarPolygon e R h m)

/-- Sufficiently fine meshes can have one prescribed multiple of the
number of phase occurrences. The same multiplier may therefore be
chosen on the two shores of a physical edge. -/
public theorem exists_collarPolygon_with_visit_multiplier
    (e : OpenPartialHomeomorph Q (S¹ × ℝ)) (R h : ℝ)
    {n m₀ k : ℕ} (hn : 0 < n) (hk : m₀+3 ≤ k)
    (hPolygon : ∀ m ≥ m₀, Nonempty (PiecewiseCollarPolygon e R h m)) :
    ∃ m : ℕ, m+3 = n*k ∧ Nonempty (PiecewiseCollarPolygon e R h m) := by
  have hSize : m₀+3 ≤ n*k := hk.trans
    (by simpa using Nat.mul_le_mul_right k (show 1 ≤ n from hn))
  exact ⟨n*k-3, by omega, hPolygon _ (by omega)⟩

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  (D : RegularBallCoordinateArrangement S y r)

variable (hr : 0 ≤ r)
  (hC2 : ∀ i j, ContDiffOn ℝ 2 (D.score i ∘ S.inverse j) (S.charts j).target)
  (F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph))
  (j : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph) → ℕ)
  (hCharts : ∀ f, F.chart f = materialComplexChart (S.charts (j f)))
  (hMin : ∀ f, PlanarCrosscutChainMinimizing
    (F.chart f '' connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph)
      (F.representative f).val) (F.cuts f))
  (f : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph))

include hr hC2 j hCharts hMin

set_option maxHeartbeats 1200000 in
/-- Along a given regular finite closed material phase, the actual collar
produces the inscribed polygon, its finite planar triangulation, and the
annulus meeting the same trim seam pointwise. The local longitudinal
charts are proved from the actual typed edge extensions. -/
public theorem exists_eventually_parametrizedPhasePolygons_of_regular_closed_phase
    (phase : S¹ ≃ₜ ↥(MaterialCutOpen.boundary (F.finalFace f)))
    {n : ℕ} (hn : 0 < n) (γ : Fin n → ℝ → ℂ) (W : Fin n → Set ℝ)
    (hW : ∀ i, IsOpen (W i)) (hIncl : ∀ i, Icc (0 : ℝ) 1 ⊆ W i)
    (hγ : ∀ i, ContDiffOn ℝ 2 (γ i) (W i))
    (hRegular : ∀ i x, x ∈ Icc (0 : ℝ) 1 → derivWithin (γ i) (Icc 0 1) x ≠ 0)
    (hRead : ∀ i (t : I), γ i t.val =
      F.chart f (phase ((((i.val : ℝ)+t.val)/(n : ℝ) : ℝ) : S¹)).val.project.val) :
    ∃ m₀ : ℕ, HasParametrizedPhasePolygonsFrom F f phase γ m₀ := by
  unfold HasParametrizedPhasePolygonsFrom
  let X := MaterialCutOpen (F.finalFace f)
  let V : Set X := {x | x.project.val ∈ F.finalFace f}
  let p (x : X) := complexToSchoenfliesPlane (F.chart f x.project.val)
  let A := F.finalFace f
  let U := S.position ⁻¹' Metric.ball y r \ D.graph
  let p₀ (z : X) := F.chart f z.project.val
  let E₀ := complexToSchoenfliesPlane
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace Plane M
  let : T2Space (MaterialCutOpen A) := MaterialCutOpen.t2Space
  have hU : IsOpen U := (Metric.isOpen_ball.preimage S.proper.continuous).sdiff D.isClosed_graph
  have hA : IsOpen A := by
    change IsOpen (F.finalFace f)
    rw [← F.prefixFace_length f]
    exact F.isOpen_prefixFace f hU _
  have hB : MaterialCutOpen.boundary A = Vᶜ := by
    rw [MaterialCutOpen.boundary_eq_compl_range_ofInterior hA,MaterialCutOpen.range_ofInterior hA]
  have hG (z : X) (hz : z ∉ V) : Nonempty (PhysicalBoundaryGraph p₀ V z) :=
    D.exists_finalFace_physicalBoundaryGraph hr hC2 F j hCharts hMin f z (hB.symm ▸ hz)
  have hSource : closure A ⊆ (F.chart f).source :=
    (closure_mono (sdiff_subset : A ⊆ connectedComponentIn U (F.representative f).val)).trans
      (F.closure_source f)
  have hp₀ : Continuous p₀ := (F.chart f).continuousOn.comp_continuous
    (continuous_subtype_val.comp MaterialCutOpen.continuous_project)
    (fun x ↦ hSource x.project.property)
  let marks : Set S¹ := range (fun i : Fin n ↦ (((i.val : ℝ)/(n : ℝ) : ℝ) : S¹))
  have hBand := D.exists_finalFace_smooth_positive_band hr hC2 F j hCharts hMin f phase marks
    (finite_range _)
  unfold HasSmoothPositiveBand at hBand
  obtain ⟨v,hv,hStrict,hLocal,_,η,hη,hη₁,c,hC,hCO,hC0,hCMove,hCP,hAll⟩ := hBand
  let P := phase.trans (Homeomorph.setCongr hB)
  let v₀ : ↥Vᶜ → ℂ := v ∘ P.symm
  let ℓ (i : Fin n) (t : I) : S¹ := ((((i.val : ℝ) + t.val) / (n : ℝ) : ℝ) : S¹)
  let b (i : Fin n) (t : I) : ↥Vᶜ := P (ℓ i t)
  have hb (i : Fin n) : Continuous (b i) := P.continuous.comp
    ((AddCircle.continuous_mk' 1).comp ((continuous_const.add continuous_subtype_val).div_const _))
  have hv₀ (x : ↥Vᶜ) : IsStrictMaterialInward p₀ V x.val (v₀ x) := by
    have h := hStrict (P.symm x)
    have he : (phase (P.symm x)).val = x.val := congrArg Subtype.val (P.apply_symm_apply x)
    exact Eq.mp (congrArg (fun z ↦ IsStrictMaterialInward p₀ V z (v₀ x)) he) h
  have hLocal₀ (x : ↥Vᶜ) : ∃ g : ℂ → ℂ, ContDiff ℝ 2 g ∧
      v₀ =ᶠ[𝓝 x] g ∘ (p₀ ∘ Subtype.val) := by
    obtain ⟨K,g,hg,_,hEq⟩ := hLocal (P.symm x)
    have hEq' := hEq.comp_tendsto (P.symm.continuous.continuousAt (x := x))
    refine ⟨g,hg.of_le (by norm_num),?_⟩
    change v₀ =ᶠ[𝓝 x] fun z ↦ g (p₀ (P (P.symm z)).val) at hEq'
    change v₀ =ᶠ[𝓝 x] fun z ↦ g (p₀ z.val)
    simpa only [P.apply_symm_apply] using hEq'
  have hRead₀ (i : Fin n) (t : I) : γ i t.val = p₀ (b i t).val := hRead i t
  obtain ⟨δ,hδ,hReg⟩ := exists_uniform_regular_closedEdgeInwardTracks_on_visits p₀ V
    (Subtype.val : ↥Vᶜ → X) continuous_subtype_val b hb (fun i t ↦ (b i t).property) hG
    γ W hW hIncl hγ hRead₀ hRegular v₀ (fun q _ ↦ hv₀ q) hLocal₀
  obtain ⟨δ',hδ',P',hP'⟩ := exists_uniform_invertible_forwardRectangles_on_visits p₀ V
    (Subtype.val : ↥Vᶜ → X) continuous_subtype_val b hb (fun i t ↦ (b i t).property) hG
    γ W hW hIncl hγ hRead₀ hRegular v₀ (fun q _ ↦ hv₀ q) hLocal₀
  let α := min (min δ δ') 1 / 4
  have hα : 0 < α := div_pos (lt_min (lt_min hδ hδ') zero_lt_one) (by norm_num)
  have hαd : α ≤ δ / 4 := div_le_div_of_nonneg_right
    ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
  have hαd' : α ≤ δ' / 4 := div_le_div_of_nonneg_right
    ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
  have hαo : α ≤ 1/4 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  let a : I := ⟨α,hα.le,by linarith⟩
  have ha : 0 < a := hα
  have ha₁ : a < 1 := show α < 1 by linarith
  let h : ℝ := -α/2
  have hh : h ∈ Ioo (-α) 0 := ⟨by dsimp [h]; linarith,by dsimp [h]; linarith⟩
  let s : ℝ := η.val * (a.val-h)
  have hs : s ∈ Ioo (-δ) δ := by
    have ha' : 0 < a.val - h := sub_pos.mpr (hh.2.trans hα)
    have hs0 : 0 < s := mul_pos hη ha'
    have hs1 : s ≤ a.val - h := mul_le_of_le_one_left ha'.le η.property.2
    dsimp only [a,h] at hs1
    exact ⟨by linarith,by linarith⟩
  obtain ⟨e,hTarget,hTrack,hSep,hK,hRim,hSide,⟨q,hq⟩,hCorner⟩ := hAll a ha ha₁
  have hHalfBand : (univ : Set S¹) ×ˢ Ioo (-α) α ⊆ e.target := by
    rw [hTarget]
    exact prod_mono_right (Ioo_subset_Ioo (by change α-1 ≤ -α; linarith) le_rfl)
  have hNeg : e.symm '' ((univ : Set S¹) ×ˢ Ioo (-α) 0) ⊆ inside (range (fun b : S¹ ↦ e.symm (b,0))) :=
    (image_mono (prod_mono_right (Ioo_subset_Ioo_left (by change α-1 ≤ -α; linarith)))).trans hSide
  let L : Set Q := {y ∈ e.source | (e y).2 ∈ Ioo (-α) 0}
  have hL : IsOpen L := e.continuousOn.isOpen_inter_preimage e.open_source (isOpen_Ioo.preimage continuous_snd)
  let g (t : ℝ) := e.symm ((t : S¹),h)
  have hOn (t : ℝ) : ((t : S¹),h) ∈ e.target :=
    hHalfBand ⟨mem_univ _,hh.1,hh.2.trans hα⟩
  have hgMem (t : ℝ) : g t ∈ L := by
    refine ⟨e.map_target (hOn t),?_⟩
    change (e (e.symm ((t : S¹),h))).2 ∈ Ioo (-α) 0
    rwa [e.right_inv (hOn t)]
  have hLocalPhase : ∀ x ∈ Icc (0 : ℝ) 1, ∃ (U : Set Q) (q : Q → ℝ),
      IsOpen U ∧ g x ∈ U ∧ U ⊆ L ∧ EqOn (fun y ↦ (q y : S¹)) (fun y ↦ (e y).1) U ∧
      q ∘ g =ᶠ[𝓝 x] id ∧
      ((ContDiffOn ℝ 1 q U ∧ ∃ g₀ : ℝ → Q, ContDiff ℝ 1 g₀ ∧ g₀ =ᶠ[𝓝 x] g) ∨
        ∃ (A : Q →ᵃ[ℝ] ℝ) (k : ℝ → ℝ), EqOn q (k ∘ A) U ∧
          ContinuousOn k (A '' U) ∧ StrictMonoOn k (A '' U)) := by
    intro x hx
    by_cases hxM : (x : S¹) ∈ marks
    · obtain ⟨U,q,A,k,hU,hxU,hUL,hEq,hq,hA,hk,hMono,_⟩ :=
        hCorner x h hxM (hOn x) L hL (hgMem x)
      exact ⟨U,q,hU,hxU,hUL.trans inter_subset_left,hEq,hq,Or.inr ⟨A,k,hA,hk,hMono⟩⟩
    · obtain ⟨i,hi⟩ := exists_fin_and_unit_open_phase hn hx hxM
      let t := (n : ℝ)*x-i.val
      have ht : t ∈ Ioo (0 : ℝ) 1 := hi
      obtain ⟨O,G,hO,htO,_,hCG,hBG,hGRead⟩ :=
        (hReg s hs i).2 t (Ioo_subset_Icc_self ht) |>.2
      let dG := fderiv ℝ G (t,s)
      let Dg : (ℝ × ℝ) ≃L[ℝ] ℂ :=
        ContinuousLinearEquiv.ofBijective dG (LinearMap.ker_eq_bot.mpr hBG.injective)
          (LinearMap.range_eq_top.mpr hBG.surjective)
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      have hηR : η.val ≠ 0 := ne_of_gt hη
      let Kphase (z : ℝ × ℝ) : S¹ × ℝ :=
        (((((i.val : ℝ)+z.1)/(n : ℝ) : ℝ) : S¹), a.val-z.2/η.val)
      have hKP : Continuous Kphase :=
        ((AddCircle.continuous_mk' 1).comp ((continuous_const.add continuous_fst).div_const _)).prodMk
          (continuous_const.sub (continuous_snd.div_const _))
      have hKP0 : Kphase (t,s) = ((x : S¹),h) := by
        apply Prod.ext
        · change ((((i.val : ℝ)+((n : ℝ)*x-i.val))/(n : ℝ) : ℝ) : S¹) = (x : S¹)
          congr 1
          field_simp
          ring
        · change a.val-(η.val*(a.val-h))/η.val = h
          field_simp
          ring
      have hNear : G =ᶠ[𝓝 (t,s)] fun z ↦ E₀.symm (e.symm (Kphase z)) := by
        have hKnear : e.target ∈ 𝓝 (Kphase (t,s)) := by
          rw [hKP0]
          exact e.open_target.mem_nhds (hOn x)
        have hEdgeNear : (O ∩ Ioo (0 : ℝ) 1) ×ˢ (univ : Set ℝ) ∈ 𝓝 (t,s) :=
          ((hO.inter isOpen_Ioo).prod isOpen_univ).mem_nhds ⟨⟨htO,ht⟩,mem_univ _⟩
        filter_upwards [hKP.continuousAt.eventually hKnear,hEdgeNear] with z hz hEdge
        have hJ := Ioo_subset_Icc_self hEdge.1.2
        have hGz := hGRead (show z ∈ (O ∩ Icc (0 : ℝ) 1) ×ˢ (univ : Set ℝ) from
          ⟨⟨hEdge.1.1,hJ⟩,mem_univ _⟩)
        rw [hGz,hTrack _ hz]
        change closedEdgeInwardTrack (γ i) (b i) v₀ z =
          E₀.symm (E₀ (p₀ (phase (ℓ i ⟨z.1,hJ⟩)).val +
            (η.val*(a.val-(a.val-z.2/η.val))) • v (ℓ i ⟨z.1,hJ⟩)))
        rw [E₀.symm_apply_apply]
        unfold closedEdgeInwardTrack closedEdgeInwardDirection
        rw [projIcc_of_mem _ hJ,hRead₀ i ⟨z.1,hJ⟩]
        have hV : v₀ (b i ⟨z.1,hJ⟩) = v (ℓ i ⟨z.1,hJ⟩) := by
          change v (P.symm (P _)) = _
          rw [P.symm_apply_apply]
        rw [hV,show η.val*(a.val-(a.val-z.2/η.val)) = z.2 by field_simp; ring]
        rfl
      have hDeriv : HasFDerivAt G (Dg : (ℝ × ℝ) →L[ℝ] ℂ) (t,s) :=
        hCG.differentiableAt (by norm_num) |>.hasFDerivAt
      obtain ⟨U,q,hU,hxU,hUL,hEq,hq,hqS,q₀,hq₀,hq₀g⟩ :=
        exists_smooth_longitudinal_readout_of_affine_edge_phase e (hOn x) hh E₀ hnR hηR
          (hCG.of_le (by norm_num)) Dg hDeriv hNear
      exact ⟨U,q,hU,hxU,hUL,hEq,hq,Or.inl ⟨hqS,q₀,hq₀,hq₀g⟩⟩
  obtain ⟨m₀,hMeshes⟩ :=
    exists_eventually_piecewise_collarPolygon e hα hHalfBand hh hSep hNeg hLocalPhase
  have hSeam (t : S¹) : e.symm (t,0) = p (c (t,a)) := by
    have hA : (t,(0 : ℝ)) ∈ e.target := hHalfBand ⟨mem_univ _,neg_lt_zero.mpr hα,hα⟩
    rw [hTrack _ hA]
    change E₀ (p₀ (phase t).val + (η.val*(a.val-0)) • v t) = E₀ (p₀ (c (t,a)))
    have hm := hCMove t a
    change p₀ (c (t,a)) = p₀ (phase t).val + (η.val*a.val) • v t at hm
    rw [hm,sub_zero]
  have hInj : InjOn p V := by
    intro x hx y hy hxy
    have hEq : x.project.val = y.project.val := (F.chart f).injOn (hSource x.project.property)
      (hSource y.project.property) (E₀.injective hxy)
    have hx' : x ∈ range (MaterialCutOpen.ofInterior hA) :=
      (MaterialCutOpen.range_ofInterior hA).symm ▸ hx
    have hy' : y ∈ range (MaterialCutOpen.ofInterior hA) :=
      (MaterialCutOpen.range_ofInterior hA).symm ▸ hy
    obtain ⟨xx,rfl⟩ := hx'
    obtain ⟨yy,rfl⟩ := hy'
    exact congrArg (MaterialCutOpen.ofInterior hA) (Subtype.ext hEq)
  have hCV (t : S¹) (u : I) : c (t,u) ∈ V ↔ 0 < u := by
    refine ⟨fun hu ↦ ?_,hCP t u⟩
    by_contra! h
    have hu0 : u = 0 := le_antisymm h u.property.1
    have hb : (phase t).val ∉ V := by
      change (phase t).val ∈ Vᶜ
      rw [← hB]
      exact (phase t).property
    apply hb
    simpa only [hu0,hC0] using hu
  have hTrimOpen : IsOpen (c '' ((univ : Set S¹) ×ˢ Iio a)) := by
    have hClosed : IsClosed (c '' ((univ : Set S¹) ×ˢ Ici a)) :=
      (((isCompact_univ : IsCompact (univ : Set S¹)).prod isClosed_Ici.isCompact).image
        hC.continuous).isClosed
    have hEq : c '' ((univ : Set S¹) ×ˢ Iio a) =
        c '' ((univ : Set S¹) ×ˢ Iio (1 : I)) \ c '' ((univ : Set S¹) ×ˢ Ici a) := by
      rw [← image_sdiff hC.injective]
      congr 1
      ext u
      change (u.1 ∈ (univ : Set S¹) ∧ u.2 < a) ↔
        (u.1 ∈ (univ : Set S¹) ∧ u.2 < (1 : I)) ∧
          ¬ (u.1 ∈ (univ : Set S¹) ∧ a ≤ u.2)
      exact ⟨fun hu ↦ ⟨⟨hu.1,hu.2.trans ha₁⟩,fun hv ↦ (not_le_of_gt hu.2) hv.2⟩,
        fun hu ↦ ⟨hu.1.1,lt_of_not_ge (fun hv ↦ hu.2 ⟨hu.1.1,hv⟩)⟩⟩
    rw [hEq]
    exact hCO.sdiff hClosed
  refine ⟨m₀,a,η,c,v,ha,ha₁,hη,hC,hC0,E₀.continuous.comp hp₀,hInj,hTrimOpen,hCV,?_,
    ⟨q,fun b ↦ (hq b).trans (hSeam b)⟩,
    δ',α,h,e,hδ',hα,hh,?_,hTarget,hHalfBand,hTrack,hK,P',?_,hMeshes⟩
  · intro t u
    exact congrArg E₀ (hCMove t u)
  · have hsmall : η.val*(a.val+α) ≤ a.val+α :=
      mul_le_of_le_one_left (by change 0 ≤ α+α; linarith) η.property.2
    change η.val*(α+α) < δ'
    linarith
  · intro i
    refine ⟨(hP' i).1,(hP' i).2.1,?_⟩
    intro t s
    rw [(hP' i).2.2 (show (t.val,s) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)
      from ⟨t.property,mem_univ _⟩)]
    unfold closedEdgeInwardTrack closedEdgeInwardDirection
    rw [projIcc_of_mem _ t.property]
    change γ i t.val + s • v (P.symm (P (ℓ i t))) = _
    rw [P.symm_apply_apply]

omit hr hC2 j hCharts hMin [T2Space M] [FiniteDimensional ℝ E] in
/-- The original exact cover is recovered from the phase-retaining polygon. -/
public theorem HasParametrizedPhasePolygonsFrom.toHasPhasePolygon
    {n m₀ : ℕ} {γ : Fin n → ℝ → ℂ}
    {phase : S¹ ≃ₜ ↥(MaterialCutOpen.boundary (F.finalFace f))}
    (data : HasParametrizedPhasePolygonsFrom F f phase γ m₀) :
    HasPhasePolygon F f phase := by
  unfold HasParametrizedPhasePolygonsFrom at data
  unfold HasPhasePolygon
  intro X V p
  obtain ⟨a,η,c,v,ha,ha₁,hη,hC,hZero,hProject,hInj,hTrimOpen,hInterior,hMove,⟨q,hq⟩,δ,R,h,e,hδ,hR,hh,hBound,
    hTarget,hBand,hTrack,hK,P,hP,hMeshes⟩ := data
  obtain ⟨mesh⟩ := hMeshes m₀ le_rfl
  refine ⟨a,c,ha,ha₁,hC,hZero,⟨q,hq⟩,
    m₀,mesh.polygon,collarGraphInterpolation e mesh.height,mesh.embedded,?_,
    mesh.carrier,mesh.meet,mesh.fill.trans hK.symm,
    mesh.triangulation,mesh.finiteFaces,mesh.triangulation_space⟩
  intro t
  have ht : (t,(0 : ℝ)) ∈ e.target := hBand ⟨mem_univ _,neg_lt_zero.mpr hR,hR⟩
  change e.symm (t,(1-(1 : ℝ))*mesh.height t) = p (c (t,a))
  rw [sub_self,zero_mul,hTrack _ ht]
  simpa only [Prod.fst,Prod.snd,sub_zero] using (hMove t a).symm

public theorem exists_finalFace_polygon_of_regular_closed_phase
    (phase : S¹ ≃ₜ ↥(MaterialCutOpen.boundary (F.finalFace f)))
    {n : ℕ} (hn : 0 < n) (γ : Fin n → ℝ → ℂ) (W : Fin n → Set ℝ)
    (hW : ∀ i, IsOpen (W i)) (hIncl : ∀ i, Icc (0 : ℝ) 1 ⊆ W i)
    (hγ : ∀ i, ContDiffOn ℝ 2 (γ i) (W i))
    (hRegular : ∀ i x, x ∈ Icc (0 : ℝ) 1 → derivWithin (γ i) (Icc 0 1) x ≠ 0)
    (hRead : ∀ i (t : I), γ i t.val =
      F.chart f (phase ((((i.val : ℝ)+t.val)/(n : ℝ) : ℝ) : S¹)).val.project.val) :
    HasPhasePolygon F f phase := by
  obtain ⟨m₀,hPolygon⟩ := D.exists_eventually_parametrizedPhasePolygons_of_regular_closed_phase
    hr hC2 F j hCharts hMin f phase hn γ W hW hIncl hγ hRegular hRead
  exact hPolygon.toHasPhasePolygon

set_option maxHeartbeats 600000 in
/-- A single actual labelled cut boundary with closed regular physical
edge readouts produces the polygon, preserving all its directed phases. -/
public theorem exists_eventually_parametrizedPhasePolygons_of_regular_occurrences
    {J : Type*} [Finite J] [TopologicalSpace J] [DiscreteTopology J]
    (next : Equiv.Perm J) (H : SlitBoundaryOccurrence next ≃ₜ ↥(MaterialCutOpen.boundary (F.finalFace f)))
    (hOne : Nat.card (EdgeSideOrbit next) = 1)
    (hEdges : ∀ i : J, ∃ γ : ℝ → ℂ,
      (∀ t : I, γ t.val = F.chart f (H (slitBoundaryPoint next i t)).val.project.val) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 γ t ∧ deriv γ t ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ ∃ (order : Fin n ≃ J)
      (phase : S¹ ≃ₜ ↥(MaterialCutOpen.boundary (F.finalFace f))),
      (∀ i, order (finRotate n i) = next (order i)) ∧
      (∀ i (t : I), phase ((((i.val : ℝ)+t.val)/(n : ℝ) : ℝ) : S¹) =
        H (slitBoundaryPoint next (order i) t)) ∧
        ∃ (γ : Fin n → ℝ → ℂ) (m₀ : ℕ),
          (∀ i (t : I), γ i t.val =
            F.chart f (H (slitBoundaryPoint next (order i) t)).val.project.val) ∧
          HasParametrizedPhasePolygonsFrom F f phase γ m₀ := by
  let p (b : ↥(MaterialCutOpen.boundary (F.finalFace f))) := F.chart f b.val.project.val
  obtain ⟨n,hn,order,phase,hNext,hPhase,γ,W,hO,hIncl,hγ,hReg,hRead⟩ :=
    exists_normalized_regular_closed_material_phase next H hOne p hEdges
  obtain ⟨m₀,hPolygon⟩ := D.exists_eventually_parametrizedPhasePolygons_of_regular_closed_phase
    hr hC2 F j hCharts hMin f phase hn γ W hO hIncl hγ hReg hRead
  refine ⟨n,hn,order,phase,hNext,hPhase,γ,m₀,?_,hPolygon⟩
  intro i t
  exact (hRead i t).trans (congrArg p (hPhase i t))

set_option maxHeartbeats 600000 in
/-- A single actual labelled cut boundary with closed regular physical
edge readouts produces the polygon, preserving all its directed phases. -/
public theorem exists_finalFace_polygon_of_regular_occurrences
    {J : Type*} [Finite J] [TopologicalSpace J] [DiscreteTopology J]
    (next : Equiv.Perm J) (H : SlitBoundaryOccurrence next ≃ₜ ↥(MaterialCutOpen.boundary (F.finalFace f)))
    (hOne : Nat.card (EdgeSideOrbit next) = 1)
    (hEdges : ∀ i : J, ∃ γ : ℝ → ℂ,
      (∀ t : I, γ t.val = F.chart f (H (slitBoundaryPoint next i t)).val.project.val) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 γ t ∧ deriv γ t ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ ∃ (order : Fin n ≃ J)
      (phase : S¹ ≃ₜ ↥(MaterialCutOpen.boundary (F.finalFace f))),
      (∀ i, order (finRotate n i) = next (order i)) ∧
      (∀ i (t : I), phase ((((i.val : ℝ)+t.val)/(n : ℝ) : ℝ) : S¹) =
        H (slitBoundaryPoint next (order i) t)) ∧ HasPhasePolygon F f phase := by
  let p (b : ↥(MaterialCutOpen.boundary (F.finalFace f))) := F.chart f b.val.project.val
  obtain ⟨n,hn,order,phase,hNext,hPhase,γ,W,hO,hIncl,hγ,hReg,hRead⟩ :=
    exists_normalized_regular_closed_material_phase next H hOne p hEdges
  exact ⟨n,hn,order,phase,hNext,hPhase,
    D.exists_finalFace_polygon_of_regular_closed_phase hr hC2 F j hCharts hMin f phase
      hn γ W hO hIncl hγ hReg hRead⟩

end LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement
