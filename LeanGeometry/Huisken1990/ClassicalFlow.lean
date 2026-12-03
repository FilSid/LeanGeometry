module

public import LeanGeometry.Huisken1990.AtlasFlow
public import LeanGeometry.Huisken1990.ManifoldCoordinates
public import LeanGeometry.Huisken1990.MaterialGradient
public import Mathlib.Geometry.Manifold.Immersion
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! # Signed classical hypersurface flows

The domain is a native smooth manifold without boundary. Normality and the
trace defining scalar mean curvature are stated on its tangent spaces. No
measure, partition of unity, choice of charts, or integral law is flow data.
-/

namespace LeanGeometry.Huisken1990
open Set Filter Function Topology MeasureTheory
open scoped Manifold ContDiff InnerProductSpace

noncomputable section
local notation "V(" n ")" => EuclideanSpace ℝ (Fin n)
local notation "I(" n ")" => 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
local notation "X(" n ")" => (Fin n → ℝ)
local notation "D(" n ")" => 𝓘(ℝ, Fin n → ℝ)

/-- The manifold differential of a map into a vector space, in the canonical
identification of its target tangent fiber with the ambient vector space. -/
@[expose] public def ambientDifferential {n : ℕ} {P E : Type*} [TopologicalSpace P]
    [ChartedSpace V(n) P] [NormedAddCommGroup E] [NormedSpace ℝ E] (F : P → E) (p : P) :
    TangentSpace I(n) p →L[ℝ] E :=
  (NormedSpace.fromTangentSpace (F p)).toContinuousLinearMap.comp (mfderiv I(n) 𝓘(ℝ, E) F p)

/-- In a material tangent basis, the signed curvature is the trace of
the differential of the outer unit normal against the inverse Gram dual
of the immersed tangent vectors. Smoothness is local on the open time set.
The speed is the ordinary flow for k=0 and the rescaled velocity for k=1. -/
public structure SmoothHypersurfaceFlow (n : ℕ) (P : Type*) [TopologicalSpace P]
    [ChartedSpace V(n) P] [IsManifold I(n) ∞ P] (U : Set ℝ) (k : ℝ) where
  position : ℝ × P → V(n+1)
  normal : ℝ × P → V(n+1)
  mean : ℝ × P → ℝ
  smooth_position : ContMDiffOn (𝓘(ℝ, ℝ).prod I(n)) I(n+1) ∞ position (U ×ˢ univ)
  smooth_normal : ContMDiffOn (𝓘(ℝ, ℝ).prod I(n)) I(n+1) ∞ normal (U ×ˢ univ)
  smooth_mean : ContMDiffOn (𝓘(ℝ, ℝ).prod I(n)) 𝓘(ℝ, ℝ) ∞ mean (U ×ˢ univ)
  immersion : ∀ t ∈ U, Manifold.IsImmersion I(n) I(n+1) ∞ (fun p ↦ position (t,p))
  unit : ∀ t ∈ U, ∀ p, ‖normal (t,p)‖ = 1
  perpendicular : ∀ t ∈ U, ∀ p v,
    ⟪ambientDifferential (n := n) (fun q ↦ position (t,q)) p v, normal (t,p)⟫_ℝ = 0
  trace_mean : ∀ t ∈ U, ∀ p (b : Module.Basis (Fin n) ℝ (TangentSpace I(n) p)),
    mean (t,p) = ∑ i, ⟪dualTangent
      (fun j ↦ ambientDifferential (n := n) (fun q ↦ position (t,q)) p (b j)) i,
      ambientDifferential (n := n) (fun q ↦ normal (t,q)) p (b i)⟫_ℝ
  velocity : ∀ t ∈ U, ∀ p, HasDerivAt (fun r ↦ position (r,p))
    (k • position (t,p) - mean (t,p) • normal (t,p)) t

variable {n : ℕ} {P : Type*} [TopologicalSpace P] [ChartedSpace V(n) P]
  [IsManifold I(n) ∞ P] {U : Set ℝ} {k : ℝ}

omit [IsManifold I(n) ∞ P] in
private theorem smooth_pullback {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : ℝ × P → A} {c : X(n) → P} (hU : IsOpen U)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I(n)) 𝓘(ℝ, A) ∞ f (U ×ˢ univ))
    (hc : ContMDiff D(n) I(n) ∞ c) {t : ℝ} (ht : t ∈ U) (x : X(n)) :
    ContDiffAt ℝ ∞ (fun z : ℝ × X(n) ↦ f (z.1,c z.2)) (t,x) := by
  have h := (hf.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨ht,trivial⟩)).comp
    (t,x) ((contMDiff_id.prodMap hc).contMDiffAt)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact contMDiffAt_iff_contDiffAt.mp h

omit [IsManifold I(n) ∞ P] in
private theorem slice_smooth {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : ℝ × P → A} (hU : IsOpen U)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I(n)) 𝓘(ℝ, A) ∞ f (U ×ˢ univ))
    {t : ℝ} (ht : t ∈ U) : ContMDiff I(n) 𝓘(ℝ, A) ∞ (fun p ↦ f (t,p)) := by
  intro p
  exact (hf.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨ht,trivial⟩)).comp
    p (contMDiffAt_const.prodMk contMDiffAt_id)

omit [IsManifold I(n) ∞ P] in
private theorem chart_tangent_bijective {c : X(n) → P} (hc : ContMDiff D(n) I(n) ∞ c)
    (ho : IsOpenEmbedding c) {u : P → X(n)} (hl : LeftInverse u c)
    (hu : ContMDiffOn I(n) D(n) ∞ u (range c)) (x : X(n)) :
    Bijective (mfderiv D(n) I(n) c x) := by
  have h := mfderiv_comp x
    ((hu.contMDiffAt (ho.isOpen_range.mem_nhds (mem_range_self x))).mdifferentiableAt (by simp))
    (hc.contMDiffAt.mdifferentiableAt (by simp))
  have hid : u ∘ c = id := funext hl
  have hi : Injective (mfderiv D(n) I(n) c x) := by
    intro v w he
    have h' := congrArg (mfderiv I(n) D(n) u (c x)) he
    change (mfderiv I(n) D(n) u (c x)).comp (mfderiv D(n) I(n) c x) v =
      (mfderiv I(n) D(n) u (c x)).comp (mfderiv D(n) I(n) c x) w at h'
    rw [← h] at h'
    simp only [mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at h'
    have eq := (NormedSpace.fromTangentSpace ((u ∘ c) x)).symm.injective h'
    rw [hid, fderiv_id] at eq
    exact (NormedSpace.fromTangentSpace x).injective eq
  refine ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (mfderiv D(n) I(n) c x).toLinearMap) ?_).mp hi⟩
  change Module.finrank ℝ X(n) = Module.finrank ℝ V(n)
  simp

/-- A regular material coordinate basis gives the three spatial facts used
in the local integration proof, and its coordinate trace computes H. -/
public theorem SmoothHypersurfaceFlow.chart_geometry (A : SmoothHypersurfaceFlow n P U k)
    (hU : IsOpen U) {t : ℝ} (ht : t ∈ U) {c : X(n) → P} (hc : ContMDiff D(n) I(n) ∞ c)
    (ho : IsOpenEmbedding c) {u : P → X(n)} (hl : LeftInverse u c)
    (hu : ContMDiffOn I(n) D(n) ∞ u (range c)) (x : X(n)) :
    let F := fun y ↦ A.position (t,c y)
    let N := fun y ↦ A.normal (t,c y)
    let e := fun i : Fin n ↦ Pi.single i (1 : ℝ)
    let v := fun i ↦ fderiv ℝ F x (e i)
    Injective (fderiv ℝ F x) ∧ LinearIndependent ℝ v ∧ (∀ i, ⟪v i, N x⟫_ℝ = 0) ∧
      Submodule.span ℝ (insert (N x) (range v)) = ⊤ ∧
      A.mean (t,c x) = spatialChartMeanCurvature F N e x := by
  intro F N e v
  let T := NormedSpace.fromTangentSpace (𝕜 := ℝ) x
  let Dc := (mfderiv D(n) I(n) c x).comp T.symm.toContinuousLinearMap
  have hbij : Bijective Dc := (chart_tangent_bijective hc ho hl hu x).comp T.symm.bijective
  let B := (Pi.basisFun ℝ (Fin n)).map (LinearEquiv.ofBijective Dc.toLinearMap hbij)
  have hF := mfderiv_comp x ((slice_smooth hU A.smooth_position ht).mdifferentiable (by simp) _)
    (hc.mdifferentiable (by simp) x)
  have hN := mfderiv_comp x ((slice_smooth hU A.smooth_normal ht).mdifferentiable (by simp) _)
    (hc.mdifferentiable (by simp) x)
  have dF : ∀ w, fderiv ℝ F x w = ambientDifferential (n := n) (fun p ↦ A.position (t,p)) (c x) (Dc w) := by
    intro w
    have h' := DFunLike.congr_fun hF (T.symm w)
    rw [mfderiv_eq_fderiv] at h'
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (A.position (t,c x))).symm.injective
    simpa only [F, N, Function.comp_def, T, Dc, ambientDifferential, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.symm_apply_apply] using h'
  have dN : ∀ w, fderiv ℝ N x w = ambientDifferential (n := n) (fun p ↦ A.normal (t,p)) (c x) (Dc w) := by
    intro w
    have h' := DFunLike.congr_fun hN (T.symm w)
    rw [mfderiv_eq_fderiv] at h'
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (A.normal (t,c x))).symm.injective
    simpa only [F, N, Function.comp_def, T, Dc, ambientDifferential, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.symm_apply_apply] using h'
  have hi : Injective (fderiv ℝ F x) := by
    intro v w h
    rw [dF, dF] at h
    exact hbij.1 ((A.immersion t ht).mfderiv_injective (by simp) _
      ((NormedSpace.fromTangentSpace (A.position (t,c x))).injective h))
  have hli : LinearIndependent ℝ v := by
    simpa [v, e, Pi.basisFun_apply, Function.comp_def] using
      (Pi.basisFun ℝ (Fin n)).linearIndependent.map' (fderiv ℝ F x).toLinearMap (LinearMap.ker_eq_bot.mpr hi)
  have hperp (i) : ⟪v i, N x⟫_ℝ = 0 := by
    change ⟪fderiv ℝ F x (e i), _⟫_ℝ = 0
    rw [dF]
    exact A.perpendicular _ ht _ _
  refine ⟨hi, hli, hperp, ?_, ?_⟩
  · have h0 : N x ∉ Submodule.span ℝ (range v) := by
      intro hm
      have hp : Submodule.span ℝ (range v) ≤ LinearMap.ker (innerSL ℝ (N x)).toLinearMap :=
        Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact (real_inner_comm ..).trans (hperp i))
      have hn : ⟪N x,N x⟫_ℝ = 0 := hp hm
      change ⟪A.normal (t,c x), A.normal (t,c x)⟫_ℝ = 0 at hn
      rw [real_inner_self_eq_norm_sq, A.unit _ ht] at hn
      norm_num at hn
    rw [← Fin.range_cons]
    exact (linearIndependent_finCons.mpr ⟨hli,h0⟩).span_eq_top_of_card_eq_finrank' (by simp)
  · have hb (i : Fin n) : B i = Dc (e i) := by
      change Dc ((Pi.basisFun ℝ (Fin n)) i) = _
      rw [Pi.basisFun_apply]
    simpa only [hb, spatialChartMeanCurvature, dF, dN] using A.trace_mean t ht (c x) B

/-- A finite smooth coordinate cover of the material manifold. Its construction
is independent of the immersion, time, and choice of reference measure. -/
public structure SmoothMaterialCover (n : ℕ) (P : Type*) [TopologicalSpace P]
    [ChartedSpace V(n) P] [MeasurableSpace P] where
  count : ℕ
  coords : MaterialCoordinates count n P
  open_chart : ∀ i, IsOpenEmbedding (coords.chart i)
  smooth_chart : ∀ i, ContMDiff D(n) I(n) ∞ (coords.chart i)
  smooth_inverse : ∀ i, ∃ z : P → X(n), LeftInverse z (coords.chart i) ∧
    ContMDiffOn I(n) D(n) ∞ z (range (coords.chart i))

/-- Choose one material cover, once for every slice of every flow on P. -/
public def classicalMaterialCover (n : ℕ) (P : Type*) [TopologicalSpace P]
    [ChartedSpace V(n) P] [IsManifold I(n) ∞ P] [CompactSpace P]
    [MeasurableSpace P] [BorelSpace P] : SmoothMaterialCover n P := by
  let h := exists_materialCoordinates (n := n) (P := P)
  exact ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.1,
    h.choose_spec.choose_spec.2.1, h.choose_spec.choose_spec.2.2⟩

namespace SmoothHypersurfaceFlow

variable (A : SmoothHypersurfaceFlow n P U k)

private theorem exists_frame {v : V(n+1)} (hv : ‖v‖ = 1) :
    ∃ b : OrthonormalBasis (Fin (n+1)) ℝ V(n+1), b 0 = v := by
  let S : Set (Fin (n+1)) := {0}
  let w : Fin (n+1) → V(n+1) := fun _ ↦ v
  have ho : Orthonormal ℝ (S.domRestrict w) := by
    refine ⟨fun _ ↦ hv, ?_⟩
    intro i j hij
    exact (hij (Subtype.ext (i.property.trans j.property.symm))).elim
  obtain ⟨b,hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b,hb 0 rfl⟩

/-- Only the first vector of the completion is differentiated. On the time
domain it agrees with the given smooth unit normal. -/
public def normalFrame (t : ℝ) (p : P) : OrthonormalBasis (Fin (n+1)) ℝ V(n+1) := by
  classical
  exact if h : t ∈ U then (exists_frame (A.unit t h p)).choose
    else EuclideanSpace.basisFun _ _

public theorem normalFrame_zero {t : ℝ} (ht : t ∈ U) (p : P) :
    A.normalFrame t p 0 = A.normal (t,p) := by
  simp only [normalFrame, dite_eq_left ht]
  exact (exists_frame (A.unit t ht p)).choose_spec

variable [MeasurableSpace P] (B : SmoothMaterialCover n P)

public theorem smooth_chart_position (hU : IsOpen U) {t : ℝ} (ht : t ∈ U) (i : Fin B.count) :
    ContDiff ℝ ∞ ((fun p ↦ A.position (t,p)) ∘ B.coords.chart i) :=
  ((slice_smooth hU A.smooth_position ht).comp (B.smooth_chart i)).contDiff

public theorem smooth_chart_normal (hU : IsOpen U) {t : ℝ} (ht : t ∈ U) (i : Fin B.count) :
    ContDiff ℝ ∞ ((fun p ↦ A.normal (t,p)) ∘ B.coords.chart i) :=
  ((slice_smooth hU A.smooth_normal ht).comp (B.smooth_chart i)).contDiff

public theorem smooth_material_position (hU : IsOpen U) {t : ℝ} (ht : t ∈ U)
    (i : Fin B.count) (x : X(n)) :
    ContDiffAt ℝ ∞ (fun z : ℝ × X(n) ↦ A.position (z.1,B.coords.chart i z.2)) (t,x) :=
  smooth_pullback hU A.smooth_position (B.smooth_chart i) ht x

public theorem spatial_geometry (hU : IsOpen U) {t : ℝ} (ht : t ∈ U)
    (i : Fin B.count) (x : X(n)) :
    let F := (fun p ↦ A.position (t,p)) ∘ B.coords.chart i
    let N := (fun p ↦ A.normal (t,p)) ∘ B.coords.chart i
    let e := fun j : Fin n ↦ Pi.single j (1 : ℝ)
    let v := fun j ↦ fderiv ℝ F x (e j)
    Injective (fderiv ℝ F x) ∧ LinearIndependent ℝ v ∧ (∀ j, ⟪v j, N x⟫_ℝ = 0) ∧
      Submodule.span ℝ (insert (N x) (range v)) = ⊤ ∧
      A.mean (t,B.coords.chart i x) = spatialChartMeanCurvature F N e x := by
  obtain ⟨u, hl, hu⟩ := B.smooth_inverse i
  exact A.chart_geometry hU ht (B.smooth_chart i) (B.open_chart i) hl hu x

public theorem density_pos (hU : IsOpen U) {t : ℝ} (ht : t ∈ U)
    (i : Fin B.count) (x : X(n)) :
    0 < B.coords.density (fun p ↦ A.position (t,p)) i x :=
  Real.sqrt_pos.mpr (Matrix.posDef_gram_of_linearIndependent (A.spatial_geometry B hU ht i x).2.1).det_pos

/-- Induced area is a measure on the material manifold. In each chart its
Lebesgue density is the square root of the pullback Gram determinant. -/
@[expose] public def inducedArea [CompactSpace P] [BorelSpace P] (t : ℝ) : Measure P :=
  (classicalMaterialCover n P).coords.inducedMeasure (fun p ↦ A.position (t,p))

public theorem material_velocity (hU : IsOpen U) {t : ℝ} (ht : t ∈ U)
    (i : Fin B.count) (x : X(n)) :
    let f := fun z : ℝ × X(n) ↦ A.position (z.1,B.coords.chart i z.2)
    (fun z ↦ fderiv ℝ f z (1,0)) =ᶠ[𝓝 (t,x)] fun z ↦ k • f z -
      A.mean (z.1,B.coords.chart i z.2) • A.normalFrame z.1 (B.coords.chart i z.2) 0 := by
  intro f
  filter_upwards [(hU.prod isOpen_univ).mem_nhds (show (t,x) ∈ U ×ˢ univ from ⟨ht,trivial⟩)]
    with z hz
  have hd := (A.smooth_material_position B hU hz.1 i z.2).differentiableAt (by simp)
  have hline : HasDerivAt (fun r : ℝ ↦ (r,z.2)) (1,0) z.1 :=
    (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
  have hh := hd.hasFDerivAt.comp_hasDerivAt z.1 hline
  rw [A.normalFrame_zero hz.1]
  simpa only [f, Function.comp_def] using hh.unique (A.velocity z.1 hz.1 (B.coords.chart i z.2))

public theorem material_normal_differentiable (hU : IsOpen U) {t : ℝ} (ht : t ∈ U)
    (i : Fin B.count) (x : X(n)) : DifferentiableAt ℝ
      (fun z : ℝ × X(n) ↦ A.normalFrame z.1 (B.coords.chart i z.2) 0) (t,x) := by
  apply ((smooth_pullback hU A.smooth_normal (B.smooth_chart i) ht x).differentiableAt
    (by simp)).congr_of_eventuallyEq
  filter_upwards [(hU.prod isOpen_univ).mem_nhds (show (t,x) ∈ U ×ˢ univ from ⟨ht,trivial⟩)]
    with z hz using A.normalFrame_zero hz.1 _

public theorem material_mean_differentiable (hU : IsOpen U) {t : ℝ} (ht : t ∈ U)
    (i : Fin B.count) (x : X(n)) : DifferentiableAt ℝ
      (fun z : ℝ × X(n) ↦ A.mean (z.1,B.coords.chart i z.2)) (t,x) :=
  (smooth_pullback hU A.smooth_mean (B.smooth_chart i) ht x).differentiableAt (by simp)

end SmoothHypersurfaceFlow
end
end LeanGeometry.Huisken1990
