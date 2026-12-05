module

public import LeanGeometry.Ilmanen1995.SharedEdgeGaussBonnet
public import LeanGeometry.Ilmanen1995.PositiveMovingFrame
public import LeanGeometry.Ilmanen1995.MaterialGaussTrace
public import LeanGeometry.Ilmanen1995.MaterialMeanCurvature
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Gauss–Bonnet for positively oriented faces in a single immersion chart -/

namespace LeanGeometry.Ilmanen1995

open Filter Function InnerProductGeometry MeasureTheory Set
open LeanGeometry.Huisken1990 (surfaceDensity)
open scoped BigOperators ContDiff InnerProductSpace Topology

local notation "Plane" => ℝ × ℝ
local notation "std" => Module.Basis.finTwoProd ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)
local notation "Δ" => standardCoordinateTriangle
local notation "I" => Icc (0 : ℝ) 1
local notation "I°" => Ioo (0 : ℝ) 1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise intrinsic Gauss curvature from the two extrinsic contractions
of the single immersed material chart. -/
@[expose] public noncomputable def planarImmersionGaussCurvature [FiniteDimensional ℝ E] (X : Plane → E) (z : Plane) : ℝ :=
  (‖chartMeanCurvatureVector X frame z‖ ^ 2 - chartSecondFundamentalSq X std z) / 2

/-- The conormal obtained by rotating the actual immersed unit tangent
in the positive Gram–Schmidt frame of the single chart. -/
@[expose] public noncomputable def planarImmersionPathConormal
    (X : Plane → E) (edge : ℝ → Plane) : ℝ → E :=
  orientedEdgeConormal (X ∘ edge)
    ((fun z ↦ fderiv ℝ X z (chartGramSchmidtFrame X 0 z)) ∘ edge)
    ((fun z ↦ fderiv ℝ X z (chartGramSchmidtFrame X 1 z)) ∘ edge)

private theorem std_coe : ⇑(std) = frame := by
  funext j
  fin_cases j <;> simp

private theorem continuous_planarImmersionGaussCurvature [FiniteDimensional ℝ E] (X : Plane → E)
    (hX : ContDiff ℝ 3 X) (hImm : ∀ z, Injective (fderiv ℝ X z)) :
    Continuous (planarImmersionGaussCurvature X) := by
  have hBasis (z : Plane) : LinearIndependent ℝ (fun i ↦ fderiv ℝ X z (std i)) :=
    (std).linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr (hImm z))
  have hA : Continuous (chartSecondFundamentalSq X std) :=
    continuous_iff_continuousAt.mpr fun z ↦
      continuousAt_chartSecondFundamentalSq (hX.contDiffAt.of_le (by decide)) std (hBasis z)
  have hH : Continuous (chartMeanCurvatureVector X frame) := by
    rw [← std_coe]
    exact continuous_iff_continuousAt.mpr fun z ↦
      continuousAt_chartMeanCurvatureVector (hX.contDiffAt.of_le (by decide)) std (hBasis z)
  exact ((hH.norm.pow 2).sub hA).div_const _

private theorem continuous_planar_surfaceDensity (X : Plane → E)
    (hX : ContDiff ℝ 1 X) : Continuous (surfaceDensity X frame) := by
  unfold surfaceDensity
  apply Real.continuous_sqrt.comp
  apply continuous_id.matrix_det.comp
  apply continuous_matrix
  intro i j
  exact ((hX.continuous_fderiv one_ne_zero).clm_apply continuous_const).inner
    ((hX.continuous_fderiv one_ne_zero).clm_apply continuous_const)

private theorem planar_area_isFiniteMeasureOnCompacts (X : Plane → E) (hX : ContDiff ℝ 1 X) :
    IsFiniteMeasureOnCompacts (volume.withDensity (coareaAreaDensity X univ)) := by
  constructor
  intro K hK
  rw [withDensity_apply _ hK.isClosed.measurableSet]
  obtain ⟨c,hc⟩ := hK.exists_bound_of_continuousOn
    (continuous_planar_surfaceDensity X hX).continuousOn
  calc
    (∫⁻ x in K, coareaAreaDensity X univ x) ≤
        ∫⁻ _ in K, ENNReal.ofReal c := by
      refine lintegral_mono_ae ((ae_restrict_mem hK.isClosed.measurableSet).mono ?_)
      intro x hx
      simp only [coareaAreaDensity, indicator_univ]
      exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hc x hx))
    _ = ENNReal.ofReal c * volume K := by rw [lintegral_const, Measure.restrict_apply_univ]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

private theorem injective_planar_coordinateTriangleEdge (j : Fin 3) :
    Injective (coordinateTriangleEdge j) := by
  intro x y h
  fin_cases j
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h
  · have h' : 1 - x = 1 - y := congrArg Prod.snd h
    linarith

private theorem planar_reversal_mem (t : ℝ) (ht : t ∈ I) : 1-t ∈ I :=
  ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩

/-- Exact reverse material parameters give opposite canonical conormals
at matched open-seam points. No condition is needed on the extensions
of the paths beyond the physical edge. -/
public theorem planarImmersionPathConormal_reverse
    {X : Plane → E} {p q : ℝ → Plane}
    (hRev : EqOn p (fun t ↦ q (1-t)) I) (hInj : InjOn q I)
    (hDiff : ∀ t ∈ I°, DifferentiableAt ℝ (X ∘ q) t)
    {s t : ℝ} (hs : s ∈ I°) (ht : t ∈ I°) (hPoint : p s = q t) :
    planarImmersionPathConormal X p s = -planarImmersionPathConormal X q t := by
  have hsI : s ∈ I := Ioo_subset_Icc_self hs
  have htI : t ∈ I := Ioo_subset_Icc_self ht
  have hsEq : 1-s = t := hInj (planar_reversal_mem s hsI) htI ((hRev hsI).symm.trans hPoint)
  have hNear : (X ∘ p) =ᶠ[𝓝 s] (fun x ↦ (X ∘ q) (1-x)) :=
    Filter.mem_of_superset (Ioo_mem_nhds hs.1 hs.2)
      (fun _ hx ↦ congrArg X (hRev (Ioo_subset_Icc_self hx)))
  have hPath : HasDerivAt (fun x : ℝ ↦ (X ∘ q) (1-x)) (- deriv (X ∘ q) t) s := by
    have h := (hDiff t ht).hasDerivAt
    rw [← hsEq] at h
    simpa only [neg_one_smul, hsEq, comp_def, id_eq] using
      h.scomp s ((hasDerivAt_id s).const_sub 1)
  have hDer := hNear.deriv_eq.trans hPath.deriv
  simp only [planarImmersionPathConormal, orientedEdgeConormal, hDer, comp_apply,
    hPoint, NormedSpace.normalize_neg, frameLeftTurn, inner_neg_left]
  module

/-- The induced boundary integral reads only the physical material arc.
Smooth extensions of its face parameter outside the closed interval may
vary without affecting its Gram–Schmidt conormal or its integrated curvature. -/
public theorem integral_planarImmersionPath_geodesic_eq_of_eqOn
    (X : Plane → E) {p q : ℝ → Plane} (he : EqOn p q I) :
    (∫ t in (0 : ℝ)..1, signedGeodesicEdgeDensity (X ∘ p) (planarImmersionPathConormal X p) t) =
      ∫ t in (0 : ℝ)..1, signedGeodesicEdgeDensity (X ∘ q) (planarImmersionPathConormal X q) t := by
  rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have h (s : ℝ) (hs : s ∈ I°) : (X ∘ p) =ᶠ[𝓝 s] (X ∘ q) :=
    Filter.mem_of_superset (Ioo_mem_nhds hs.1 hs.2)
      (fun _ hu ↦ congrArg X (he (Ioo_subset_Icc_self hu)))
  have hT : (fun u ↦ NormedSpace.normalize (deriv (X ∘ p) u)) =ᶠ[𝓝 t]
      (fun u ↦ NormedSpace.normalize (deriv (X ∘ q) u)) :=
    Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2)
      (fun s hs ↦ congrArg NormedSpace.normalize (h s hs).deriv_eq)
  simp only [signedGeodesicEdgeDensity, geodesicCurvature, curveCurvatureVector,
    planarImmersionPathConormal, orientedEdgeConormal, comp_apply, (h t ht).deriv_eq, hT.deriv_eq,
    he (Ioo_subset_Icc_self ht)]

variable [FiniteDimensional ℝ E]
variable {T EI EB VI VB : Type*} [Fintype T] [Fintype EI] [Fintype EB] [Fintype VI] [Fintype VB]

/-- The shared-edge Gauss–Bonnet theorem in a single global planar
immersion chart. It uses the Gram measure, the actual curvature of
the immersion and its moving frame. Opposite conormals follow from
exact reversal of the material seams. The geometric cover, edge
occurrences and the vertex angle sums are the mesh inputs. -/
public theorem integral_planarImmersion_gauss_add_edges_eq_euler
    (X : Plane → E) (hX : ContDiff ℝ 3 X) (hImm : ∀ z, Injective (fderiv ℝ X z))
    (q : T → Plane → Plane) (hq : ∀ i, ContDiff ℝ 2 (q i))
    (hqInj : ∀ i, InjOn (q i) Δ)
    (hPos : ∀ i, ∀ z ∈ Δ, 0 < (std).det (fun j ↦ fderiv ℝ (q i) z (frame j)))
    (hDisjoint : Pairwise (Disjoint on fun i ↦ q i '' interior Δ))
    (cut : Set Plane) (hInside : cut ⊆ ⋃ i, q i '' Δ)
    (hRemoved : (⋃ i, q i '' Δ) \ cut ⊆ ⋃ i, q i '' frontier Δ)
    (sides : T × Fin 3 ≃ (EI × Fin 2) ⊕ EB)
    (tail : EB → VB) (hTail : ∀ v : VB, ∃! e, tail e = v)
    (vertex : T × Fin 3 → VI ⊕ VB) :
    let edge (c : T × Fin 3) := q c.1 ∘ coordinateTriangleEdge c.2
    let angles (c : T × Fin 3) := angle (-(deriv (X ∘ edge c) 1)) (deriv (X ∘ edge (c.1,c.2+1)) 0)
    (∀ e : EI,
      EqOn (edge (sides.symm (Sum.inl (e,1)))) (fun t ↦ edge (sides.symm (Sum.inl (e,0))) (1-t)) I) →
    (∀ v : VI, vertexAngleSum vertex angles (Sum.inl v) = 2 * Real.pi) →
    (∀ v : VB, vertexAngleSum vertex angles (Sum.inr v) = Real.pi) →
    (∫ x in cut, planarImmersionGaussCurvature X x ∂(volume.withDensity (coareaAreaDensity X univ))) +
      (∑ e : EB, ∫ s in (0 : ℝ)..1,
        signedGeodesicEdgeDensity (X ∘ edge (sides.symm (Sum.inr e)))
          (planarImmersionPathConormal X (edge (sides.symm (Sum.inr e)))) s) =
      2 * Real.pi * ((Fintype.card VI : ℝ) + Fintype.card VB -
        Fintype.card EI - Fintype.card EB + Fintype.card T) := by
  intro edge angles hSeam hIntFan hBdFan
  let μ := volume.withDensity (coareaAreaDensity X univ)
  let _ : IsFiniteMeasureOnCompacts μ := planar_area_isFiniteMeasureOnCompacts X (hX.of_le (by decide))
  let P := chartGramSchmidtFrame X
  have hP (j : Fin 2) : ContDiff ℝ 2 (P j) :=
    contDiffOn_univ.mp (contDiffOn_chartGramSchmidtFrame
      (U := (univ : Set Plane)) isOpen_univ hX.contDiffOn (fun z _ ↦ hImm z) j)
  have hOrthonormal (z : Plane) : Orthonormal ℝ (fun j ↦ fderiv ℝ X z (P j z)) :=
    orthonormal_chartGramSchmidtFrame (hImm z)
  have hLI (z : Plane) : LinearIndependent ℝ (fun j ↦ P j z) :=
    (hOrthonormal z).linearIndependent.of_comp (fderiv ℝ X z).toLinearMap
  have hDim : Fintype.card (Fin 2) = Module.finrank ℝ Plane := by
    simp [Module.finrank_prod]
  let b (z : Plane) := basisOfLinearIndependentOfCardEqFinrank (hLI z) hDim
  have hB (z : Plane) : (b z : Fin 2 → Plane) = fun j ↦ P j z :=
    coe_basisOfLinearIndependentOfCardEqFinrank (hLI z) hDim
  have hVal (z : Plane) : (∀ j, P j z = b z j) ∧
      Orthonormal ℝ (fun j ↦ fderiv ℝ X z (P j z)) ∧ 0 < (b z).det std := by
    have hStd : 0 < (std).det (b z) := by
      rw [hB]
      exact det_chartGramSchmidtFrame_pos (hImm z)
    have hOne : (std).det (b z) * (b z).det std = 1 := by
      rw [Module.Basis.det_mul_det, Module.Basis.det_self]
    exact ⟨fun j ↦ (congrFun (hB z) j).symm,hOrthonormal z,
      pos_of_mul_pos_right (hOne ▸ zero_lt_one) hStd.le⟩
  let a (_ : T) := OpenPartialHomeomorph.refl Plane
  let p (_ : T) : Plane → Plane := id
  have hp (i : T) : Measurable (p i) := measurable_id
  have hInv (i : T) : EqOn (p i) (a i).symm (a i).target := fun _ _ ↦ rfl
  have hFChart (i : T) : EqOn X (X ∘ p i) (a i).target := fun _ _ ↦ rfl
  have hμ (i : T) : μ.restrict (a i).source =
      (volume.withDensity (coareaAreaDensity X (a i).target)).map (p i) := by
    change μ.restrict univ = μ.map id
    rw [Measure.restrict_univ, Measure.map_id]
  have hImage (i : T) : MapsTo (q i) Δ (a i).target := fun _ _ ↦ mem_univ _
  have hPositive (i : T) (z : Plane) (hz : z ∈ Δ) :
      0 < (b (q i z)).det (fun j ↦ fderiv ℝ (q i) z (frame j)) := by
    let v := fun j ↦ fderiv ℝ (q i) z (frame j)
    have hEq : (b (q i z)).det v = (b (q i z)).det std * (std).det v := by
      simpa only [smul_apply, smul_eq_mul] using
        DFunLike.congr_fun ((b (q i z)).det.eq_smul_basis_det std) v
    rw [hEq]
    exact mul_pos (hVal (q i z)).2.2 (hPos i z hz)
  have hCurvature (z : Plane) :
      planarImmersionGaussCurvature X z =
        chartCurvatureNumerator (inducedChartMetric X) z (b z) := by
    have hOrtho : Orthonormal ℝ (fun j ↦ fderiv ℝ X z (b z j)) := by
      simpa only [(hVal z).1] using (hVal z).2.1
    have h := chart_mean_sq_sub_secondFundamentalSq_eq_twice_intrinsic_curvature
      hX.contDiffAt std (b z) hOrtho
    rw [std_coe] at h
    simp only [planarImmersionGaussCurvature, std_coe]
    linarith only [h]
  have hK := continuous_planarImmersionGaussCurvature X hX hImm
  have hResult := integral_gauss_add_boundary_eq_euler_of_positive_triangles_shared_edges
    μ X a p hp hInv (fun _ : T ↦ X) (fun _ ↦ hX) hFChart hμ q hq hqInj
    hImage hDisjoint cut hInside hRemoved (fun _ : T ↦ b) (fun _ : T ↦ P)
    (fun _ j ↦ hP j)
    (fun _ z _ ↦ (hVal z).1) (fun _ _ _ ↦ Filter.Eventually.of_forall fun y ↦ (hVal y).2.1)
    hPositive (planarImmersionGaussCurvature X) hK.measurable hK.continuousOn
    (fun _ z _ ↦ hCurvature z) sides tail hTail vertex
  apply hResult _ hIntFan hBdFan
  intro e
  let c := sides.symm (Sum.inl (e,0))
  let d := sides.symm (Sum.inl (e,1))
  have hRev : EqOn (edge d) (fun t ↦ edge c (1-t)) I := hSeam e
  have hEdgeInj : InjOn (edge c) I := by
    intro s hs t ht he
    exact injective_planar_coordinateTriangleEdge c.2 (hqInj c.1
      (coordinateTriangleEdge_mem c.2 hs) (coordinateTriangleEdge_mem c.2 ht) he)
  change edge d '' I = edge c '' I ∧
    (edge d 0 = edge c 1 ∧ edge d 1 = edge c 0) ∧
    ∀ s ∈ I°, ∀ t ∈ I°, edge d s = edge c t →
      orientedEdgeConormal (X ∘ edge d)
          ((fun z ↦ fderiv ℝ X z (P 0 z)) ∘ edge d)
          ((fun z ↦ fderiv ℝ X z (P 1 z)) ∘ edge d) s =
      -orientedEdgeConormal (X ∘ edge c)
          ((fun z ↦ fderiv ℝ X z (P 0 z)) ∘ edge c)
          ((fun z ↦ fderiv ℝ X z (P 1 z)) ∘ edge c) t
  constructor
  · apply subset_antisymm
    · rintro _ ⟨t,ht,rfl⟩
      exact ⟨1-t,planar_reversal_mem t ht,(hRev ht).symm⟩
    · rintro _ ⟨t,ht,rfl⟩
      exact ⟨1-t,planar_reversal_mem t ht,by simpa using hRev (planar_reversal_mem t ht)⟩
  constructor
  · exact ⟨by simpa using hRev (show (0:ℝ) ∈ I by norm_num),
           by simpa using hRev (show (1:ℝ) ∈ I by norm_num)⟩
  · intro s hs t ht he
    have hSmooth (i : T × Fin 3) : ContDiff ℝ 1 (X ∘ edge i) :=
      (hX.of_le (by decide)).comp (((hq i.1).of_le (by decide)).comp (contDiff_coordinateTriangleEdge i.2))
    exact planarImmersionPathConormal_reverse (X := X) hRev hEdgeInj
        (fun u _ ↦ (hSmooth c).differentiable_one u) hs ht he

end LeanGeometry.Ilmanen1995
