module

public import LeanGeometry.Ilmanen1995.SlicewiseArea
public import LeanGeometry.Ilmanen1995.SlicewiseIntegralCurvature
public import Mathlib.Data.EReal.Operations
import LeanGeometry.Ilmanen1995.CurvatureSliceZoomTransport
import all LeanGeometry.Ilmanen1995.ProperAnnularKernel
import all LeanGeometry.Ilmanen1995.SlicewiseCylinderEnergy
import all LeanGeometry.Ilmanen1995.SlicewiseIntegralCurvature
import all LeanGeometry.Ilmanen1995.SlicewiseNativeGeometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Ilmanen (1995), Theorem 4 — Integral Curvature Estimate with Unrestricted Genus

This module completes Ilmanen (1995), Theorem 4, equation (11) (pp. 6, 11) for
slicewise proper smooth mean curvature flows of 2-manifolds without any
finiteness restriction on the genus of `M`:

1. On individual slices, the regular-ball Gauss–Bonnet and annular absorption
   estimates only require a bound on the local doubled-ball genus
   `materialTwiceCappedGenus ∞ ((fun x ↦ F (s, x)) ⁻¹' Metric.ball y (2 * r))`,
   rather than on the global genus `materialTwiceCappedGenus ∞ (univ : Set M)`.
   Consequently, even when `M` has infinite global genus, any spacetime cylinder
   `B_r(y) × [t - r², t)` with finite doubled-ball cylinder genus
   `⨆ s ∈ Ico (t - r²) t, materialTwiceCappedGenus ∞ (F_s⁻¹(B_{2r}(y))) ≠ ⊤`
   has finite, `IntervalIntegrable` real curvature energy satisfying (11).
2. Without any finiteness hypothesis on local or global genus, both the strong
   (`ε = 0`) extended nonnegative inequality in `ℝ≥0∞` and the signed
   all-parameter equation (11) in `EReal` for every `ε > 0` hold unconditionally
   in terms of `(g2 : ℝ≥0∞)` and `((g2 : ℝ≥0∞) : EReal)`, avoiding the false
   `(⊤ : ℕ∞).toNat = 0` truncation.
3. Combining with `smoothFlowArea_eq_lintegral_fiber_card` gives the verbatim
   global-(6) version across all cylinders `B_r(y) × [t - r², t) ⊆ E × [0, T)`.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Huisken1990
open scoped ContDiff ENNReal Manifold Topology

universe u

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

section LocalAnnularSlice

namespace ProperImmersedSurfaceSlice

/-- Regular-ball curvature upper bound using only a genus bound on the local
preimage `S.position ⁻¹' Metric.ball y R` rather than on `univ`. -/
public theorem RadialCoareaKernel.ae_regularBall_curvature_upper_bound_local
    {M : Type u} {E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {S : ProperImmersedSurfaceSlice M E} {y : E} (K : S.RadialCoareaKernel y 1)
    {n : ℕ∞ω} (hn : n ≠ 0) [IsManifold IP n M] {R : ℝ}
    (hSmooth : ∀ j, ContDiffOn ℝ 3 (S.position ∘ S.inverse j) (S.charts j).target)
    (hρ : ContMDiff IP IR n (fun x ↦ ‖S.position x - y‖ ^ 2))
    {G : ℕ} (hG : materialTwiceCappedGenus n (S.position ⁻¹' Metric.ball y R) ≤ (G : ℕ∞)) :
    ∀ᵐ u ∂(volume.restrict (Ioo (1 : ℝ) R)),
      (∫ x in S.position ⁻¹' Metric.closedBall y u, S.secondFundamentalSq x ∂S.area) ≤
        (∫ x in S.position ⁻¹' Metric.closedBall y u, ‖S.meanCurvature x‖ ^ 2 ∂S.area) +
          (8 * Real.pi * ((G : ℝ) / 2) -
            8 * Real.pi * ((ConnectedComponents.mk '' (S.position ⁻¹' Metric.ball y 1)).ncard : ℝ)) +
          4 * ∫ x, S.radialCurvatureMajorant y K.gradient x ∂K.exteriorSlice u := by
  classical
  filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet (Ioo (1 : ℝ) R) from measurableSet_Ioo),
    ae_restrict_of_ae (s := Ioo (1 : ℝ) R) (K.ae_regularBallInputs hn hρ),
    K.ae_integrable_radialCurvatureMajorant (R := R)] with r hr hReg hMajorant
  obtain ⟨hFull, hChart, hLevel⟩ := hReg hr.1
  obtain ⟨P, D, F, A, k, path, d, C, EI, EB, mesh, kg, hP, hB, _, hCount, hGcut, hkg, hInt,
    hCover, hRead, hEq⟩ :=
    S.exists_regularBall_component_curvatureIdentity_exterior y K hn hr.1 hr.2 hFull
      hChart hSmooth hρ hLevel hG
  let _ := mesh.finiteBoundarySide C
  let side : EB → C.Triangle × Fin 3 := fun e ↦ mesh.sides.symm (.inr e)
  have hEdge (e : EB) : MapsTo (C.materialEdge (side e)) (Ioo (0 : ℝ) 1)
      (S.position ⁻¹' Metric.sphere y r) := by
    intro t ht
    have ht' : C.materialEdge (side e) t ∈ ⋃ e : EB, C.materialEdge (side e) '' Ioo (0 : ℝ) 1 :=
      mem_iUnion.mpr ⟨e, mem_image_of_mem (C.materialEdge (side e)) ht⟩
    exact (hCover ▸ ht').1
  have hRead' (e : EB) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      kg (C.materialEdge (side e) t) =
        geodesicCurvature (S.position ∘ C.materialEdge (side e))
          (planarImmersionPathConormal (S.position ∘ C.materialFace (side e).1)
            (coordinateTriangleEdge (side e).2)) t := by
    rw [geodesicCurvature, C.sphereEdge_conormal_eq_inward_radial
      (zero_lt_one.trans hr.1) (side e) (hEdge e) ht]
    exact hRead e t ht
  have hArc := C.nativeBoundaryArclength_eq_exteriorSlice_of_open_cover K hr.1 hFull mesh hCover
  have hDom := C.ae_geodesicCurvature_le_majorant_nativeBoundaryArclength K hr.1 side hEdge kg hkg hRead'
  rw [show C.nativeBoundaryArclength side = K.exteriorSlice r from hArc] at hDom
  have hKg := integral_mono_ae hInt hMajorant hDom
  have hKS : S.position ⁻¹' Metric.sphere y r ⊆ P.carrier := by
    rw [hP]
    exact preimage_mono Metric.sphere_subset_closedBall
  let eB := subsurfaceBoundaryHomeomorph P hKS hB
  have hBcard : Nat.card (ConnectedComponents P.boundary) =
      Nat.card (ConnectedComponents ↥(S.position ⁻¹' Metric.sphere y r)) :=
    Nat.card_congr (connectedComponentsHomeomorph eB).toEquiv
  have hFenchel := K.two_pi_mul_card_components_le_integral_majorant hr.1 hFull hChart hMajorant
  rw [← hBcard] at hFenchel
  let c := Nat.card (ConnectedComponents P.carrier)
  let b := Nat.card (ConnectedComponents P.boundary)
  let g := cappedGenusDefect c b (materialEulerCharacteristic P.carrier)
  let c₀ := (ConnectedComponents.mk '' (S.position ⁻¹' Metric.ball y 1)).ncard
  have hC : (c₀ : ℝ) ≤ (c : ℝ) := by exact_mod_cast hCount
  have hGr : (g : ℝ) ≤ (G : ℝ) / 2 := by
    have h : (g : ℝ) ≤ ((G : ℚ) / 2 : ℚ) := Rat.cast_le.mpr hGcut
    simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using h
  have hC' := mul_le_mul_of_nonneg_left hC (show 0 ≤ 8 * Real.pi by positivity)
  have hG' := mul_le_mul_of_nonneg_left hGr (show 0 ≤ 8 * Real.pi by positivity)
  change (∫ x in P.carrier, S.secondFundamentalSq x ∂S.area) = _ -
    8 * Real.pi * c + 8 * Real.pi * (g : ℝ) + 4 * Real.pi * b + 2 * ∫ x, kg x ∂K.exteriorSlice r at hEq
  rw [← hP]
  linarith only [hEq, hC', hG', hFenchel, hKg]

/-- Unit-scale full-coefficient slice curvature estimate depending only on the
capped genus of the doubled-ball preimage `S.position ⁻¹' Metric.ball y 2`. -/
public theorem annular_curvatureEstimate_local
    {M : Type u} {E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : ProperImmersedSurfaceSlice M E) (y : E) {n : ℕ∞ω} (hn : n ≠ 0)
    [IsManifold IP n M]
    (hSmooth : ∀ j, ContDiffOn ℝ 3 (S.position ∘ S.inverse j) (S.charts j).target)
    (hρ : ContMDiff IP IR n (fun x ↦ ‖S.position x - y‖ ^ 2))
    {G : ℕ} (hG : materialTwiceCappedGenus n (S.position ⁻¹' Metric.ball y 2) ≤ (G : ℕ∞)) :
    (∫ x in S.position ⁻¹' Metric.ball y 1, S.secondFundamentalSq x ∂S.area) ≤
      (∫ x in S.position ⁻¹' Metric.ball y 2, ‖S.meanCurvature x‖ ^ 2 ∂S.area) +
        4 * Real.pi * (G : ℝ) + 24 * S.area.real (S.position ⁻¹' Metric.ball y 2) := by
  obtain ⟨K⟩ := S.exists_radialCoareaKernel (y := y) (R := 1) zero_lt_one
  have hCut := K.ae_regularBall_curvature_upper_bound_local (R := 2) hn hSmooth hρ hG
  obtain ⟨hMass, hA, hH, hW⟩ := K.weighted_curvatureEstimate one_lt_two hCut
  let ρ (x : M) := ‖S.position x - y‖
  let a (x : M) := Real.sqrt (S.secondFundamentalSq x)
  have hρm : Measurable ρ := (S.proper.continuous.sub continuous_const).norm.measurable
  have ha : Measurable a := S.continuous_secondFundamentalSq.sqrt.measurable
  have h := integral_curvature_le_of_annular_absorption S.area ρ a (fun x ↦ ‖S.meanCurvature x‖)
    hρm ha (fun _ ↦ Real.sqrt_nonneg _) one_lt_two le_rfl hMass hA hH hW
  have haSq (x : M) : (a x) ^ 2 = S.secondFundamentalSq x :=
    Real.sq_sqrt (S.secondFundamentalSq_nonneg x)
  have hBall (r : ℝ) : ρ ⁻¹' Iio r = S.position ⁻¹' Metric.ball y r := by
    ext x
    simp [ρ, Metric.mem_ball, dist_eq_norm]
  rw [show (24 : ℝ) / (2 - 1) ^ 2 = 24 by norm_num] at h
  simp only [haSq, hBall] at h
  have hc : 0 ≤ 8 * Real.pi *
      ((ConnectedComponents.mk '' (S.position ⁻¹' Metric.ball y 1)).ncard : ℝ) := by positivity
  change _ ≤ _ + _ + 24 * (S.area (S.position ⁻¹' Metric.ball y 2)).toReal
  linarith only [h, hc]

/-- Arbitrary-radius full-coefficient slice curvature estimate depending only on
the local doubled-ball genus `materialTwiceCappedGenus n (S.position ⁻¹' Metric.ball y (2 * r))`. -/
public theorem annular_curvatureEstimate_radius_local
    {M : Type u} {E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : ProperImmersedSurfaceSlice M E) (y : E) {n : ℕ∞ω} (hn : n ≠ 0)
    [IsManifold IP n M]
    (hSmooth : ∀ j, ContDiffOn ℝ 3 (S.position ∘ S.inverse j) (S.charts j).target)
    (hImmersionSmooth : ContMDiff IP 𝓘(ℝ, E) n S.position)
    {r : ℝ} (hr : 0 < r)
    {G : ℕ} (hG : materialTwiceCappedGenus n (S.position ⁻¹' Metric.ball y (2 * r)) ≤ (G : ℕ∞)) :
    (∫ x in S.position ⁻¹' Metric.ball y r, S.secondFundamentalSq x ∂S.area) ≤
      (∫ x in S.position ⁻¹' Metric.ball y (2 * r), ‖S.meanCurvature x‖ ^ 2 ∂S.area) +
        4 * Real.pi * (G : ℝ) + 24 * r⁻¹ ^ 2 * S.area.real (S.position ⁻¹' Metric.ball y (2 * r)) := by
  let T := S.parabolicZoom y hr
  have hSmoothT (j : ℕ) : ContDiffOn ℝ 3 (T.position ∘ T.inverse j) (T.charts j).target :=
    ((hSmooth j).sub contDiffOn_const).const_smul _
  have hSq : ContDiff ℝ n (fun z : E ↦ ‖r⁻¹ • (z - y) - (0 : E)‖ ^ 2) :=
    (((contDiff_id.sub contDiff_const).const_smul _).sub contDiff_const).norm_sq ℝ
  have hρ : ContMDiff IP IR n (fun x ↦ ‖T.position x - 0‖ ^ 2) :=
    hSq.contMDiff.comp hImmersionSmooth
  have hBall (R : ℝ) : T.position ⁻¹' Metric.ball 0 R = S.position ⁻¹' Metric.ball y (R * r) := by
    ext x
    change dist (r⁻¹ • (S.position x - y)) 0 < R ↔ dist (S.position x) y < R * r
    rw [dist_zero_right, dist_eq_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
      inv_mul_lt_iff₀ hr, mul_comm R]
  have hGT : materialTwiceCappedGenus n (T.position ⁻¹' Metric.ball 0 2) ≤ (G : ℕ∞) := by
    rwa [hBall 2]
  have h := T.annular_curvatureEstimate_local 0 hn hSmoothT hρ hGT
  have hArea : T.area = ENNReal.ofReal (r⁻¹ ^ 2) • S.area := rfl
  have hEnergy (R : ℝ) (f g : M → ℝ) (hfg : ∀ x, f x = r ^ 2 * g x) :
      (∫ x in T.position ⁻¹' Metric.ball 0 R, f x ∂T.area) =
        (∫ x in S.position ⁻¹' Metric.ball y (R * r), g x ∂S.area) := by
    rw [hBall, hArea, show f = fun x ↦ r ^ 2 * g x from funext hfg, Measure.restrict_smul,
      integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, integral_const_mul,
      ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hr.ne'), one_mul]
  have hA := hEnergy 1 T.secondFundamentalSq S.secondFundamentalSq
    (S.secondFundamentalSq_parabolicZoom y hr)
  have hH := hEnergy 2 (fun x ↦ ‖T.meanCurvature x‖ ^ 2) (fun x ↦ ‖S.meanCurvature x‖ ^ 2)
    (fun x ↦ by rw [show T.meanCurvature x = r • S.meanCurvature x from
      S.meanCurvature_parabolicZoom y hr x, norm_smul, Real.norm_of_nonneg hr.le, mul_pow])
  have hMass : T.area.real (T.position ⁻¹' Metric.ball 0 2) =
      r⁻¹ ^ 2 * S.area.real (S.position ⁻¹' Metric.ball y (2 * r)) := by
    rw [hBall, hArea, measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sq_nonneg _)]
    rfl
  rw [hA, one_mul, hH, hMass, ← mul_assoc (24 : ℝ)] at h
  exact h

end ProperImmersedSurfaceSlice

end LocalAnnularSlice

section UnrestrictedFlow

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M]
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E]

/-- Extended nonnegative spatial curvature energy inside `Metric.ball y r` at
time `s`. It is total across `s : ℝ` and requires no genus bound. -/
@[expose] public noncomputable def smoothFlowBallLIntegral {I : Set ℝ}
    (F : ℝ × M → E) (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (I ×ˢ univ))
    (y : E) (r s : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in (fun x ↦ F (s, x)) ⁻¹' Metric.ball y r,
    ENNReal.ofReal (materialImmersionSecondFundamentalSq (fun w ↦ F (s, w)) x)
      ∂(smoothFlowArea F hF s)

omit [MeasurableSpace E] [BorelSpace E] in
/-- On every individual proper immersed slice `s ∈ I`, the spatial curvature
energy inside `Metric.ball y r` is Bochner integrable, nonnegative, finite, and
agrees with `smoothFlowBallLIntegral`, regardless of whether `M` has finite or
infinite genus. -/
public theorem smoothFlowBallLIntegral_eq_ofReal {I : Set ℝ}
    (F : ℝ × M → E) (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (I ×ˢ univ))
    {s : ℝ} (hs : s ∈ I)
    (hImm : ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s, w)) x))
    (hProper : IsProperMap (fun x ↦ F (s, x)))
    (y : E) (r : ℝ) :
    IntegrableOn (materialImmersionSecondFundamentalSq (fun w ↦ F (s, w)))
      ((fun x ↦ F (s, x)) ⁻¹' Metric.ball y r) (smoothFlowArea F hF s) ∧
    0 ≤ smoothFlowBallEnergy F hF y r s ∧
    smoothFlowBallLIntegral F hF y r s = ENNReal.ofReal (smoothFlowBallEnergy F hF y r s) ∧
    smoothFlowBallLIntegral F hF y r s < ⊤ := by
  cases isEmpty_or_nonempty M with
  | inl _ =>
    have hμ : smoothFlowArea F hF s = 0 := Measure.eq_zero_of_isEmpty _
    rw [hμ]
    refine ⟨by simp [IntegrableOn], ?_, ?_, ?_⟩
    · simp [smoothFlowBallEnergy, hμ]
    · simp [smoothFlowBallEnergy, smoothFlowBallLIntegral, hμ]
    · simp [smoothFlowBallLIntegral, hμ]
  | inr _ =>
    have hReg := contMDiff_nativeFlowSlice hF s hs
    obtain ⟨S, hP, _, hμ, hA⟩ := exists_native_proper_slice (fun x ↦ F (s, x))
      (hReg.of_le (by simp)) hImm hProper _ (smoothFlowArea_spec F hF hs)
    have hi : IntegrableOn S.secondFundamentalSq (S.position ⁻¹' Metric.ball y r) S.area :=
      integrableOn_slice_ball S y r S.continuous_secondFundamentalSq
    have h₀ : 0 ≤ᵐ[S.area.restrict (S.position ⁻¹' Metric.ball y r)] S.secondFundamentalSq :=
      Eventually.of_forall S.secondFundamentalSq_nonneg
    have hEq := (ofReal_integral_eq_lintegral_ofReal hi h₀).symm
    have hnn : 0 ≤ ∫ x in S.position ⁻¹' Metric.ball y r, S.secondFundamentalSq x ∂S.area :=
      integral_nonneg_of_ae h₀
    rw [hP, hμ, hA] at hi hEq hnn
    have hEqL : smoothFlowBallLIntegral F hF y r s =
        ENNReal.ofReal (smoothFlowBallEnergy F hF y r s) := hEq
    exact ⟨hi, hnn, hEqL, hEqL.trans_lt ENNReal.ofReal_lt_top⟩

/-- Measurability in time of `smoothFlowBallLIntegral` on `[0, T)`, with no
nonemptiness or genus hypothesis on `M`. -/
public theorem measurable_smoothFlowBallLIntegral_on_Ico
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s, w)) x))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u, x))
      (materialImmersionMeanCurvature (fun w ↦ F (s, w)) x) s)
    (y : E) (r : ℝ) :
    Measurable (smoothFlowBallLIntegral F hF y r) := by
  cases isEmpty_or_nonempty M with
  | inl _ =>
    have he : smoothFlowBallLIntegral F hF y r = fun _ ↦ 0 := by
      funext s
      simp [smoothFlowBallLIntegral, Measure.eq_zero_of_isEmpty (smoothFlowArea F hF s)]
    rw [he]
    exact measurable_const
  | inr _ =>
    exact measurable_smoothFlowBallLIntegral_Ico F hF hImm hFlow y r

/-- Naive `.toNat` truncation maps infinite twice-capped genus `⊤ : ℕ∞` to `0`,
which would turn `8π g(M₀)` into `0` instead of `+∞`. Extended formulations in
`ℝ≥0∞` and `EReal` via `(g2 : ℝ≥0∞)` preserve `⊤`. -/
public theorem infinite_twiceCappedGenus_toNat_truncation :
    (((⊤ : ℕ∞).toNat : ℝ) / 2) = 0 ∧
    ENNReal.ofReal (4 * Real.pi) * ((⊤ : ℕ∞) : ℝ≥0∞) = ⊤ ∧
    ((4 * Real.pi : ℝ) : EReal) * (((⊤ : ℕ∞) : ℝ≥0∞) : EReal) = ⊤ := by
  have hpi : (0 : ℝ) < 4 * Real.pi := by positivity
  refine ⟨by simp, ?_, ?_⟩
  · rw [ENat.toENNReal_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpi).ne']
  · rw [ENat.toENNReal_top, EReal.coe_ennreal_top]
    exact EReal.mul_top_of_pos (by exact_mod_cast hpi)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem slice_energy_le_mean_curvature_local [Nonempty M]
    (S : ProperImmersedSurfaceSlice M E)
    (hReg : ContMDiff IP 𝓘(ℝ, E) ∞ S.position) (y : E)
    {r D : ℝ} (hr : 0 < r) (hD : 0 ≤ D)
    (hArea : S.area (S.position ⁻¹' Metric.ball y (2 * r)) ≤
      ENNReal.ofReal (gaussianBallGrowthConstant * D * (2 * r) ^ 2))
    {G : ℕ} (hG : materialTwiceCappedGenus ∞ (S.position ⁻¹' Metric.ball y (2 * r)) ≤ (G : ℕ∞)) :
    let B := S.position ⁻¹' Metric.ball y r
    let A := ∫ x in B, S.secondFundamentalSq x ∂S.area
    0 ≤ A ∧ ENNReal.ofReal A = (∫⁻ x in B, ENNReal.ofReal (S.secondFundamentalSq x) ∂S.area) ∧
      ENNReal.ofReal A ≤
        (∫⁻ x in S.position ⁻¹' Metric.ball y (2 * r),
          ENNReal.ofReal (‖S.meanCurvature x‖ ^ 2) ∂S.area) +
        ENNReal.ofReal (4 * Real.pi * G + 96 * gaussianBallGrowthConstant * D) := by
  intro B A
  have hi := integrableOn_slice_ball S y r S.continuous_secondFundamentalSq
  have h₀ : 0 ≤ᵐ[S.area.restrict B] S.secondFundamentalSq :=
    Eventually.of_forall S.secondFundamentalSq_nonneg
  refine ⟨integral_nonneg_of_ae h₀, ofReal_integral_eq_lintegral_ofReal hi h₀, ?_⟩
  have hSmooth (i : ℕ) : ContDiffOn ℝ 3 (S.position ∘ S.inverse i) (S.charts i).target := by
    have hd := (hReg.comp_contMDiffOn (S.chartSmooth i)).of_le
      (by simp : (3 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    exact hd.contDiffOn.congr (fun _ hz ↦ congrArg S.position (S.inverse_eq i hz))
  have h := S.annular_curvatureEstimate_radius_local y (n := ∞) (by simp) hSmooth hReg hr hG
  have hC : 0 ≤ gaussianBallGrowthConstant := by unfold gaussianBallGrowthConstant; positivity
  have hM := ENNReal.toReal_mono ENNReal.ofReal_ne_top hArea
  rw [ENNReal.toReal_ofReal (by positivity)] at hM
  have hMass : 24 * r⁻¹ ^ 2 * S.area.real (S.position ⁻¹' Metric.ball y (2 * r)) ≤
      96 * gaussianBallGrowthConstant * D := by
    refine (mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ 24 * r⁻¹ ^ 2)).trans_eq ?_
    field_simp
    ring
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  rw [add_assoc]
  have hH := integrableOn_slice_ball S y (2 * r) (S.continuous_meanCurvature.norm.pow 2)
  refine ENNReal.ofReal_add_le.trans
    (add_le_add ?_ (ENNReal.ofReal_le_ofReal (add_le_add le_rfl hMass)))
  exact (ofReal_integral_eq_lintegral_ofReal hH (Eventually.of_forall fun _ ↦ sq_nonneg _)).le

/-- Finite-cylinder-genus Theorem 4: whenever the local doubled-ball genus on
`Ico (t - r²) t` is bounded by a finite `G : ℕ` (even if `M` has infinite
global genus), the real curvature energy `smoothFlowBallEnergy F hF y r` is
`IntervalIntegrable` on `(t - r²)..t` and satisfies both the strong (`ε = 0`)
and all-`ε > 0` estimates (11). -/
public theorem local_integral_curvature_of_slicewise_proper_flow
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s, w)) x))
    (hProper : ∀ s ∈ Ico 0 T, IsProperMap (fun x ↦ F (s, x)))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u, x))
      (materialImmersionMeanCurvature (fun w ↦ F (s, w)) x) s)
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0, x)) ⁻¹' Metric.ball y q)
      ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    {t r : ℝ} (hr : 0 < r) (hTime : 0 ≤ t - r ^ 2) (ht : t ≤ T)
    {G : ℕ}
    (hLocalGenus : ∀ s ∈ Ico (t - r ^ 2) t,
      materialTwiceCappedGenus ∞ ((fun x ↦ F (s, x)) ⁻¹' Metric.ball y (2 * r)) ≤ (G : ℕ∞)) :
    let g : ℝ := (G : ℝ) / 2
    let A := smoothFlowBallEnergy F hF y r
    let L := smoothFlowBallLIntegral F hF y r
    let energy := (r ^ 2)⁻¹ * (∫ s in (t - r ^ 2)..t, A s)
    IntervalIntegrable A volume (t - r ^ 2) t ∧
      0 ≤ energy ∧
      (ENNReal.ofReal (r ^ 2))⁻¹ * (∫⁻ s in Ico (t - r ^ 2) t, L s) = ENNReal.ofReal energy ∧
      energy ≤ 8 * Real.pi * g + integralCurvatureConstant * D ∧
      ∀ ε > 0, (1 - ε) * energy ≤ 8 * Real.pi * g + integralCurvatureConstant * D / ε := by
  intro g A L energy
  have hg : 0 ≤ g := by unfold g; positivity
  have hc := integralCurvatureConstant_pos
  have hr₂ := sq_pos_of_pos hr
  have hlt := sub_lt_self t hr₂
  let K := 4 * Real.pi * (G : ℝ) + integralCurvatureConstant * D
  have hK : 0 ≤ K := by unfold K; positivity
  have hsub : Ico (t - r ^ 2) t ⊆ Ico 0 T := Ico_subset_Ico hTime ht
  have hMeasL : Measurable L := measurable_smoothFlowBallLIntegral_on_Ico F hF hImm hFlow y r
  have hSliceEq (s : ℝ) (hs : s ∈ Ico (t - r ^ 2) t) :
      0 ≤ A s ∧ L s = ENNReal.ofReal (A s) := by
    have hst := hsub hs
    have h := smoothFlowBallLIntegral_eq_ofReal F hF hst (hImm s hst) (hProper s hst) y r
    exact ⟨h.2.1, h.2.2.1⟩
  have hMeasA : AEStronglyMeasurable A (volume.restrict (Ico (t - r ^ 2) t)) := by
    refine hMeasL.ennreal_toReal.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
    exact (congrArg ENNReal.toReal (hSliceEq s hs).2).trans (ENNReal.toReal_ofReal (hSliceEq s hs).1)
  have hLBound : (∫⁻ s in Ico (t - r ^ 2) t, ENNReal.ofReal (A s)) ≤ ENNReal.ofReal (r ^ 2 * K) := by
    cases isEmpty_or_nonempty M with
    | inl _ =>
      have e : A = fun _ ↦ 0 := by
        funext s
        simp [A, smoothFlowBallEnergy, Measure.eq_zero_of_isEmpty]
      rw [e]
      simp
    | inr _ =>
      obtain ⟨hArea, hH⟩ := area_and_meanCurvature_of_slicewise_proper_flow F hF hImm hProper
        hFlow y hD hInitial hr hTime ht
      have hr' : 0 < 2 * r := by positivity
      let P (s : ℝ) := ∫⁻ x in (fun z ↦ F (s, z)) ⁻¹' Metric.ball y (2 * r),
        ENNReal.ofReal (‖materialImmersionMeanCurvature (fun w ↦ F (s, w)) x‖ ^ 2)
          ∂smoothFlowArea F hF s
      refine integrate_slice_energy hD G A P (fun s hs ↦ ?_) (hH _ (right_mem_Ioc.mpr hr'))
      have hst := hsub hs
      have hReg := contMDiff_nativeFlowSlice hF s hst
      obtain ⟨S, hP, hHm, hμ, hA₂⟩ := exists_native_proper_slice (fun x ↦ F (s, x))
        (hReg.of_le (by simp)) (hImm s hst) (hProper s hst) _ (smoothFlowArea_spec F hF hst)
      have hRegS : ContMDiff IP 𝓘(ℝ, E) ∞ S.position := by rw [hP]; exact hReg
      have hAreaS : S.area (S.position ⁻¹' Metric.ball y (2 * r)) ≤
          ENNReal.ofReal (gaussianBallGrowthConstant * D * (2 * r) ^ 2) := by
        simpa only [hμ, hP] using hArea s hst (2 * r) hr'
      have hGS : materialTwiceCappedGenus ∞ (S.position ⁻¹' Metric.ball y (2 * r)) ≤ (G : ℕ∞) := by
        simpa only [hP] using hLocalGenus s hs
      have hh := (slice_energy_le_mean_curvature_local S hRegS y hr hD hAreaS hGS).2.2
      simpa only [hP, hA₂, hHm, hμ, A, P, smoothFlowBallEnergy] using hh
  obtain ⟨hi, h₀, hB⟩ := interval_energy_of_lintegral_bound hlt.le (mul_nonneg hr₂.le hK) A
    (fun s hs ↦ (hSliceEq s hs).1) hMeasA hLBound
  have hEnergyNN : 0 ≤ energy := mul_nonneg (inv_nonneg.mpr hr₂.le) h₀
  have hLEq : (∫⁻ s in Ico (t - r ^ 2) t, L s) = ENNReal.ofReal (∫ s in (t - r ^ 2)..t, A s) := by
    have hcongr : (∫⁻ s in Ico (t - r ^ 2) t, L s) =
        ∫⁻ s in Ico (t - r ^ 2) t, ENNReal.ofReal (A s) :=
      setLIntegral_congr_fun measurableSet_Ico fun s hs ↦ (hSliceEq s hs).2
    rw [hcongr]
    have h₀' : 0 ≤ᵐ[volume.restrict (Ico (t - r ^ 2) t)] A :=
      (ae_restrict_mem measurableSet_Ico).mono fun s hs ↦ (hSliceEq s hs).1
    have hi' : IntegrableOn A (Ico (t - r ^ 2) t) := by
      rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le, IntegrableOn,
        ← restrict_Ioo_eq_restrict_Ioc, restrict_Ioo_eq_restrict_Ico] at hi
    rw [intervalIntegral.integral_of_le hlt.le, ← restrict_Ioo_eq_restrict_Ioc,
      restrict_Ioo_eq_restrict_Ico]
    exact (ofReal_integral_eq_lintegral_ofReal hi' h₀').symm
  have hAvgEq : (ENNReal.ofReal (r ^ 2))⁻¹ * (∫⁻ s in Ico (t - r ^ 2) t, L s) =
      ENNReal.ofReal energy := by
    rw [hLEq, ← ENNReal.ofReal_inv_of_pos hr₂, ← ENNReal.ofReal_mul (inv_nonneg.mpr hr₂.le)]
  have hEnergy : energy ≤ 8 * Real.pi * g + integralCurvatureConstant * D := by
    refine (mul_le_mul_of_nonneg_left hB (inv_nonneg.mpr hr₂.le)).trans_eq ?_
    rw [inv_mul_cancel_left₀ hr₂.ne']
    change 4 * Real.pi * (G : ℝ) + _ = 8 * Real.pi * ((G : ℝ) / 2) + _
    ring
  exact ⟨hi, hEnergyNN, hAvgEq, hEnergy,
    curvature_bound_for_all_parameters_of_annular_average hEnergyNN hD hg hEnergy⟩

/-- **Unrestricted-genus localized Theorem 4** (strong `ℝ≥0∞` form and all-`ε > 0`
`EReal` equation (11)): for ANY upper bound `g2 : ℕ∞` on the local doubled-ball
slice genus across `s ∈ [t - r², t)` — with zero finiteness hypothesis on `g2`
or on `materialTwiceCappedGenus ∞ (univ : Set M)` — both the `ε = 0` bound in
`ℝ≥0∞` and Ilmanen's printed equation (11) in `EReal` for every `ε > 0` hold,
and reduce to the finite real Bochner integral bounds whenever `g2 ≠ ⊤`. -/
public theorem unrestricted_cylinder_integral_curvature_of_slicewise_proper_flow
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s, w)) x))
    (hProper : ∀ s ∈ Ico 0 T, IsProperMap (fun x ↦ F (s, x)))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u, x))
      (materialImmersionMeanCurvature (fun w ↦ F (s, w)) x) s)
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0, x)) ⁻¹' Metric.ball y q)
      ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    {t r : ℝ} (hr : 0 < r) (hTime : 0 ≤ t - r ^ 2) (ht : t ≤ T)
    (g2 : ℕ∞)
    (hGenusLe : ∀ s ∈ Ico (t - r ^ 2) t,
      materialTwiceCappedGenus ∞ ((fun x ↦ F (s, x)) ⁻¹' Metric.ball y (2 * r)) ≤ g2) :
    let A := smoothFlowBallEnergy F hF y r
    let L := smoothFlowBallLIntegral F hF y r
    let energyENNReal : ℝ≥0∞ := (ENNReal.ofReal (r ^ 2))⁻¹ * ∫⁻ s in Ico (t - r ^ 2) t, L s
    Measurable L ∧
      AEStronglyMeasurable A (volume.restrict (Ico (t - r ^ 2) t)) ∧
      (∀ s ∈ Ico (t - r ^ 2) t, 0 ≤ A s ∧ L s = ENNReal.ofReal (A s) ∧ L s < ⊤) ∧
      energyENNReal ≤
        ENNReal.ofReal (4 * Real.pi) * (g2 : ℝ≥0∞) + ENNReal.ofReal (integralCurvatureConstant * D) ∧
      (∀ ε : ℝ, 0 < ε →
        ((1 - ε : ℝ) : EReal) * (energyENNReal : EReal) ≤
          ((4 * Real.pi : ℝ) : EReal) * ((g2 : ℝ≥0∞) : EReal) +
            ((integralCurvatureConstant * D / ε : ℝ) : EReal)) ∧
      (g2 ≠ ⊤ →
        let g : ℝ := (g2.toNat : ℝ) / 2
        let energy : ℝ := (r ^ 2)⁻¹ * (∫ s in (t - r ^ 2)..t, A s)
        IntervalIntegrable A volume (t - r ^ 2) t ∧
          energyENNReal = ENNReal.ofReal energy ∧
          energy ≤ 8 * Real.pi * g + integralCurvatureConstant * D ∧
          ∀ ε > 0, (1 - ε) * energy ≤ 8 * Real.pi * g + integralCurvatureConstant * D / ε) := by
  intro A L energyENNReal
  have hsub : Ico (t - r ^ 2) t ⊆ Ico 0 T := Ico_subset_Ico hTime ht
  have hMeasL : Measurable L := measurable_smoothFlowBallLIntegral_on_Ico F hF hImm hFlow y r
  have hSlice (s : ℝ) (hs : s ∈ Ico (t - r ^ 2) t) :
      0 ≤ A s ∧ L s = ENNReal.ofReal (A s) ∧ L s < ⊤ := by
    have hst := hsub hs
    have h := smoothFlowBallLIntegral_eq_ofReal F hF hst (hImm s hst) (hProper s hst) y r
    exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩
  have hMeasA : AEStronglyMeasurable A (volume.restrict (Ico (t - r ^ 2) t)) := by
    refine hMeasL.ennreal_toReal.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
    exact (congrArg ENNReal.toReal (hSlice s hs).2.1).trans (ENNReal.toReal_ofReal (hSlice s hs).1)
  have hpi : (0 : ℝ) < 4 * Real.pi := by positivity
  by_cases hg : g2 = ⊤
  · refine ⟨hMeasL, hMeasA, hSlice, ?_, ?_, fun hne ↦ False.elim (hne hg)⟩
    · rw [hg, ENat.toENNReal_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpi).ne', top_add]
      exact le_top
    · intro ε _
      rw [hg, ENat.toENNReal_top, EReal.coe_ennreal_top,
        EReal.mul_top_of_pos (by exact_mod_cast hpi),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
  · let G : ℕ := g2.toNat
    have hgG : g2 = (G : ℕ∞) := (ENat.natCast_toNat hg).symm
    have hLocalG : ∀ s ∈ Ico (t - r ^ 2) t,
        materialTwiceCappedGenus ∞ ((fun x ↦ F (s, x)) ⁻¹' Metric.ball y (2 * r)) ≤ (G : ℕ∞) :=
      fun s hs ↦ hgG ▸ hGenusLe s hs
    obtain ⟨hi, hEnergyNN, hAvgEq, hStrong, hAll⟩ :=
      local_integral_curvature_of_slicewise_proper_flow F hF hImm hProper hFlow y hD hInitial
        hr hTime ht hLocalG
    let energy : ℝ := (r ^ 2)⁻¹ * (∫ s in (t - r ^ 2)..t, A s)
    have hCastG : (g2 : ℝ≥0∞) = ENNReal.ofReal (G : ℝ) := by
      rw [hgG, ENat.toENNReal_coe, ENNReal.ofReal_natCast]
    have hStrongENN : energyENNReal ≤
        ENNReal.ofReal (4 * Real.pi) * (g2 : ℝ≥0∞) +
          ENNReal.ofReal (integralCurvatureConstant * D) := by
      rw [show energyENNReal = ENNReal.ofReal energy from hAvgEq, hCastG,
        ← ENNReal.ofReal_mul hpi.le,
        ← ENNReal.ofReal_add (by positivity) (mul_nonneg integralCurvatureConstant_pos.le hD)]
      refine ENNReal.ofReal_le_ofReal (hStrong.trans_eq ?_)
      ring
    have hAllEReal : ∀ ε : ℝ, 0 < ε →
        ((1 - ε : ℝ) : EReal) * (energyENNReal : EReal) ≤
          ((4 * Real.pi : ℝ) : EReal) * ((g2 : ℝ≥0∞) : EReal) +
            ((integralCurvatureConstant * D / ε : ℝ) : EReal) := by
      intro ε hε
      have hEnEReal : (energyENNReal : EReal) = (energy : EReal) := by
        rw [show energyENNReal = ENNReal.ofReal energy from hAvgEq, EReal.coe_ennreal_ofReal,
          max_eq_left hEnergyNN]
      have hGEReal : ((g2 : ℝ≥0∞) : EReal) = ((G : ℝ) : EReal) := by
        rw [hCastG, EReal.coe_ennreal_ofReal, max_eq_left (Nat.cast_nonneg G)]
      rw [hEnEReal, hGEReal, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
      exact EReal.coe_le_coe_iff.mpr ((hAll ε hε).trans_eq (by ring))
    exact ⟨hMeasL, hMeasA, hSlice, hStrongENN, hAllEReal,
      fun _ ↦ ⟨hi, hAvgEq, hStrong, hAll⟩⟩

/-- **Ilmanen (1995), Theorem 4, equation (11) — Unrestricted Genus**:
For any slicewise proper smooth mean curvature flow `F` of 2-manifolds on
`[0, T)` with centered initial area ratio `≤ D` at `y` and *arbitrary*
(possibly infinite) global genus `g2 = materialTwiceCappedGenus ∞ (univ : Set M) : ℕ∞`,
every cylinder `B_r(y) × [t - r², t) ⊆ E × [0, T)` satisfies both the strong
(`ε = 0`) `ℝ≥0∞` bound and Ilmanen's equation (11) in `EReal` for every `ε > 0`,
reducing to the finite real Bochner integral estimate whenever `g2 ≠ ⊤`. -/
public theorem unrestricted_integral_curvature_of_slicewise_proper_flow
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s, w)) x))
    (hProper : ∀ s ∈ Ico 0 T, IsProperMap (fun x ↦ F (s, x)))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u, x))
      (materialImmersionMeanCurvature (fun w ↦ F (s, w)) x) s)
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0, x)) ⁻¹' Metric.ball y q)
      ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    {t r : ℝ} (hr : 0 < r) (hTime : 0 ≤ t - r ^ 2) (ht : t ≤ T) :
    let g2 : ℕ∞ := materialTwiceCappedGenus ∞ (univ : Set M)
    let A := smoothFlowBallEnergy F hF y r
    let L := smoothFlowBallLIntegral F hF y r
    let energyENNReal : ℝ≥0∞ := (ENNReal.ofReal (r ^ 2))⁻¹ * ∫⁻ s in Ico (t - r ^ 2) t, L s
    Measurable L ∧
      AEStronglyMeasurable A (volume.restrict (Ico (t - r ^ 2) t)) ∧
      (∀ s ∈ Ico (t - r ^ 2) t, 0 ≤ A s ∧ L s = ENNReal.ofReal (A s) ∧ L s < ⊤) ∧
      energyENNReal ≤
        ENNReal.ofReal (4 * Real.pi) * (g2 : ℝ≥0∞) + ENNReal.ofReal (integralCurvatureConstant * D) ∧
      (∀ ε : ℝ, 0 < ε →
        ((1 - ε : ℝ) : EReal) * (energyENNReal : EReal) ≤
          ((4 * Real.pi : ℝ) : EReal) * ((g2 : ℝ≥0∞) : EReal) +
            ((integralCurvatureConstant * D / ε : ℝ) : EReal)) ∧
      (g2 ≠ ⊤ →
        let g : ℝ := (g2.toNat : ℝ) / 2
        let energy : ℝ := (r ^ 2)⁻¹ * (∫ s in (t - r ^ 2)..t, A s)
        IntervalIntegrable A volume (t - r ^ 2) t ∧
          energyENNReal = ENNReal.ofReal energy ∧
          energy ≤ 8 * Real.pi * g + integralCurvatureConstant * D ∧
          ∀ ε > 0, (1 - ε) * energy ≤ 8 * Real.pi * g + integralCurvatureConstant * D / ε) :=
  unrestricted_cylinder_integral_curvature_of_slicewise_proper_flow F hF hImm hProper hFlow y hD
    hInitial hr hTime ht (materialTwiceCappedGenus ∞ (univ : Set M))
    (fun _ _ ↦ materialTwiceCappedGenus_mono (subset_univ _))

/-- **Ilmanen (1995), Theorem 4 under global initial area-ratio hypothesis (6)**:
Under the paper's standing initial area-ratio hypothesis (6) counted with
material multiplicity in 2-dimensional Hausdorff measure, equation (11) holds
uniformly across *every* center `y : E`, every cylinder `[t - r², t) ⊆ [0, T)`,
every parameter `ε > 0`, and arbitrary (finite or infinite) genus of `M`. -/
public theorem unrestricted_integral_curvature_of_global_area_ratio
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s, w)) x))
    (hProper : ∀ s ∈ Ico 0 T, IsProperMap (fun x ↦ F (s, x)))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u, x))
      (materialImmersionMeanCurvature (fun w ↦ F (s, w)) x) s)
    {D : ℝ} (hD : 0 ≤ D)
    (hSix : ∀ center : E, ∀ q > 0,
      (∫⁻ z in Metric.ball center q, (Nat.card ↥((fun x ↦ F (0, x)) ⁻¹' {z}) : ℝ≥0∞) ∂μHE[2]) ≤
        ENNReal.ofReal (D * Real.pi * q ^ 2))
    (y : E) {t r : ℝ} (hr : 0 < r) (hTime : 0 ≤ t - r ^ 2) (ht : t ≤ T) :
    let g2 : ℕ∞ := materialTwiceCappedGenus ∞ (univ : Set M)
    let A := smoothFlowBallEnergy F hF y r
    let L := smoothFlowBallLIntegral F hF y r
    let energyENNReal : ℝ≥0∞ := (ENNReal.ofReal (r ^ 2))⁻¹ * ∫⁻ s in Ico (t - r ^ 2) t, L s
    energyENNReal ≤
      ENNReal.ofReal (4 * Real.pi) * (g2 : ℝ≥0∞) + ENNReal.ofReal (integralCurvatureConstant * D) ∧
    (∀ ε : ℝ, 0 < ε →
      ((1 - ε : ℝ) : EReal) * (energyENNReal : EReal) ≤
        ((4 * Real.pi : ℝ) : EReal) * ((g2 : ℝ≥0∞) : EReal) +
          ((integralCurvatureConstant * D / ε : ℝ) : EReal)) ∧
    (g2 ≠ ⊤ →
      let g : ℝ := (g2.toNat : ℝ) / 2
      let energy : ℝ := (r ^ 2)⁻¹ * (∫ s in (t - r ^ 2)..t, A s)
      IntervalIntegrable A volume (t - r ^ 2) t ∧
        energyENNReal = ENNReal.ofReal energy ∧
        energy ≤ 8 * Real.pi * g + integralCurvatureConstant * D ∧
        ∀ ε > 0, (1 - ε) * energy ≤ 8 * Real.pi * g + integralCurvatureConstant * D / ε) := by
  have h₀ : (0 : ℝ) ∈ Ico 0 T :=
    ⟨le_rfl, (hTime.trans_lt (sub_lt_self t (sq_pos_of_pos hr))).trans_le ht⟩
  have hArea := (smoothFlowArea_eq_lintegral_fiber_card F hF h₀ (hImm 0 h₀) (hProper 0 h₀)).2.2
  have hInit : ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0, x)) ⁻¹' Metric.ball y q) ≤
      ENNReal.ofReal (D * Real.pi * q ^ 2) :=
    fun q hq ↦ (hArea _ Metric.isOpen_ball.measurableSet).trans_le (hSix y q hq)
  have hMain := unrestricted_integral_curvature_of_slicewise_proper_flow F hF hImm hProper hFlow y
    hD hInit hr hTime ht
  exact ⟨hMain.2.2.2.1, hMain.2.2.2.2.1, hMain.2.2.2.2.2⟩

end UnrestrictedFlow

end LeanGeometry.Ilmanen1995
