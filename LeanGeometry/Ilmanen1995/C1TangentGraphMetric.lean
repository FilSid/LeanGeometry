module

public import LeanGeometry.Ilmanen1995.ImmersedPathSmoothness
public import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Positivity

/-! # Quantitative graph coordinates and density of a regular immersion -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff Topology NNReal ENNReal

/-- Near a regular point of a real C¹ parametrization, translated
orthogonal projection onto the actual derivative range is a material
coordinate chart on a tangent ball. The normal graph function vanishes to
first order and is as small in Lipschitz norm as desired. Its graph map
has Lipschitz constant at most `1 + ε`, while its inverse projection is
globally 1-Lipschitz. -/
public theorem exists_c1_tangent_graph_metric
    {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : X → E} {x : X} (hF : ContDiffAt ℝ 1 F x) (hImm : Injective (fderiv ℝ F x))
    {U : Set X} (hU : U ∈ 𝓝 x) {ε : ℝ≥0} (hε : 0 < ε) :
    let T := LinearMap.range (fderiv ℝ F x).toLinearMap
    ∃ (r : ℝ) (e : OpenPartialHomeomorph X T) (N : T → Tᗮ),
      0 < r ∧ x ∈ e.source ∧ e.source ⊆ U ∧ e.target = Metric.ball 0 r ∧ e x = 0 ∧
      ContDiffOn ℝ 1 e e.source ∧ ContDiffOn ℝ 1 e.symm e.target ∧
      EqOn e (fun z ↦ T.orthogonalProjectionOnto (F z - F x)) e.source ∧
      N 0 = 0 ∧ HasFDerivAt (𝕜 := ℝ) N 0 0 ∧ ContDiffOn ℝ 1 N e.target ∧
      LipschitzOnWith ε N e.target ∧
      (∀ v ∈ e.target, F (e.symm v) = F x + (v : E) + (N v : E)) ∧
      ContDiffAt ℝ 1 (F ∘ e.symm) 0 ∧ HasFDerivAt (F ∘ e.symm) T.subtypeL 0 ∧
      LipschitzOnWith (1 + ε) (F ∘ e.symm) e.target ∧
      LipschitzWith 1 (fun z ↦ T.orthogonalProjectionOnto (z - F x)) := by
  dsimp only
  let D := fderiv ℝ F x
  let T := LinearMap.range D.toLinearMap
  let A : X ≃L[ℝ] T := (LinearEquiv.ofInjective D.toLinearMap hImm).toContinuousLinearEquiv
  let P := T.orthogonalProjectionOnto
  let Q := Tᗮ.orthogonalProjectionOnto
  let G (z : X) := P (F z - F x)
  have hG0 : G x = 0 := by simp [G]
  have hG : ContDiffAt ℝ 1 G x := P.contDiff.contDiffAt.comp x (hF.sub contDiffAt_const)
  have hDA : D = T.subtypeL.comp (A : X →L[ℝ] T) := by ext z; rfl
  have hGder : HasFDerivAt G (A : X →L[ℝ] T) x := by
    have h := P.hasFDerivAt.comp x (hF.differentiableAt_one.hasFDerivAt.sub_const (F x))
    have hPA : P.comp D = (A : X →L[ℝ] T) := by
      apply ContinuousLinearMap.ext
      intro z
      change P (D z) = A z
      rw [hDA]
      exact T.orthogonalProjectionOnto_mem_subspace_eq_self (A z)
    exact hPA ▸ h
  let d := hG.toOpenPartialHomeomorph G hGder one_ne_zero
  have hd : (d : X → T) = G := hG.toOpenPartialHomeomorph_coe hGder one_ne_zero
  have hxd : x ∈ d.source := hG.mem_toOpenPartialHomeomorph_source hGder one_ne_zero
  have h0d : (0 : T) ∈ d.target := by rw [← hG0, ← hd]; exact d.map_source hxd
  have hInv0 : d.symm 0 = x := by rw [← hG0, ← hd, d.left_inv hxd]
  have hInv : ContDiffAt ℝ 1 d.symm 0 := hG0 ▸ hG.to_localInverse hGder one_ne_zero
  have hInvDer : HasFDerivAt d.symm (A.symm : T →L[ℝ] X) 0 :=
    hG0 ▸ ((hG.hasStrictFDerivAt hGder one_ne_zero).to_localInverse).hasFDerivAt
  let H : T → E := F ∘ d.symm
  have hH : ContDiffAt ℝ 1 H 0 := (hInv0.symm ▸ hF).comp 0 hInv
  have hHder : HasFDerivAt H T.subtypeL 0 := by
    have hFD : HasFDerivAt F D (d.symm 0) := hInv0.symm ▸ hF.differentiableAt_one.hasFDerivAt
    have h := hFD.comp 0 hInvDer
    have hLinear : D.comp (A.symm : T →L[ℝ] X) = T.subtypeL := by
      ext v
      change D (A.symm v) = (v : E)
      rw [hDA]
      change ((A (A.symm v) : T) : E) = (v : E)
      rw [A.apply_symm_apply]
    exact hLinear ▸ h
  let N (v : T) := Q (H v - F x)
  have hN : ContDiffAt ℝ 1 N 0 := Q.contDiff.contDiffAt.comp 0 (hH.sub contDiffAt_const)
  have hN0 : N 0 = 0 := by simp [N, H, hInv0]
  have hNder : HasFDerivAt (𝕜 := ℝ) N 0 0 := by
    have h := Q.hasFDerivAt.comp 0 (hHder.sub_const (F x))
    have hLinear : Q.comp T.subtypeL = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      change Q (v : E) = 0
      exact Tᗮ.orthogonalProjectionOnto_apply_of_mem_orthogonal (T.le_orthogonal_orthogonal v.property)
    exact hLinear ▸ h
  obtain ⟨s, hs, hLipN⟩ := (hN.hasStrictFDerivAt hNder one_ne_zero)
    |>.exists_lipschitzOnWith_of_nnNorm_lt ε (by simpa only [nnNorm_zero] using hε)
  have hε' : ‖T.subtypeL‖₊ < (1 + ε : ℝ≥0) := by
    have hle : ‖T.subtypeL‖₊ ≤ 1 := T.norm_subtypeL_le
    exact hle.trans_lt (by simpa using add_lt_add_left hε 1)
  obtain ⟨t, ht, hLipH⟩ := (hH.hasStrictFDerivAt hHder one_ne_zero)
    |>.exists_lipschitzOnWith_of_nnNorm_lt (1 + ε) hε'
  obtain ⟨w, hw, hC1⟩ := hInv.contDiffOn (m := 1) le_rfl (by simp)
  obtain ⟨v, hv, hC1N⟩ := hN.contDiffOn (m := 1) le_rfl (by simp)
  obtain ⟨u, hu, hC1G⟩ := hG.contDiffOn (m := 1) le_rfl (by simp)
  have hU' : d.symm ⁻¹' (U ∩ u) ∈ 𝓝 (0 : T) :=
    (d.continuousAt_symm h0d).preimage_mem_nhds (hInv0.symm ▸ (inter_mem hU hu))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem (inter_mem (d.open_target.mem_nhds h0d) hU')
      (inter_mem hs ht)) (inter_mem hw hv))
  let e := (d.symm.restrOpen (Metric.ball 0 r) Metric.isOpen_ball).symm
  have hballD : Metric.ball (0 : T) r ⊆ d.target := fun z hz ↦ (hball hz).1.1.1
  have htarget : e.target = Metric.ball 0 r := inter_eq_right.mpr hballD
  have hsub (z : X) (hz : z ∈ e.source) : z ∈ d.source ∧ d z ∈ Metric.ball 0 r := hz
  have hxe : x ∈ e.source := by
    refine ⟨hxd, ?_⟩
    change d x ∈ Metric.ball 0 r
    rw [hd, hG0]
    exact Metric.mem_ball_self hr
  have hco (z : X) : e z = d z := rfl
  have hcoInv (z : T) : e.symm z = d.symm z := rfl
  have hUs (z : X) (hz : z ∈ e.source) : z ∈ U ∩ u := by
    have hm := (hball (hsub z hz).2).1.1.2
    change d.symm (d z) ∈ U ∩ u at hm
    rwa [d.left_inv (hsub z hz).1] at hm
  have hP : LipschitzWith 1 (fun z : E ↦ P (z - F x)) := by
    rw [lipschitzWith_iff_norm_sub_le]
    intro z y
    simpa only [← map_sub, sub_sub_sub_cancel_right, NNReal.coe_one, one_mul] using
      T.norm_orthogonalProjectionOnto_apply_le (z - y)
  have hDiffE : ContDiffOn ℝ 1 e e.source := by
    rw [show (e : X → T) = d from funext hco, hd]
    exact hC1G.mono fun z hz ↦ (hUs z hz).2
  refine ⟨r, e, N, hr, hxe, (fun z hz ↦ (hUs z hz).1), htarget, by rw [hco, hd, hG0],
    hDiffE, ?_, fun z _ ↦ (hco z).trans (congrFun hd z), hN0, hNder, ?_, ?_, ?_, hH, hHder, ?_, hP⟩
  · rw [htarget, show (e.symm : T → X) = d.symm from funext hcoInv]
    exact hC1.mono fun z hz ↦ (hball hz).2.1
  · rw [htarget]
    exact hC1N.mono fun z hz ↦ (hball hz).2.2
  · rw [htarget]
    exact hLipN.mono fun z hz ↦ (hball hz).1.2.1
  · intro v hv
    have hvd : v ∈ d.target := hballD (htarget ▸ hv)
    have hp : P (H v - F x) = v := by
      change G (d.symm v) = v
      rw [← hd, d.right_inv hvd]
    rw [hcoInv]
    change H v = F x + (v : E) + (Q (H v - F x) : E)
    rw [T.orthogonalProjectionOnto_orthogonal]
    change H v = F x + (v : E) + (H v - F x - T.starProjection (H v - F x))
    rw [← T.coe_orthogonalProjectionOnto_apply, hp]
    abel
  · rw [htarget, show (e.symm : T → X) = d.symm from funext hcoInv]
    exact hLipH.mono fun z hz ↦ (hball hz).1.2.2

/-- The Lipschitz distortion bound carries over to normalized Euclidean
Hausdorff measure with its same dimension-dependent factor. -/
public theorem euclideanHausdorffMeasure_image_le_of_lipschitzOnWith
    {X Y : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {g : X → Y} {s : Set X} {K : ℝ≥0} (hg : LipschitzOnWith K g s) (d : ℕ) :
    μHE[d] (g '' s) ≤ (K : ℝ≥0∞) ^ d * μHE[d] s := by
  have h := hg.hausdorffMeasure_image_le (Nat.cast_nonneg d : (0 : ℝ) ≤ (d : ℝ))
  rw [ENNReal.rpow_natCast] at h
  simp only [euclideanHausdorffMeasure_def, smul_apply, ENNReal.smul_def, smul_eq_mul]
  rw [mul_left_comm]
  gcongr

/-- A real two-dimensional inner product space has calibrated open-ball
area `π * r²` in its intrinsic metric. -/
public theorem euclideanHausdorffArea_ball_of_finrank_two
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (hDim : Module.finrank ℝ V = 2) (v : V)
    {r : ℝ} (hr : 0 ≤ r) :
    μHE[2] (Metric.ball v r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  let basis : OrthonormalBasis (Fin 2) ℝ V :=
    (stdOrthonormalBasis ℝ V).reindex (finCongr hDim)
  let L := basis.repr.toIsometryEquiv
  have h := L.isometry.euclideanHausdorffMeasure_image (d := 2) (Metric.ball v r)
  rw [L.image_ball] at h
  rw [← h, EuclideanSpace.euclideanHausdorffMeasure_eq_volume, EuclideanSpace.volume_ball_fin_two,
    ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]

/-- A fixed local sheet over a two-dimensional tangent ball has a
two-sided normalized area estimate on sufficiently small positive
ambient radii. The exact inverse projection controls every point in
the fixed sheet that lies in the small ambient ball. -/
public theorem eventually_normalized_area_bounds_of_c1_graph
    {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hDim : Module.finrank ℝ V = 2)
    {g : V → E} {P : E → V} {A : V →L[ℝ] E} {R : ℝ} (hR : 0 < R)
    (hg : ContDiffAt ℝ 1 g 0) (hg' : HasFDerivAt g A 0) (hA : ‖A‖ ≤ 1)
    (hP : LipschitzWith 1 P) (hInv : EqOn (P ∘ g) id (Metric.ball 0 R))
    {ε : ℝ≥0} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      let m := μHE[2] ((g '' Metric.ball 0 R) ∩ Metric.ball (g 0) r)
      m ≠ ⊤ ∧ ((1 + (ε : ℝ)) ^ 2)⁻¹ ≤ m.toReal / (Real.pi * r ^ 2) ∧
        m.toReal / (Real.pi * r ^ 2) ≤ (1 + (ε : ℝ)) ^ 2 := by
  let K : ℝ≥0 := 1 + ε
  have hK : 1 ≤ (K : ℝ) := by simp [K]
  have hKpos : 0 < (K : ℝ) := zero_lt_one.trans_le hK
  have hKA : ‖A‖₊ < K := by
    have hle : ‖A‖₊ ≤ 1 := hA
    exact hle.trans_lt (by simpa [K] using add_lt_add_left hε 1)
  obtain ⟨W, hW, hLip⟩ := (hg.hasStrictFDerivAt hg' one_ne_zero)
    |>.exists_lipschitzOnWith_of_nnNorm_lt K hKA
  obtain ⟨δ, hδ, hδW⟩ := Metric.mem_nhds_iff.mp hW
  filter_upwards [Ioo_mem_nhdsGT (lt_min hR hδ)] with r hr
  have hr0 : 0 < r := hr.1
  have hrR : r ≤ R := hr.2.le.trans (min_le_left _ _)
  have hrδ : r ≤ δ := hr.2.le.trans (min_le_right _ _)
  have hsmall : Metric.ball (0 : V) r ⊆ Metric.ball 0 R := Metric.ball_subset_ball hrR
  have hsmallW : Metric.ball (0 : V) r ⊆ W := (Metric.ball_subset_ball hrδ).trans hδW
  have hratio : r / (K : ℝ) ≤ r := div_le_self hr0.le hK
  have hratio0 : 0 < r / (K : ℝ) := div_pos hr0 hKpos
  have hsub : Metric.ball (0 : V) (r / (K : ℝ)) ⊆ Metric.ball 0 r :=
    Metric.ball_subset_ball hratio
  have hP0 : P (g 0) = 0 := hInv (Metric.mem_ball_self hR)
  let S := (g '' Metric.ball 0 R) ∩ Metric.ball (g 0) r
  have hlower : g '' Metric.ball 0 (r / (K : ℝ)) ⊆ S := by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨mem_image_of_mem _ (hsmall (hsub hv)), ?_⟩
    have hdist := lipschitzOnWith_iff_dist_le_mul.mp hLip v (hsmallW (hsub hv)) 0
      (hsmallW (Metric.mem_ball_self hr0))
    have hv' : dist v 0 < r / (K : ℝ) := hv
    have hlt : (K : ℝ) * dist v 0 < r := by
      rw [mul_comm]
      exact (lt_div_iff₀ hKpos).mp hv'
    exact hdist.trans_lt hlt
  have hupper : S ⊆ g '' Metric.ball 0 r := by
    rintro _ ⟨⟨v, hv, rfl⟩, hb⟩
    have hp := lipschitzWith_iff_dist_le_mul.mp hP (g v) (g 0)
    have hpv : P (g v) = v := hInv hv
    rw [hpv, hP0, NNReal.coe_one, one_mul] at hp
    exact mem_image_of_mem _ (hp.trans_lt hb)
  have hImage : P '' (g '' Metric.ball 0 (r / (K : ℝ))) = Metric.ball 0 (r / (K : ℝ)) := by
    rw [← image_comp, EqOn.image_eq (hInv.mono (hsub.trans hsmall)), image_id]
  have hmassL : ENNReal.ofReal (Real.pi * (r / (K : ℝ)) ^ 2) ≤ μHE[2] S := by
    rw [← euclideanHausdorffArea_ball_of_finrank_two hDim 0 hratio0.le, ← hImage]
    have h := euclideanHausdorffMeasure_image_le_of_lipschitzOnWith hP.lipschitzOnWith 2
      (s := g '' Metric.ball 0 (r / (K : ℝ)))
    simp only [ENNReal.coe_one, one_pow, one_mul] at h
    exact h.trans (measure_mono hlower)
  have hmassU : μHE[2] S ≤ ENNReal.ofReal ((K : ℝ) ^ 2 * (Real.pi * r ^ 2)) := by
    refine (measure_mono hupper).trans ?_
    have h := euclideanHausdorffMeasure_image_le_of_lipschitzOnWith (hLip.mono hsmallW) 2
    rw [euclideanHausdorffArea_ball_of_finrank_two hDim 0 hr0.le] at h
    simpa only [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow K.coe_nonneg,
      ENNReal.ofReal_coe_nnreal] using h
  have hfin : μHE[2] S ≠ ⊤ := (hmassU.trans_lt ENNReal.ofReal_lt_top).ne
  have hmassLR : Real.pi * (r / (K : ℝ)) ^ 2 ≤ (μHE[2] S).toReal := by
    have h := ENNReal.toReal_mono hfin hmassL
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  have hmassUR : (μHE[2] S).toReal ≤ (K : ℝ) ^ 2 * (Real.pi * r ^ 2) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmassU
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  have hden : 0 < Real.pi * r ^ 2 := by positivity
  change μHE[2] S ≠ ⊤ ∧ ((K : ℝ) ^ 2)⁻¹ ≤ (μHE[2] S).toReal / (Real.pi * r ^ 2) ∧ _
  refine ⟨hfin, (le_div_iff₀ hden).mpr ?_, (div_le_iff₀ hden).mpr hmassUR⟩
  convert hmassLR using 1
  rw [div_pow, div_eq_mul_inv]
  ring

/-- The Euclidean Hausdorff density of the fixed C¹ graph at its center
is one. The same material graph and its enclosing tangent ball are used
for all ambient radii in the limit. -/
public theorem tendsto_normalized_area_of_c1_graph
    {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hDim : Module.finrank ℝ V = 2)
    {g : V → E} {P : E → V} {A : V →L[ℝ] E} {R : ℝ} (hR : 0 < R)
    (hg : ContDiffAt ℝ 1 g 0) (hg' : HasFDerivAt g A 0) (hA : ‖A‖ ≤ 1)
    (hP : LipschitzWith 1 P) (hInv : EqOn (P ∘ g) id (Metric.ball 0 R)) :
    Tendsto (fun r : ℝ ↦ (μHE[2] ((g '' Metric.ball 0 R) ∩ Metric.ball (g 0) r)).toReal /
      (Real.pi * r ^ 2)) (𝓝[>] 0) (𝓝 1) := by
  have hLower : ContinuousAt (fun v : ℝ ↦ ((1 + v) ^ 2)⁻¹) 0 := by
    apply ContinuousAt.inv₀
    · fun_prop
    · norm_num
  have hUpper : ContinuousAt (fun v : ℝ ↦ (1 + v) ^ 2) 0 := by fun_prop
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hEv : ∀ᶠ v : ℝ in 𝓝[>] 0, a < ((1 + v) ^ 2)⁻¹ := by
      apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
      exact hLower.eventually (isOpen_Ioi.mem_nhds (by simpa using ha))
    have hpos : ∀ᶠ v : ℝ in 𝓝[>] (0 : ℝ), 0 < v := self_mem_nhdsWithin
    obtain ⟨v, hv, hlt⟩ := (hpos.and hEv).exists
    let ε : ℝ≥0 := ⟨v, hv.le⟩
    filter_upwards [eventually_normalized_area_bounds_of_c1_graph hDim hR hg hg' hA hP hInv
      (ε := ε) hv] with r hr
    exact hlt.trans_le hr.2.1
  · intro b hb
    have hEv : ∀ᶠ v : ℝ in 𝓝[>] 0, (1 + v) ^ 2 < b := by
      apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
      exact hUpper.eventually (isOpen_Iio.mem_nhds (by simpa using hb))
    have hpos : ∀ᶠ v : ℝ in 𝓝[>] (0 : ℝ), 0 < v := self_mem_nhdsWithin
    obtain ⟨v, hv, hlt⟩ := (hpos.and hEv).exists
    let ε : ℝ≥0 := ⟨v, hv.le⟩
    filter_upwards [eventually_normalized_area_bounds_of_c1_graph hDim hR hg hg' hA hP hInv
      (ε := ε) hv] with r hr
    exact hr.2.2.trans_lt hlt

/-- A regular real C¹ surface parametrization has an injective open
material neighborhood inside any given neighborhood, whose image has
normalized Euclidean Hausdorff density one at the base point. The area
in the assertion is computed on this single fixed sheet. -/
public theorem exists_local_sheet_with_unit_euclideanHausdorff_density
    {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hDim : Module.finrank ℝ X = 2)
    {F : X → E} {x : X} (hF : ContDiffAt ℝ 1 F x) (hImm : Injective (fderiv ℝ F x))
    {U : Set X} (hU : U ∈ 𝓝 x) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ InjOn F W ∧
      Tendsto (fun r : ℝ ↦ (μHE[2] ((F '' W) ∩ Metric.ball (F x) r)).toReal /
        (Real.pi * r ^ 2)) (𝓝[>] 0) (𝓝 1) := by
  let T := LinearMap.range (fderiv ℝ F x).toLinearMap
  let P (z : E) := T.orthogonalProjectionOnto (z - F x)
  have hT : Module.finrank ℝ T = 2 :=
    (LinearEquiv.ofInjective (fderiv ℝ F x).toLinearMap hImm).finrank_eq.symm.trans hDim
  obtain ⟨R, e, _, hR, hxe, heU, hTarget, he0, _, _, hE, _, _, _, _, _, hC1, hDer, _, hP⟩ :=
    exists_c1_tangent_graph_metric hF hImm hU (ε := 1) one_pos
  let g : T → E := F ∘ e.symm
  have hInv : EqOn (P ∘ g) id (Metric.ball 0 R) := by
    intro v hv
    have hv' : v ∈ e.target := hTarget.symm ▸ hv
    change P (F (e.symm v)) = v
    exact (hE (e.map_target hv')).symm.trans (e.right_inv hv')
  have hg0 : g 0 = F x := by
    change F (e.symm 0) = F x
    rw [← he0, e.left_inv hxe]
  have hImage : g '' Metric.ball 0 R = F '' e.source := by
    rw [← hTarget]
    change (F ∘ e.symm) '' e.target = F '' e.source
    rw [image_comp, e.symm_image_target_eq_source]
  have hInj : InjOn F e.source := by
    intro u hu v hv h
    apply e.injOn hu hv
    exact (hE hu).trans ((congrArg P h).trans (hE hv).symm)
  refine ⟨e.source, e.open_source, hxe, heU, hInj, ?_⟩
  have hC1g : ContDiffAt ℝ 1 g 0 := hC1
  simpa only [hImage, hg0] using
    tendsto_normalized_area_of_c1_graph hT hR hC1g hDer T.norm_subtypeL_le hP hInv

end LeanGeometry.Ilmanen1995
