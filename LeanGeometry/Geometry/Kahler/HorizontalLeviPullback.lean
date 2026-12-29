module

public import LeanGeometry.Geometry.Kahler.HorizontalLeaves
public import LeanGeometry.Geometry.Kahler.VolumeRicci
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! # Horizontal geometry of a pulled-back Levi form

In Xu–Zhang §3, the potential factors through the regular base and the
raised Levi form is a projection. The chart calculation uses only a germ
of the factorization. The base metric can vary, and the conclusions hold
before the second Bochner argument.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Complex Filter Matrix Set
open scoped Topology Manifold ContDiff

variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V(" k ")" => (Fin k → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "B" => EuclideanSpace ℂ (Fin d)
local notation "T" => euclideanModelEquiv d
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯

/-- The pullback identity for the two-form uses only the local base potential
and the holomorphic map in a single chart. -/
theorem ddC_apply_of_eventuallyEq_comp (p : FunR) (e : Chart n X)
    {z : V(n)} (hz : z ∈ e.val.target) {A : V(n) → V(d)} {H : V(d) → ℝ}
    (hA : ContDiffAt ℂ 2 A z) (hH : ContDiffAt ℝ 2 H (A z))
    (hp : p ∘ e.val.symm =ᶠ[𝓝 z] H ∘ A) (u v : V(n)) :
    (ddC n X p).val e z ![u, v] = localDDC H (A z) ![fderiv ℂ A z u, fderiv ℂ A z v] := by
  rw [ddC_apply p e hz]
  change localDDC (p ∘ e.val.symm) z ![u, v] = _
  rw [localDDC_congr hp]
  exact extDeriv_dC_comp_complex hH hA u v

/-- The smooth two-form is the pullback on every chart, even at critical points. -/
theorem ddC_apply_of_comp_holomorphic (Z : X → V(d))
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (p : FunR) (H : V(d) → ℝ) (hH : ContDiff ℝ ∞ H) (hp : ∀ x, p x = H (Z x))
    (e : Chart n X) {z : V(n)} (hz : z ∈ e.val.target) (u v : V(n)) :
    let D := fderiv ℂ (Z ∘ e.val.symm) z
    (ddC n X p).val e z ![u, v] = localDDC H (Z (e.val.symm z)) ![D u, D v] :=
  ddC_apply_of_eventuallyEq_comp p e hz ((hh e z hz).of_le (by simp))
    (hH.contDiffAt.of_le (by simp)) (Eventually.of_forall fun _ ↦ hp _) u v

/-- In the real chart, the second argument of the pulled-back form is rotated
by the complex structure on the base. -/
theorem chartRealMetric_ddC_of_eventuallyEq_comp (p : FunR) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) {A : V(n) → V(d)} {H : V(d) → ℝ}
    (hA : ContDiffAt ℂ 2 A (S y)) (hH : ContDiffAt ℝ 2 H (A (S y)))
    (hp : p ∘ e.val.symm =ᶠ[𝓝 (S y)] H ∘ A) (u v : E) :
    let F := A ∘ S
    chartRealMetric (ddC n X p) e y u v =
      localDDC H (F y) ![fderiv ℝ F y u, I • fderiv ℝ F y v] := by
  intro F
  have hF : HasFDerivAt F (((fderiv ℂ A (S y)).restrictScalars ℝ).comp
      (S).toContinuousLinearMap) y :=
    ((hA.differentiableAt two_ne_zero).hasFDerivAt.restrictScalars ℝ).comp y (S).hasFDerivAt
  rw [chartRealMetric, realMetricPairing_apply,
    ddC_apply_of_eventuallyEq_comp p e hy hA hH hp, map_smul, hF.fderiv]
  rfl

/-- The real metric of a composed potential is the pullback by the real
differential of the same holomorphic map. -/
theorem chartRealMetric_ddC_of_comp_holomorphic (Z : X → V(d))
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (p : FunR) (H : V(d) → ℝ) (hH : ContDiff ℝ ∞ H) (hp : ∀ x, p x = H (Z x))
    (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) (u v : E) :
    let F := (Z ∘ e.val.symm) ∘ S
    chartRealMetric (ddC n X p) e y u v =
      localDDC H (F y) ![fderiv ℝ F y u, I • fderiv ℝ F y v] :=
  chartRealMetric_ddC_of_eventuallyEq_comp p e hy ((hh e _ hy).of_le (by simp))
    (hH.contDiffAt.of_le (by simp)) (Eventually.of_forall fun _ ↦ hp _) u v

/-- The three vertical kernels agree, and the metric identity holds if
just the first vector is fixed by the raised Levi form. For a projection
these fixed vectors are precisely the horizontal vectors. -/
theorem IsPositiveForm.horizontal_isometry_of_local_levi_pullback (hw : IsPositiveForm w)
    (p : FunR) (e : Chart n X) {z : V(n)} (hz : z ∈ e.val.target)
    {A : V(n) → V(d)} {H : V(d) → ℝ}
    (hA : ContDiffAt ℂ 2 A z) (hH : ContDiffAt ℝ 2 H (A z))
    (hp : p ∘ e.val.symm =ᶠ[𝓝 z] H ∘ A)
    (hpos : ∀ v, localDDC H (A z) ![v, I • v] = 0 → v = 0) :
    let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
    let D := fderiv ℂ A z
    (∀ u, P *ᵥ u = 0 ↔ D u = 0) ∧
    (∀ u, (∀ v, (ddC n X p).val e z ![u, v] = 0) ↔ D u = 0) ∧
    (∀ u v, P *ᵥ u = u → w.val e z ![u, I • v] = localDDC H (A z) ![D u, I • D v]) := by
  intro P D
  let R := euclideanModelEquiv n
  have hz' : S (R z) ∈ e.val.target := by rwa [ContinuousLinearEquiv.symm_apply_apply]
  have hb (u v) : w.val e z ![P *ᵥ u, I • v] = localDDC H (A z) ![D u, I • D v] := by
    have hr := hw.chartRealMetric_raised (ddC n X p) e hz' (R u) (R v)
    simpa only [R, chartRealMetric, realMetricPairing_apply, ContinuousLinearEquiv.symm_apply_apply,
      ddC_apply_of_eventuallyEq_comp p e hz hA hH hp, map_smul] using hr
  refine ⟨fun u ↦ ⟨fun hu ↦ hpos _ ?_, fun hu ↦ ?_⟩, fun u ↦ ⟨?_, ?_⟩, fun u v hu ↦ ?_⟩
  · rw [← hb, hu, (w.val e z).map_coord_zero (0 : Fin 2) rfl]
  · by_contra hn
    apply (hw e z hz _ hn).ne'
    rw [hb, hu, (localDDC H (A z)).map_coord_zero (0 : Fin 2) rfl]
  · intro hu
    have ht := hu (I • u)
    rw [ddC_apply_of_eventuallyEq_comp p e hz hA hH hp, map_smul] at ht
    exact hpos _ ht
  · intro hu v
    rw [ddC_apply_of_eventuallyEq_comp p e hz hA hH hp, show fderiv ℂ A z u = 0 from hu,
      (localDDC H (A z)).map_coord_zero (0 : Fin 2) rfl]
  · simpa only [hu] using hb u v

private theorem realMetricPairing_localDDC_symm {H : V(d) → ℝ} {z : V(d)}
    (hH : ContDiffAt ℝ 2 H z) (u v : B) :
    realMetricPairing (localDDC H z) u v = realMetricPairing (localDDC H z) v u := by
  rw [realMetricPairing_apply, realMetricPairing_apply, localDDC, extDeriv_dC_eq hH,
    extDeriv_dC_eq hH, ← dotProduct_leviMatrix, ← dotProduct_leviMatrix, mulVec_smul,
    mulVec_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    I_mul_im, I_mul_im, ← star_hermitian_pairing (isHermitian_leviMatrix hH),
    Complex.star_def, conj_re]

private theorem differentiableAt_realMetricPairing_localDDC {H : V(d) → ℝ} {z : V(d)}
    (hH : ContDiffAt ℝ 3 H z) :
    DifferentiableAt ℝ (fun q ↦ realMetricPairing (localDDC H q)) z := by
  have hd := (dC (Fin d)).contDiff.contDiffAt.comp z (hH.fderiv_right (m := 2) (by norm_num))
  have hdd :=
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ V(d) ℝ
      (n := 1)).contDiff.contDiffAt.comp z (hd.fderiv_right (m := 1) (by norm_num))
  have hr : DifferentiableAt ℝ (realMetricPairing (n := d)) (localDDC H z) :=
    ContinuousLinearMap.differentiableAt _
  exact hr.comp z hdd.differentiableAt_one

/-- Involutivity and total geodesy in a single regular chart. It suffices that
the base Levi pairing have no nonzero null vector at the image point and that
the raised endomorphism be a projection at the source point. -/
theorem IsPositiveForm.horizontal_of_local_levi_pullback (hw : IsPositiveForm w)
    (p : FunR) (e : Chart n X) {y : E} (hy : S y ∈ e.val.target)
    {A : V(n) → V(d)} {H : V(d) → ℝ}
    (hA : ContDiffAt ℂ 2 A (S y)) (hH : ContDiffAt ℝ 3 H (A (S y)))
    (hp : p ∘ e.val.symm =ᶠ[𝓝 (S y)] H ∘ A)
    (hpos : ∀ v, localDDC H (A (S y)) ![v, I • v] = 0 → v = 0)
    {U W : E → E} (hu : DifferentiableAt ℝ U y) (hv : DifferentiableAt ℝ W y)
    (hU : ∀ᶠ x in 𝓝 y, ((metricMatrix w e (S x))⁻¹ * metricMatrix (ddC n X p) e (S x)) *ᵥ
      S (U x) = S (U x))
    (hV : ∀ᶠ x in 𝓝 y, ((metricMatrix w e (S x))⁻¹ * metricMatrix (ddC n X p) e (S x)) *ᵥ
      S (W x) = S (W x)) :
    let P := (metricMatrix w e (S y))⁻¹ * metricMatrix (ddC n X p) e (S y)
    let L := fderiv ℝ W y (U y) - fderiv ℝ U y (W y)
    let D := chartRealCovDeriv w e W y (U y)
    P ^ 2 = P → P *ᵥ S L = S L ∧ P *ᵥ S D = S D := by
  intro P L D hP
  let b := ddC n X p
  let F := T ∘ A ∘ S
  let k := fun q : B ↦ realMetricPairing (localDDC H ((T).symm q))
  have he : ∀ᶠ x in 𝓝 y, S x ∈ e.val.target :=
    (S).continuous.continuousAt.eventually (e.val.open_target.eventually_mem hy)
  have hU' := (he.and hU).mono fun x hx ↦
    (hw.chartRealMetric_sub_kernel_iff b e hx.1 (U x)).mpr hx.2
  have hV' := (he.and hV).mono fun x hx ↦
    (hw.chartRealMetric_sub_kernel_iff b e hx.1 (W x)).mpr hx.2
  refine ⟨(hw.chartRealMetric_sub_kernel_iff b e hy L).mp
    (closedForm_kernel_bracket (w - b) e hy hu hv hU' hV'), ?_⟩
  have hf : ContDiffAt ℝ 2 F y :=
    (T).contDiff.contDiffAt.comp y ((hA.restrict_scalars ℝ).comp y (S).contDiff.contDiffAt)
  have hH₂ := hH.of_le (m := 2) (by norm_num)
  have heq : (T).symm (F y) = A (S y) := (T).symm_apply_apply _
  have hk : DifferentiableAt ℝ k (F y) := by
    have hq : ContDiffAt ℝ 3 H ((T).symm (F y)) := heq.symm ▸ hH
    exact (differentiableAt_realMetricPairing_localDDC hq).comp (F y) (T).symm.differentiableAt
  have hs (u v) : k (F y) u v = k (F y) v u := by
    unfold k
    rw [heq]
    exact realMetricPairing_localDDC_symm hH₂ u v
  have hpos' (u) : k (F y) u u = 0 → u = 0 := by
    unfold k
    rw [heq, realMetricPairing_apply]
    exact fun h ↦ (T).symm.map_eq_zero_iff.mp (hpos _ h)
  refine (hw.chartRealMetric_sub_kernel_iff b e hy D).mp
    (hw.chartRealCovDeriv_horizontal_of_pullback b e hy hu hv hU' hV' hk hs hpos' hf ?_ hP)
  have hS : Tendsto S (𝓝 y) (𝓝 (S y)) := (S).continuous.continuousAt
  filter_upwards [he, hS.eventually (hA.eventually (by simp)), hS.eventually hp.eventuallyEq_nhds,
    (hA.continuousAt.tendsto.comp hS).eventually (hH₂.eventually (by simp))] with x hx ha hp' hh
  intro u v
  change chartRealMetric (ddC n X p) e x u v = _
  rw [chartRealMetric_ddC_of_eventuallyEq_comp p e hx ha hh hp']
  simp only [k, F, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply,
    realMetricPairing_apply, ContinuousLinearEquiv.comp_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]

/-- Horizontal involutivity and total geodesy for the pullback of a possibly
varying Levi pairing. No flatness or parallelism is required. -/
theorem IsPositiveForm.horizontal_of_levi_pullback (hw : IsPositiveForm w)
    (Z : X → V(d))
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (p : FunR) (H : V(d) → ℝ) (hH : ContDiff ℝ ∞ H) (hp : ∀ x, p x = H (Z x))
    (hpos : ∀ q v, localDDC H q ![v, I • v] = 0 → v = 0)
    (e : Chart n X) {y : E} (hy : S y ∈ e.val.target)
    {U W : E → E} (hu : DifferentiableAt ℝ U y) (hv : DifferentiableAt ℝ W y)
    (hU : ∀ᶠ x in 𝓝 y, ((metricMatrix w e (S x))⁻¹ * metricMatrix (ddC n X p) e (S x)) *ᵥ
      S (U x) = S (U x))
    (hV : ∀ᶠ x in 𝓝 y, ((metricMatrix w e (S x))⁻¹ * metricMatrix (ddC n X p) e (S x)) *ᵥ
      S (W x) = S (W x)) :
    let P := (metricMatrix w e (S y))⁻¹ * metricMatrix (ddC n X p) e (S y)
    let L := fderiv ℝ W y (U y) - fderiv ℝ U y (W y)
    let D := chartRealCovDeriv w e W y (U y)
    P ^ 2 = P → P *ᵥ S L = S L ∧ P *ᵥ S D = S D :=
  hw.horizontal_of_local_levi_pullback p e hy ((hh e _ hy).of_le (by simp))
    (hH.contDiffAt.of_le (by simp)) (Eventually.of_forall fun _ ↦ hp _) (hpos _) hu hv hU hV

end LeanGeometry.Kahler
