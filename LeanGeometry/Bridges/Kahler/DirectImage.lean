module

public import LeanGeometry.Bridges.Kahler.DirectImageCurvature
public import LeanGeometry.Bridges.Kahler.DirectFamilyIntegral
import LeanGeometry.Geometry.Kahler.DirectImageJacobian
import LeanGeometry.Bridges.Kahler.FiberVarianceStokes

/-! # Semipositive anticanonical direct image in a holomorphic trivialization

Xu–Zhang, Lemma 3.2, in the case of a holomorphic trivialization over a
base open set. The ambient volume may be any smooth positive density of
semipositive curvature. Its actual pushforward has a smooth positive density
equal to the squared frame norm, up to the single fixed normalization
constant from the Euclidean splitting. The proof evaluates its curvature
in every base direction via the complex score on the same compact fiber.

A general holomorphic submersion need not admit such a trivialization.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Complex Set MeasureTheory Function
open scoped ContDiff Manifold ENNReal

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)

variable {n d r : ℕ} {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]
    [ChartedSpace V(n) X] [ChartedSpace V(r) N]
    [IsManifold I(n) ω X] [IsManifold I(r) ω N]
    [T2Space N] [CompactSpace N] [ConnectedSpace N] {b : ↥(closedForms r N)}
    {s : Set V(d)}

/-- In a holomorphic frame the vertical Jacobian and base Jacobian occur
together. The full formula proves smoothness and semipositivity of the
mass for any reference Kähler metric on the compact fiber. -/
theorem IsPositiveForm.directImageMass_curvature_of_jacobian (hb : IsPositiveForm b)
    (P : V(n) ≃L[ℂ] (V(d) × V(r))) (Θ : PositiveVolume n X)
    (T : V(d) × N → X) (Ω : V(d) → PositiveVolume r N)
    (hs : IsOpen s) (hc : ∀ y ∈ s, ∀ x, ContinuousAt T (y,x))
    (hΩ : ∀ y ∈ s, ∀ (e : Chart r N) (v : V(r)), v ∈ e.val.target →
      ∀ q : Chart n X, T (y,e.val.symm v) ∈ q.val.source →
        let F := fun p : V(d) × V(r) ↦ q.val (T (p.1,e.val.symm p.2))
        ContDiffAt ℂ ω F (y,v) ∧
          (Ω y).density e v =
            normSq (fderiv ℂ (F ∘ P) (P.symm (y,v))).toLinearMap.det *
              Θ.density q (F (y,v)))
    (hR : ∀ y ∈ s, ∀ x (q : Chart n X), T (y,x) ∈ q.val.source →
      ∀ u, 0 ≤ (ricciVolume Θ).val q (q.val (T (y,x))) ![u,I • u])
    {C : ℝ} (hC : 0 < C) :
    letI : MeasurableSpace N := borel N
    let m := fun t ↦ C * (hb.measureOfVolume (Ω t)).real univ
    ContDiffOn ℝ ∞ m s ∧ ∀ t ∈ s, 0 < m t ∧
      ∀ v, 0 ≤ -(localDDC (Real.log ∘ m) t ![v,I • v]) := by
  refine hb.directImageMass_curvature P Ω hs ?_ hC
  intro e p hy hz
  let x := e.val.symm (P p).2
  let q := achart V(n) (T ((P p).1,x))
  have hq : T ((P p).1,x) ∈ q.val.source := mem_chart_source _ _
  obtain ⟨hd,he⟩ := directFamily_log_density_curvature P Θ T Ω hs hc hΩ e hy hz q hq
  refine ⟨hd, fun u ↦ ?_⟩
  rw [he, map_smul]
  exact hR _ hy x q hq _

variable [T2Space X] [SigmaCompactSpace X] {w : ↥(closedForms n X)}

/-- The pushforward restricted to a holomorphic trivialization has the
indicated smooth positive density on its base domain, extended by zero
outside. The same normalization constant works for all ambient volumes.
Only the curvature on this part of the total space enters the estimate. -/
theorem exists_directImage_of_trivialization (hw : IsPositiveForm w) (hb : IsPositiveForm b)
    (P : V(n) ≃L[ℂ] (V(d) × V(r))) (T : OpenPartialHomeomorph (V(d) × N) X)
    (hs : T.source = s ×ˢ univ)
    (hT : ContMDiffOn (I(d).prod I(r)) I(n) ω T T.source)
    (hR : ContMDiffOn I(n) (I(d).prod I(r)) ω T.symm T.target)
    (Z : X → V(d)) (hZ : @Measurable X V(d) (borel X) _ Z)
    (hbase : ∀ x ∈ T.target, (T.symm x).1 = Z x) :
    ∃ C : ℝ, 0 < C ∧ ∀ Θ : PositiveVolume n X,
      (∀ (q : Chart n X) z, z ∈ q.val.target → q.val.symm z ∈ T.target →
        ∀ u, 0 ≤ (ricciVolume Θ).val q z ![u,I • u]) →
      letI : MeasurableSpace X := borel X
      letI : MeasurableSpace N := borel N
      let J := (euclideanModelEquiv d).symm
      ∃ m : V(d) → ℝ, ContDiffOn ℝ ∞ m s ∧
        (∀ y (hy : y ∈ s),
          m y = C * (hb.measureOfVolume (directFiberVolume P T hT hR Θ y
            (fun x ↦ by rw [hs]; exact ⟨hy,trivial⟩))).real univ ∧
          0 < m y ∧ ∀ v, 0 ≤ -(localDDC (Real.log ∘ m) y ![v,I • v])) ∧
        ((hw.measureOfVolume Θ).restrict T.target).map (euclideanModelEquiv d ∘ Z) =
          (volume : Measure E(d)).withDensity
            ((J ⁻¹' s).indicator (fun p ↦ ENNReal.ofReal (m (J p)))) := by
  let : MeasurableSpace X := borel X
  let : MeasurableSpace N := borel N
  obtain ⟨k,hk,hmap⟩ := euclideanSplit_map_volume P
  let C := k * 2 ^ n / 2 ^ r
  have hC : 0 < C := div_pos (mul_pos hk (pow_pos zero_lt_two n)) (pow_pos zero_lt_two r)
  refine ⟨C,hC,fun Θ hn ↦ ?_⟩
  let J := (euclideanModelEquiv d).symm
  have ho : IsOpen s := by
    let x := Classical.arbitrary N
    have he : s = (fun t ↦ (t,x)) ⁻¹' T.source := by
      rw [hs]
      ext t
      exact ⟨fun ht ↦ ⟨ht,trivial⟩, fun h ↦ h.1⟩
    rw [he]
    exact T.open_source.preimage (continuous_id.prodMk continuous_const)
  have ht (t : V(d)) (h : t ∈ s) (x : N) : (t,x) ∈ T.source := by
    rw [hs]
    exact ⟨h,trivial⟩
  obtain ⟨Ω,hd,hμ⟩ := exists_directFamily_of_trivialization P T hs hT hR Θ hb hw Z hZ
    hbase hk hmap
  let m := fun t ↦ C * (hb.measureOfVolume (Ω t)).real univ
  have hr (y : V(d)) (hy : y ∈ s) (x : N) (q : Chart n X) (hq : T (y,x) ∈ q.val.source) :=
    hn q _ (q.val.map_source hq) (by rw [q.val.left_inv hq]; exact T.map_source (ht y hy x))
  obtain ⟨hm,hpos⟩ := hb.directImageMass_curvature_of_jacobian P Θ T Ω ho
    (fun y hy x ↦ T.continuousAt (ht y hy x)) hd hr hC
  refine ⟨m,hm,fun y hy ↦ ⟨?_,hpos y hy⟩,?_⟩
  · have he : Ω y = directFiberVolume P T hT hR Θ y (ht y hy) := by
      apply volume_ext
      intro e z hz
      let q := achart V(n) (T (y,e.val.symm z))
      have hq : T (y,e.val.symm z) ∈ q.val.source := mem_chart_source _ _
      exact (hd y hy e z hz q hq).2.trans
        (directFiberVolume_density_chart P T e hT hR (ht y hy) Θ hz q hq).2.symm
    dsimp only [m]
    rw [he]
  have h := (hμ 1 measurable_const).2
  rw [withDensity_one] at h
  refine h.trans (congrArg (Measure.withDensity (volume : Measure E(d))) ?_)
  refine congrArg (indicator (J ⁻¹' s)) ?_
  funext p
  let μ := hb.measureOfVolume (Ω (J p))
  let : IsFiniteMeasure μ := hb.measureOfVolume_finite _
  change ENNReal.ofReal C * (∫⁻ _ : N, 1 ∂μ) = ENNReal.ofReal (C * μ.real univ)
  rw [lintegral_one, ENNReal.ofReal_mul hC.le, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

end LeanGeometry.Kahler
