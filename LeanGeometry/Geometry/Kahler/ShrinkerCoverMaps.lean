module

public import LeanGeometry.Geometry.Kahler.ShrinkerCoverForm
public import LeanGeometry.Geometry.Kahler.RealMetric

/-!
# Local holomorphic isometries of the lifted Kähler metric

The projection and every deck transformation preserve the form in
holomorphic coordinates. For the real length metric the differential
of the projection is the identity in the preferred coordinates.
-/

public section

namespace LeanGeometry.Kahler

open KAWA Filter Manifold
open scoped ContDiff Manifold Topology

variable {n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X] {p : Y → X} (hp : IsLocalHomeomorph p)

local notation "V" => (Fin n → ℂ)
local notation "J" => realEuclideanModel n
local notation "CY" => IsLocalHomeomorph.chartedSpaceComap (H := V) hp
local notation "C" => @Chart n Y _ CY

/-- A deck homeomorphism is holomorphic in the atlas lifted from the base. -/
theorem contMDiff_deck (d : Y ≃ₜ Y) (hd : ∀ x, p (d x) = p x) :
    letI := CY
    ContMDiff 𝓘(ℂ, V) 𝓘(ℂ, V) ω d := by
  let := CY
  apply hp.contMDiff_chartedSpaceComap_iff.mpr
  refine ⟨d.continuous, ?_⟩
  rw [show p ∘ d = p from funext hd]
  exact hp.contMDiff_chartedSpaceComap

/-- A potential lifted from the base is unchanged by a deck homeomorphism. -/
theorem liftPotential_deck_apply (f : C^∞⟮𝓘(ℝ, V), X; ℝ⟯)
    (d : Y ≃ₜ Y) (hd : ∀ x, p (d x) = p x) (y : Y) :
    liftPotential hp f (d y) = liftPotential hp f y := by
  rw [liftPotential_apply, liftPotential_apply, hd]

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

/-- The projection is holomorphic and pulls back the Kähler pairing in arbitrary charts. -/
theorem liftClosed_projection_chart (w : ↥(closedForms n X)) (e : C) (q : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (hq : p (e.val.symm z) ∈ q.val.source) :
    let G : V → V := q.val ∘ p ∘ e.val.symm
    ContDiffAt ℂ ω G z ∧ ∀ u v : V,
      (liftClosed hp w).val e z ![u, v] =
        w.val q (G z) ![fderiv ℂ G z u, fderiv ℂ G z v] := by
  intro G
  have hq' : (coverBaseChart hp e).val.symm z ∈ q.val.source := by
    rwa [← coverBaseChart_symm_apply hp e hz]
  have he : G =ᶠ[𝓝 z] q.val ∘ (coverBaseChart hp e).val.symm := by
    filter_upwards [e.val.open_target.eventually_mem hz] with y hy
    change q.val (p (e.val.symm y)) = q.val ((coverBaseChart hp e).val.symm y)
    rw [coverBaseChart_symm_apply hp e hy]
  refine ⟨(chart_change_contDiffAt (coverBaseChart hp e) q
    (coverBaseChart_target hp e hz) hq').congr_of_eventuallyEq he, ?_⟩
  intro u v
  rw [liftClosed_apply hp w e hz, he.eq_of_nhds, he.fderiv_eq]
  exact w.property.2.2 _ _ _ (coverBaseChart_target hp e hz) hq' u v

/-- A deck homeomorphism is a local holomorphic isometry of the lifted form. -/
theorem liftClosed_deck_chart (w : ↥(closedForms n X))
    (d : Y ≃ₜ Y) (hd : ∀ x, p (d x) = p x) (e q : C)
    {z : V} (hz : z ∈ e.val.target) (hq : d (e.val.symm z) ∈ q.val.source) :
    let G : V → V := q.val ∘ d ∘ e.val.symm
    ContDiffAt ℂ ω G z ∧ ∀ u v : V,
      (liftClosed hp w).val e z ![u, v] =
        (liftClosed hp w).val q (G z) ![fderiv ℂ G z u, fderiv ℂ G z v] := by
  intro G
  have hq' : (coverBaseChart hp e).val.symm z ∈ (coverBaseChart hp q).val.source := by
    rw [← coverBaseChart_symm_apply hp e hz, ← hd (e.val.symm z)]
    exact coverBaseChart_source hp q hq
  have he : G =ᶠ[𝓝 z] (coverBaseChart hp q).val ∘ (coverBaseChart hp e).val.symm := by
    filter_upwards [e.val.open_target.eventually_mem hz] with y hy
    change q.val (d (e.val.symm y)) = (coverBaseChart hp q).val ((coverBaseChart hp e).val.symm y)
    rw [coverBaseChart_apply hp q, hd, coverBaseChart_symm_apply hp e hy]
  refine ⟨(chart_change_contDiffAt (coverBaseChart hp e) (coverBaseChart hp q)
    (coverBaseChart_target hp e hz) hq').congr_of_eventuallyEq he, ?_⟩
  intro u v
  have ht : G z ∈ q.val.target := q.val.map_source hq
  rw [liftClosed_apply hp w e hz, liftClosed_apply hp w q ht, he.eq_of_nhds, he.fderiv_eq]
  exact w.property.2.2 _ _ _ (coverBaseChart_target hp e hz) hq' u v

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] in
/-- The real derivative of the projection is the identity in preferred coordinates. -/
theorem mfderiv_chartedSpaceComap (y : Y) :
    letI := CY
    mfderiv J J p y = ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin n)) := by
  let := CY
  have he : writtenInExtChartAt J J y p =ᶠ[𝓝 (extChartAt J y y)] id := by
    filter_upwards [extChartAt_target_mem_nhds (I := J) y] with z hz
    change extChartAt J (p y) (p ((extChartAt J y).symm z)) = z
    rw [← hp.extChartAt_chartedSpaceComap_apply y ((extChartAt J y).symm z)]
    exact (extChartAt J y).right_inv hz
  have hm : MDifferentiableAt J J p y :=
    (hp.contMDiff_chartedSpaceComap (I := J) (n := ∞) y).mdifferentiableAt (by simp)
  rw [hm.mfderiv_abuse, ModelWithCorners.range_eq_univ, fderivWithin_univ, he.fderiv_eq, fderiv_id]

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] in
/-- The Kähler pairings intertwine through the real derivative of the projection. -/
theorem realMetricAt_liftClosed (w : ↥(closedForms n X)) (y : Y) :
    letI := CY
    ∀ (u v : TangentSpace J y), realMetricAt (liftClosed hp w) y u v =
      realMetricAt w (p y) (mfderiv J J p y u) (mfderiv J J p y v) := by
  let := CY
  intro u v
  rw [mfderiv_chartedSpaceComap hp y]
  simp only [realMetricAt_apply]
  rw [liftClosed_apply_achart hp w y ((chartAt V y).map_source (mem_chart_source V y)),
    hp.chartAt_chartedSpaceComap_apply]
  rfl

end LeanGeometry.Kahler
