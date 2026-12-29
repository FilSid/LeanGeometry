module

public import LeanGeometry.Bridges.Kahler.DirectImageMass
public import LeanGeometry.Bridges.Kahler.DirectImageVariation
import LeanGeometry.Geometry.Kahler.DirectImageMixed
import LeanGeometry.Bridges.Kahler.FiberVarianceCurvatureEstimate
import LeanGeometry.Bridges.Kahler.FiberVarianceScalarCoordinates
import LeanGeometry.Bridges.Kahler.FiberVarianceStokes

/-! # Weighted variance of the base derivative of a family

The horizontal derivative of a local log density is global on the fixed
fiber, since fiber chart changes do not depend on the base point. Use a
ratio with the density on the central slice to construct this function.
Its weighted variance is bounded by the horizontal part of the ambient
curvature. The Kähler metric used in solving the fiber equation is arbitrary.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Complex Matrix Filter Set MeasureTheory Function
open scoped Manifold ContDiff Topology ComplexOrder

local notation "V(" m ")" => (Fin m → ℂ)
variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(r) X]
    [IsManifold 𝓘(ℂ, V(r)) ω X] {U : Set V(d)} {y : V(d)}
local notation "FunC" => C^∞⟮𝓘(ℝ, V(r)), X; 𝓘(ℝ, ℂ), ℂ⟯

omit [IsManifold 𝓘(ℂ, V(r)) ω X] in
private theorem score_smooth {f : V(d) → X → ℝ} (hf : IsSmoothFamilyOn V(r) f U)
    (hU : IsOpen U) (hy : y ∈ U) (v : V(d)) :
    ContMDiff 𝓘(ℝ, V(r)) 𝓘(ℝ, ℂ) ∞
      (fun x ↦ holomorphicPart (fderiv ℝ (fun t ↦ f t x) y) v) := by
  intro x
  rw [contMDiffAt_iff_source, ModelWithCorners.range_eq_univ,
    contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt]
  let e := achart V(r) x
  have hz : e.val x ∈ e.val.target := e.val.map_source (mem_chart_source _ _)
  have h := (hf.fderiv_left hU y hy e _ hz).comp (e.val x)
    (f := fun w ↦ (y,w)) (contDiffAt_const.prodMk contDiffAt_id)
  apply ((holomorphicPartAt v).contDiff.contDiffAt.comp (e.val x) h).congr_of_eventuallyEq
  exact Eventually.of_forall fun _ ↦ (holomorphicPartAt_apply _ _).symm

private theorem score_bound (P : V(n) ≃L[ℂ] (V(d) × V(r)))
    (Ω : V(d) → PositiveVolume r X) (e : Chart r X) {z : V(r)} (hz : z ∈ e.val.target)
    (h : let g := fun p : V(n) ↦ Real.log ((Ω (P p).1).density e (P p).2)
         ContDiffAt ℝ 2 g (P.symm (y,z)) ∧
           ∀ u, 0 ≤ -(localDDC g (P.symm (y,z)) ![u,I • u])) (v : V(d)) :
    let f := fun t x ↦ volumeLogRatio (Ω t) (Ω y) x
    let S := fun x ↦ holomorphicPart (fderiv ℝ (fun t ↦ f t x) y) v
    let R := -(localDDC (fun t ↦ f t (e.val.symm z)) y ![v,I • v]) / 2
    let A := metricMatrix (ricciVolume (Ω y)) e z
    0 ≤ R ∧ A.PosSemidef ∧ ∀ b,
      ‖star (barCoeffs (S ∘ e.val.symm) z) ⬝ᵥ b‖ ^ 2 ≤ R * (star b ⬝ᵥ (A *ᵥ b)).re := by
  intro f S R A
  let g := fun p : V(d) × V(r) ↦ Real.log ((Ω p.1).density e p.2)
  let T := fun w ↦ holomorphicPart (fderiv ℝ (fun t ↦ g (t,w)) y) v
  have he (w : V(r)) (hw : w ∈ e.val.target) :
      (fun t ↦ f t (e.val.symm w)) = fun t ↦ g (t,w) - g (y,w) :=
    funext fun t ↦ logDensityDiff_chart (Ω t) (Ω y) e hw
  have hT : S ∘ e.val.symm =ᶠ[𝓝 z] T := by
    filter_upwards [e.val.open_target.eventually_mem hz] with w hw
    change holomorphicPart (fderiv ℝ (fun t ↦ f t (e.val.symm w)) y) v = _
    rw [he w hw, fderiv_sub_const]
  have hD : barCoeffs (S ∘ e.val.symm) z = barCoeffs T z := by
    funext i
    rw [barCoeffs, barCoeffs, wirtingerBar, wirtingerBar, hT.fderiv_eq (𝕜 := ℝ)]
  have hR : R = -(localDDC (fun t ↦ g (t,z)) y ![v,I • v]) / 2 := by
    dsimp only [R]
    rw [he z hz]
    simp only [localDDC, fderiv_sub_const]
  have hK (b : V(r)) : -(localDDC (fun w ↦ g (y,w)) z ![b,I • b]) / 2 =
      (star b ⬝ᵥ (A *ᵥ b)).re := by
    have hk := metricMatrix_eval_mul_I (ricciVolume (Ω y)) e hz b b
    rw [ricciVolume_apply _ e hz, ContinuousAlternatingMap.neg_apply] at hk
    exact (div_eq_iff two_ne_zero).mpr (hk.trans (mul_comm _ _))
  obtain ⟨hr,hb⟩ := mixed_score_bound (y := y) (z := z) (g := g) P h.1 h.2 v
  have ha : A.IsHermitian := metricMatrix_isHermitian _ _ hz
  rw [hR, hD]
  refine ⟨hr, PosSemidef.of_dotProduct_mulVec_nonneg ha fun b ↦ ?_, fun b ↦ ?_⟩
  · exact Complex.nonneg_iff.mpr ⟨(hb b).1.trans_eq (hK b),
      (Complex.conj_eq_iff_im.mp (star_hermitian_pairing ha b b)).symm⟩
  · rw [← hK]
    exact (hb b).2

namespace IsPositiveForm

variable [T2Space X] [CompactSpace X] [PreconnectedSpace X] {w : ↥(closedForms r X)}

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- If the curvature of the total density is semipositive along one fiber,
each complex base derivative there satisfies the sharp variance bound. -/
theorem variance_le_log_density_curvature (hw : IsPositiveForm w)
    (P : V(n) ≃L[ℂ] (V(d) × V(r))) (Ω : V(d) → PositiveVolume r X)
    (hU : IsOpen U) (hy : y ∈ U)
    (hs : ∀ t ∈ U, ∀ (e : Chart r X) z, z ∈ e.val.target →
      ContDiffAt ℝ ∞ (fun p : V(d) × V(r) ↦ Real.log ((Ω p.1).density e p.2)) (t,z))
    (hn : ∀ (e : Chart r X) z, z ∈ e.val.target →
      let g := fun p : V(n) ↦ Real.log ((Ω (P p).1).density e (P p).2)
      ∀ u, 0 ≤ -(localDDC g (P.symm (y,z)) ![u,I • u])) (v : V(d)) :
    let μ := hw.measureOfVolume (Ω y)
    let f := fun t x ↦ volumeLogRatio (Ω t) (Ω y) x
    let S := fun x ↦ holomorphicPart (fderiv ℝ (fun t ↦ f t x) y) v
    (∫ x, ‖S x - (∫ z, S z ∂μ) / (μ.real univ : ℂ)‖ ^ 2 ∂μ) ≤
      ∫ x, -(localDDC (fun t ↦ f t x) y ![v,I • v]) / 2 ∂μ := by
  intro μ f S
  let R := fun x ↦ -(localDDC (fun t ↦ f t x) y ![v,I • v]) / 2
  have hf : IsSmoothFamilyOn V(r) f U := isSmoothFamilyOn_volumeLogRatio Ω (Ω y) hs
  let s : FunC := ⟨S, score_smooth hf hU hy v⟩
  let : IsFiniteMeasure μ := hw.measureOfVolume_finite _
  have hi : Integrable R μ :=
    ((hf.continuous_localDDC hU hy v).neg.div_const 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hp (x : X) :
      let e := achart V(r) x
      let A := metricMatrix (ricciVolume (Ω y)) e (e.val x)
      0 ≤ R x ∧ A.PosSemidef ∧ ∀ b,
        ‖star (barCoeffs (S ∘ e.val.symm) (e.val x)) ⬝ᵥ b‖ ^ 2 ≤
          R x * (star b ⬝ᵥ (A *ᵥ b)).re := by
    intro e A
    have hx : x ∈ e.val.source := mem_chart_source _ _
    have hz := e.val.map_source hx
    have h := score_bound (y := y) P Ω e hz ⟨?_, hn e _ hz⟩ v
    · dsimp only at h
      rw [e.val.left_inv hx] at h
      exact h
    · let g := fun p : V(d) × V(r) ↦ Real.log ((Ω p.1).density e p.2)
      have h' : ContDiffAt ℝ 2 g (P (P.symm (y,e.val x))) := by
        rw [P.apply_symm_apply]
        exact (hs y hy e _ hz).of_le (by simp)
      exact h'.comp _ (P.contDiff.contDiffAt.restrict_scalars ℝ)
  exact hw.variance_le_of_curvature_slope_bound (Ω y) s R hi (fun x ↦ (hp x).1)
    (fun x ↦ (hp x).2.1) (fun x ↦ (hp x).2.2)

end IsPositiveForm
end LeanGeometry.Kahler
