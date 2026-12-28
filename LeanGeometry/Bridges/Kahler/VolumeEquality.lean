module

public import LeanGeometry.Bridges.Kahler.HorizontalProjectionTrace
public import LeanGeometry.Bridges.Kahler.DenseCompact
public import LeanGeometry.Geometry.Kahler.ChartRepresentative

/-! # One horizontal volume equality for the projection and compactness

The frame may vary with the point and no measurable choice of frames
is needed. The same exceptional set is allowed in the weak equation
and the positive Ricci compactness argument.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Filter Set MeasureTheory
open scoped Manifold ContDiff ComplexOrder Topology

variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "Eu" => euclideanModelEquiv n

/-- In almost every adapted chart frame the ambient determinant is the
vertical determinant times the horizontal limiting determinant. Only
existence of one such frame at almost every point is required. -/
@[expose] def HasHorizontalVolumeEquality (w : ↥(closedForms n X)) (Φ : Flow ℝ X)
    (a : ℝ) (σ : Fin n ≃ Fin d ⊕ Fin r) : Prop :=
  ∀ e : Chart n X, ∀ᵐ y ∂volume.restrict (potentialDomain e ⊤),
    let z := (euclideanModelEquiv n).symm y
    ∃ (J : Matrix (Fin n) (Fin n) ℂ) (β : Matrix (Fin d) (Fin d) ℂ),
      Function.Injective J.mulVec ∧
      let L := limUnder atTop (rescaledMetricMatrix w Φ a e z)
      let T := (Jᴴ * metricMatrix w e z * J).submatrix σ.symm σ.symm
      (Jᴴ * L * J).submatrix σ.symm σ.symm = fromBlocks β 0 0 0 ∧
      T.det.re = T.toBlocks₂₂.det.re * β.det.re

namespace IsKahlerRicciShrinker

variable (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hd : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let P := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (P t) z ∧ ContDiffAt ℝ 2 (Function.uncurry P) (t,z))
    {σ : Fin n ≃ Fin d ⊕ Fin r} (hv : HasHorizontalVolumeEquality w Φ a σ)

include hR hγ hd hv

/-- Projection and trace in exactly the measure used by the weak Levi tests. -/
theorem ae_projection_of_volume_eq (e : Chart n X) :
    ∀ᵐ y ∂volume.restrict (potentialDomain e ⊤),
      let z := (euclideanModelEquiv n).symm y
      let L := limUnder atTop (rescaledMetricMatrix w Φ a e z)
      let P := (metricMatrix w e z)⁻¹ * L
      P ^ 2 = P ∧ P.trace = (d : ℂ) := by
  filter_upwards [hv e,ae_restrict_mem (potentialDomain e ⊤).isOpen.measurableSet] with y hy hyD
  obtain ⟨J,β,hJ,hL,hdet⟩ := hy
  exact hs.projection_trace_of_det_eq hR Φ hγ hd e hyD.1 σ J hJ β hL hdet

/-- Compactness from the same almost everywhere volume equality and a
nonempty base chart for the proper projection. The point of strict
positivity can lie over an exceptional value. -/
theorem compactSpace_of_ae_volume_eq [PreconnectedSpace X]
    (hp : ∃ (e : Chart n X) (z : V), z ∈ e.val.target ∧
      ∀ v : V, v ≠ 0 → 0 < hs.positive.ricci.val e z ![v, Complex.I • v])
    {Y : Type*} [TopologicalSpace Y] {π : X → Y} (hπ : IsProperMap π)
    (ho : Function.Surjective π) (b : OpenPartialHomeomorph Y (Fin d → ℂ))
    {y : Y} (hy : y ∈ b.source) :
    CompactSpace X := by
  refine hs.compactSpace_of_dense_volume_eq hR Φ hγ hd hp σ ?_ π hπ.continuous b hy
    (singleton_nonempty y |>.preimage ho) (hπ.isCompact_preimage isCompact_singleton)
  intro e z hz
  let D := potentialDomain e ⊤
  have hm : Eu z ∈ D :=
    ⟨show (euclideanModelEquiv n).symm (Eu z) ∈ e.val.target by
      rwa [ContinuousLinearEquiv.symm_apply_apply],trivial⟩
  rw [mem_closure_iff]
  intro U hU hu
  let W := (euclideanModelEquiv n).symm ⁻¹' U
  have hw : W ∈ 𝓝 (Eu z) := (euclideanModelEquiv n).symm.continuousAt.preimage_mem_nhds
    (hU.mem_nhds (by rwa [ContinuousLinearEquiv.symm_apply_apply]))
  have hpos := Measure.measure_pos_of_mem_nhds (μ := volume)
    (inter_mem hw (D.isOpen.mem_nhds hm))
  obtain ⟨x,⟨hx,hD⟩,h⟩ :=
    ((frequently_ae_mem_iff.mpr hpos.ne').and_eventually (ae_imp_of_ae_restrict (hv e))).exists
  exact ⟨_,hx,hD.1,h hD⟩

end IsKahlerRicciShrinker
end LeanGeometry.Kahler
