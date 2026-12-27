module

public import LeanGeometry.MeanCurvatureFlow.Brakke
import LeanGeometry.GMT.Varifold.StationaryPlane
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # A plane can disappear but cannot suddenly appear

The linear plane of multiplicity one in GMT-stack example DE579F937CAC.
Both tests include the actual weight at the jump time.
-/

namespace LeanGeometry.MeanCurvatureFlow.Brakke

open MeasureTheory Set Compat GMT
open scoped CompactlySupported ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : ℕ} {I : Set ℝ}

/-- The area of a linear hyperplane up to, but excluding, the disappearance time. -/
public theorem disappearing_plane (hm : 0 < m) (hd : Module.finrank ℝ E = m + 1)
    (P : OpenGA.Grassmannian E m) (hI : OrdConnected I) (τ : ℝ) :
    IsIntegralBrakkeFlowOn m univ I
      ((Iio τ).indicator fun _ ↦ (μHE[m] : Measure E).restrict (P.plane : Set E)) := by
  have h := stationary_flow hm hd hI (isIntegralOn_planeVarifold P) (isStationaryOn_planeVarifold P)
  simp only [weight_planeVarifold] at h
  exact h.drop τ

/-- Creation of the same plane at the right endpoint violates the test inequality. -/
public theorem not_appearing_plane (P : OpenGA.Grassmannian E m) {a τ : ℝ}
    (ha : a < τ) (hi : Icc a τ ⊆ I) :
    ¬ IsIntegralBrakkeFlowOn m univ I
      ((Ici τ).indicator fun _ ↦ (μHE[m] : Measure E).restrict (P.plane : Set E)) := by
  intro h
  obtain ⟨f, _, hc, hd, hn, h0⟩ :=
    exists_contDiff_tsupport_subset (n := 1) (Filter.univ_mem : univ ∈ 𝓝 (0 : E))
  have hf (x : E) : 0 ≤ f x := (hn (mem_range_self x)).1
  have hp : IsTestOn univ a τ (fun p : E × ℝ ↦ f p.1) := by
    refine ⟨fun p _ ↦ ⟨(hd.comp contDiff_fst).contDiffAt, hf p.1⟩,
      tsupport f, hc.isCompact, subset_univ _, ?_⟩
    exact fun _ _ _ _ hx ↦ image_eq_zero_of_notMem_tsupport hx
  have hle := h.no_creation ha hi (fun t ht ↦ indicator_of_notMem (not_le.mpr ht.2) _) hp
  rw [indicator_of_mem (show τ ∈ Ici τ from le_rfl)] at hle
  let g : C_c(E, ℝ) := ⟨⟨f, hd.continuous⟩, hc⟩
  exact (setIntegral_plane_pos (P := P) P.plane.zero_mem g hf h0).not_ge hle

end LeanGeometry.MeanCurvatureFlow.Brakke
