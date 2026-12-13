module

public import LeanGeometry.Ilmanen1995.NativeFlowCharts
import LeanGeometry.Ilmanen1995.AnnularTrackProper

/-! # Closed-window properness from local annular mean curvature bounds -/

namespace LeanGeometry.Ilmanen1995

open Set
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

/-- For a flow in normal parametrization, the material velocity on each
closed annulus is exactly the mean curvature. The bound is uniform in the
material point but may vary with both the reference time and the annulus.
Combining it with properness of each slice gives properness of the position
map on the whole closed time window. -/
public theorem isProperMap_closed_flow_window_of_annular_meanCurvature
    {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {I : Set ℝ} (F : ℝ × M → E)
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (I ×ˢ univ))
    {t : ℝ} (ht : 0 < t) (hWin : Icc 0 t ⊆ I)
    (hFlow : ∀ s ∈ Icc 0 t, ∀ x, HasDerivAt (fun u ↦ F (u,x))
      (materialImmersionMeanCurvature (fun w ↦ F (s,w)) x) s)
    (hSlice : ∀ s ∈ Icc 0 t, IsProperMap (fun x ↦ F (s,x)))
    (hAnn : ∀ s ∈ Icc 0 t, ∀ R ≥ 0, ∃ δ > 0, ∃ C ≥ 0, ∀ u ∈ Icc 0 t, |u - s| ≤ δ →
      ∀ x, ‖F (u,x)‖ ∈ Icc R (R + 1) →
        ‖materialImmersionMeanCurvature (fun w ↦ F (u,w)) x‖ ≤ C) :
    IsProperMap (fun q : Icc (0 : ℝ) t × M ↦ F (q.1,q.2)) := by
  have hCont : Continuous (fun q : Icc (0 : ℝ) t × M ↦ F (q.1,q.2)) :=
    hF.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun q ↦ ⟨hWin q.1.property, mem_univ _⟩)
  have hTrack : IsProperMap (fun q : Icc (0 : ℝ) t × M ↦ (q.1,F (q.1,q.2))) := by
    refine isProperMap_relative_track_of_annular_speed (F := fun s x ↦ F (s,x))
      ordConnected_Icc (fun s ↦ hSlice _ s.property) (continuous_fst.prodMk hCont) ?_
    intro s R hR
    obtain ⟨δ,hδ,C,hC,hBound⟩ := hAnn _ s.property R hR
    refine ⟨δ,hδ,C,hC,?_⟩
    intro u hu hus x hx
    have hD := (hFlow u hu x).hasDerivWithinAt (s := Icc 0 t)
    refine ⟨hD.differentiableWithinAt, ?_⟩
    rw [hD.derivWithin (uniqueDiffOn_Icc ht u hu)]
    exact hBound u hu hus x hx
  exact isProperMap_snd_of_compactSpace.comp hTrack

end LeanGeometry.Ilmanen1995
