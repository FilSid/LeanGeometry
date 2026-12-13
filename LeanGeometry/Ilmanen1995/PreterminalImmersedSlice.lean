module

public import LeanGeometry.Ilmanen1995.LowDefectSurfaceSlice
import LeanGeometry.Ilmanen1995.MaterialKernelCompactMass
import Mathlib.Topology.Maps.Proper.Basic

/-! # The actual immersed slice of a preterminal material flow -/

namespace LeanGeometry.Ilmanen1995

open Function MeasureTheory Set Topology
open scoped ContDiff Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "Model" => 𝓘(ℝ, Plane)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

private theorem isProperMap_spatial_slice_of_track
    {A M E : Type*} [TopologicalSpace A] [T1Space A] [CompactSpace A]
    [TopologicalSpace M] [TopologicalSpace E] (F : A × M → E)
    (hTrack : IsProperMap (fun q : A × M ↦ (q.1,F q))) (s : A) :
    IsProperMap (fun x ↦ F (s,x)) := by
  have hIn : IsProperMap (Prod.mk s : M → A × M) := by
    refine IsClosedEmbedding.isProperMap ⟨isEmbedding_prodMkRight s, ?_⟩
    have hRange : range (Prod.mk s : M → A × M) = ({s} ×ˢ univ) := by simp [Set.singleton_prod]
    rw [hRange]
    exact isClosed_singleton.prod isClosed_univ
  exact isProperMap_snd_of_compactSpace.comp (hTrack.comp hIn)

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [LocallyCompactSpace M]
    [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A closed proper track up to the requested time suffices for one actual
immersed slice. This includes the right endpoint of a closed cylinder. -/
@[expose] public noncomputable def immersedSliceOfTrackAt
    {I : Set ℝ} (hI : IsOpen I) {s : ℝ} (hs : s ∈ I) (hs₀ : 0 ≤ s)
    (a : ℕ → OpenPartialHomeomorph M Plane) (hCover : (⋃ l, (a l).source) = univ)
    (hChart : ∀ l, ContMDiffOn Model Model ∞ (a l).symm (a l).target)
    (p : ℕ → Plane → M) (hp : ∀ l, Measurable (p l))
    (hInv : ∀ l, EqOn (p l) (a l).symm (a l).target)
    (ha : ∀ l j, ContDiffOn ℝ 2 ((a l).symm.trans (a j)) ((a l).symm.trans (a j)).source)
    (F : ℝ × M → E)
    (hTrack : IsProperMap (fun q : Icc (0 : ℝ) s × M ↦ (q.1, F (q.1,q.2))))
    (hF : ∀ l, ContDiffOn ℝ 2 (fun z : ℝ × Plane ↦ F (z.1,p l z.2)) (I ×ˢ (a l).target))
    (hFrame : ∀ l z, z ∈ I ×ˢ (a l).target →
      LinearIndependent ℝ (fun i ↦ fderiv ℝ (fun w : ℝ × Plane ↦ F (w.1,p l w.2)) z (0,frame i)))
    (μ : ℝ → Measure M)
    (hμ : ∀ s ∈ I, ∀ l, (μ s).restrict (a l).source =
      (volume.withDensity (coareaAreaDensity (fun z ↦ F (s,p l z)) (a l).target)).map (p l)) : ProperImmersedSurfaceSlice M E where
  charts := a
  inverse := p
  cover x := mem_iUnion.mp (hCover.symm ▸ mem_univ x)
  position x := F (s,x)
  proper := by
    exact isProperMap_spatial_slice_of_track (fun (q : Icc (0 : ℝ) s × M) ↦ F (q.1,q.2))
      hTrack ⟨s,hs₀,le_rfl⟩
  chartSmooth := hChart
  inverseMeasurable := hp
  inverse_eq := hInv
  transitions := ha
  smooth l := (hF l).comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hz ↦ ⟨hs,hz⟩)
  frameIndependent l z hz := by
    let f (w : ℝ × Plane) := F (w.1,p l w.2)
    have hAt : DifferentiableAt ℝ f (s,z) :=
      ((hF l).differentiableOn (by norm_num)).differentiableAt
        ((hI.prod (a l).open_target).mem_nhds (show (s,z) ∈ I ×ˢ (a l).target from ⟨hs,hz⟩))
    have hSpace (e : Plane) : fderiv ℝ (fun w ↦ f (s,w)) z e = fderiv ℝ f (s,z) (0,e) :=
      DFunLike.congr_fun (hAt.hasFDerivAt.comp z (hasFDerivAt_prodMk_right s z)).fderiv e
    change LinearIndependent ℝ (fun i ↦ fderiv ℝ (fun w ↦ f (s,w)) z (frame i))
    simpa only [hSpace] using hFrame l (s,z) ⟨hs,hz⟩
  area := μ s
  area_compact_finite := by
    refine { lt_top_of_isCompact := fun K hK ↦ ?_ }
    obtain ⟨C,hC,hb⟩ := exists_uniform_material_mass_le_of_chart_restrict hI
      (isCompact_singleton (x := s)) (singleton_subset_iff.mpr hs) a hCover p hp hInv F
      (fun l ↦ (hF l).of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)) hμ hK
    exact (hb s (mem_singleton s)).trans_lt hC
  area_chart := hμ s hs

/-- At a preterminal time, compatible flow charts, the actual Gram measure,
and a proper preceding closed track produce the corresponding proper
immersed material slice. -/
@[expose] public noncomputable def preterminalImmersedSlice
    {I : Set ℝ} (hI : IsOpen I) {T : ℝ} (hWin : Ico 0 T ⊆ I)
    (a : ℕ → OpenPartialHomeomorph M Plane) (hCover : (⋃ l, (a l).source) = univ)
    (hChart : ∀ l, ContMDiffOn Model Model ∞ (a l).symm (a l).target)
    (p : ℕ → Plane → M) (hp : ∀ l, Measurable (p l))
    (hInv : ∀ l, EqOn (p l) (a l).symm (a l).target)
    (ha : ∀ l j, ContDiffOn ℝ 2 ((a l).symm.trans (a j)) ((a l).symm.trans (a j)).source)
    (F : ℝ × M → E)
    (hTrack : ∀ t ∈ Ico 0 T, IsProperMap (fun q : Icc (0 : ℝ) t × M ↦ (q.1, F (q.1,q.2))))
    (hF : ∀ l, ContDiffOn ℝ 2 (fun z : ℝ × Plane ↦ F (z.1,p l z.2)) (I ×ˢ (a l).target))
    (hFrame : ∀ l z, z ∈ I ×ˢ (a l).target →
      LinearIndependent ℝ (fun i ↦ fderiv ℝ (fun w : ℝ × Plane ↦ F (w.1,p l w.2)) z (0,frame i)))
    (μ : ℝ → Measure M)
    (hμ : ∀ s ∈ I, ∀ l, (μ s).restrict (a l).source =
      (volume.withDensity (coareaAreaDensity (fun z ↦ F (s,p l z)) (a l).target)).map (p l))
    {s : ℝ} (hs : s ∈ Ico 0 T) : ProperImmersedSurfaceSlice M E :=
  immersedSliceOfTrackAt hI (hWin hs) hs.1 a hCover hChart p hp hInv ha F
    (hTrack s hs) hF hFrame μ hμ

end LeanGeometry.Ilmanen1995
