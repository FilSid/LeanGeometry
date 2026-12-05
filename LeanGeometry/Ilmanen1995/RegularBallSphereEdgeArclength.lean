module

public import LeanGeometry.Ilmanen1995.OpenBoundaryArclength
public import LeanGeometry.Ilmanen1995.RegularBallAtlasGaussBonnet
import all LeanGeometry.Ilmanen1995.UnorientedSharedEdgeCancellation

/-! # Arclength of the actual unpaired sides of a regular ball mesh -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal unitInterval

local notation "Plane" => ℝ × ℝ
local notation "J" => Icc (0 : ℝ) 1
local notation "J°" => Ioo (0 : ℝ) 1

variable {M E A : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [MeasurableSpace M] [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  {D : RegularBallCoordinateArrangement S y r}
  {F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph)}
  {k : ℕ} {path : A → I → M} {d : RegularBallSharedChordData F k path}
  (C : IndexedRegularBallCut d)

/-- The actual native triangle side with its original normalized affine
parameter in the reference triangle. -/
@[expose] public def IndexedRegularBallCut.materialEdge (a : C.Triangle × Fin 3) : ℝ → M :=
  C.materialFace a.1 ∘ coordinateTriangleEdge a.2

/-- The sphere's actual open mesh sides carry the full slice measure.
Countably many excluded vertices are harmless. The coordinate overlap
with each product chart is supplied by the smooth atlas, so the speed in
this formula is that of the very path used in the Gauss–Bonnet integral. -/
public theorem IndexedRegularBallCut.sphereSlice_eq_sum_materialEdge_arclength
    {EB : Type*} [Countable EB] (side : EB → C.Triangle × Fin 3)
    (ρ : M → ℝ) (hρ : Measurable ρ) (u : ℝ)
    (hFiber : ρ ⁻¹' {u} = S.position ⁻¹' Metric.sphere y r)
    (e : ℕ → OpenPartialHomeomorph M Plane) (p : ℕ → Plane → M)
    (he : ∀ j, EqOn (Prod.fst ∘ e j) ρ (e j).source)
    (hp : ∀ j, Measurable (p j)) (hInv : ∀ j, EqOn (p j) (e j).symm (e j).target)
    (hF : ∀ j, ContDiffOn ℝ 1 (S.position ∘ p j) (e j).target)
    (hTrans : ∀ i j, ContDiffOn ℝ 1 ((S.charts i).symm.trans (e j))
      ((S.charts i).symm.trans (e j)).source)
    (slice : Measure M) (hSlice : slice.restrict (ρ ⁻¹' {u}) = slice)
    (hArc : ∀ j, slice.restrict (e j).source =
      (volume.withDensity (fun s ↦ coareaSliceDensity (S.position ∘ p j) (e j).target (u,s))).map
        (fun s ↦ p j (u,s)))
    (hCharts : ρ ⁻¹' {u} ⊆ ⋃ j, (e j).source)
    (hLevel : ∀ i, MapsTo (C.materialEdge (side i)) J° (S.position ⁻¹' Metric.sphere y r))
    (hDisjoint : Pairwise (Disjoint on fun i ↦ C.materialEdge (side i) '' J°))
    (N : Set M) (hN : N.Countable)
    (hCover : (S.position ⁻¹' Metric.sphere y r) \ N ⊆ ⋃ i, C.materialEdge (side i) '' J°) :
    slice = Measure.sum fun i ↦ ((volume.restrict J°).withDensity
      (fun s ↦ ENNReal.ofReal ‖deriv (S.position ∘ C.materialEdge (side i)) s‖)).map
        (C.materialEdge (side i)) := by
  let c i := C.materialEdge (side i)
  let q i := C.coordinates (side i).1 ∘ coordinateTriangleEdge (side i).2
  let idx i := C.idx (side i).1.1
  have hq (i : EB) : ContDiff ℝ 1 (q i) :=
    (((C.pieces (side i).1.1).smooth (side i).1.2).of_le (by decide)).comp
      (contDiff_coordinateTriangleEdge (side i).2)
  have hTarget (i : EB) : MapsTo (q i) J (S.charts (idx i)).target :=
    fun t ht ↦ C.in_target (side i).1.1 (side i).1.2 (coordinateTriangleEdge_mem _ ht)
  have hRead (i : EB) {t : ℝ} (ht : t ∈ J) :
      c i t = (S.charts (idx i)).symm (q i t) := S.inverse_eq _ (hTarget i ht)
  have hc (i : EB) : ContinuousOn (c i) J° := by
    refine ((S.charts (idx i)).continuousOn_symm.comp (hq i).continuous.continuousOn
      ((hTarget i).mono_left Ioo_subset_Icc_self)).congr ?_
    exact fun t ht ↦ hRead i (Ioo_subset_Icc_self ht)
  have hcM (i : EB) : Measurable (c i) := (S.inverseMeasurable _).comp (hq i).continuous.measurable
  have hInj (i : EB) : InjOn (c i) J° := by
    intro a ha b hb heq
    have ha' := Ioo_subset_Icc_self ha
    have hb' := Ioo_subset_Icc_self hb
    rw [hRead i ha',hRead i hb'] at heq
    exact injective_coordinateTriangleEdge _ ((C.pieces (side i).1.1).injOn (side i).1.2
      (coordinateTriangleEdge_mem _ ha') (coordinateTriangleEdge_mem _ hb')
        ((S.charts (idx i)).symm.injOn (hTarget i ha') (hTarget i hb') heq))
  have hCoord (i : EB) (j : ℕ) :
      ContDiffOn ℝ 1 (Prod.snd ∘ e j ∘ c i) (J° ∩ c i ⁻¹' (e j).source) := by
    let a := (S.charts (idx i)).symm.trans (e j)
    have hMap : MapsTo (q i) (J° ∩ c i ⁻¹' (e j).source) a.source := by
      rintro t ⟨ht,hSource⟩
      have ht' := Ioo_subset_Icc_self ht
      rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source]
      exact ⟨hTarget i ht',by simpa only [mem_preimage,← hRead i ht'] using hSource⟩
    refine (((hTrans (idx i) j).comp (hq i).contDiffOn hMap).snd).congr ?_
    rintro t ⟨ht,_⟩
    simp only [comp_apply,OpenPartialHomeomorph.trans_apply]
    rw [hRead i (Ioo_subset_Icc_self ht)]
  exact material_coarea_slice_eq_sum_open_arclength ρ hρ u S.position e p he hp hInv hF
    slice hSlice hArc hCharts c (fun _ ↦ 0) (fun _ ↦ 1) hc hcM
    (fun i s hs ↦ show c i s ∈ ρ ⁻¹' {u} from hFiber.symm ▸ hLevel i hs)
    hInj hDisjoint N hN (hFiber.symm ▸ hCover) hCoord

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
