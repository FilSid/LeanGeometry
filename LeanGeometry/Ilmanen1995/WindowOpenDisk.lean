module

public import LeanGeometry.Ilmanen1995.OpenCollaredCore
public import LeanGeometry.Ilmanen1995.EmbeddedCutDisks
public import LeanGeometry.Ilmanen1995.EmbeddedPartArea
import all LeanGeometry.Ilmanen1995.LabeledMaterialCuts
import Mathlib.Tactic.Linarith

/-! # The open material disks and their unweighted areas -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Filter Function MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M]
    [BorelSpace M] [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {S : ProperImmersedSurfaceSlice M E}
    {p : E} {a r : ℝ} {m : ℕ} {D : Fin m → Set M}

local notation "U" => S.position ⁻¹' ball p r

omit [T2Space M] [SecondCountableTopology M] [BorelSpace M] [BorelSpace E] [IsManifold IP ∞ M] in
public theorem IsComponentLabeling.interior_eq
    (h : S.IsComponentLabeling p a r m D) (j : Fin m) :
    interior (D j) = D j ∩ (U) := by
  refine Subset.antisymm (subset_inter interior_subset ?_)
    (interior_maximal inter_subset_left (h.open_part j))
  obtain ⟨hc,e,he⟩ := h
  have hcut : D j ⊆ S.position ⁻¹' closedBall p r := by
    rw [he]
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  intro x hx
  have hle : dist (S.position x) p ≤ r := hcut (interior_subset hx)
  refine hle.lt_of_ne ?_
  intro heq
  obtain ⟨i,hix⟩ := S.cover x
  let b := S.charts i
  have htar := b.map_source hix
  have hnear : ∀ᶠ u in 𝓝 (b x), b.symm u ∈ D j := by
    apply (b.symm.continuousOn.continuousAt (b.open_target.mem_nhds htar)).eventually_mem
    rw [b.left_inv hix]
    exact mem_interior_iff_mem_nhds.mp hx
  have hv : ‖S.position x-p‖^2 = r^2 := congrArg (· ^ 2) ((dist_eq_norm _ _).symm.trans heq)
  have hmax : IsLocalMax (fun z ↦ ‖S.position (S.inverse i z)-p‖^2) (b x) := by
    filter_upwards [hnear,b.open_target.eventually_mem htar] with z hz hz'
    show ‖S.position (S.inverse i z)-p‖^2 ≤ ‖S.position (S.inverse i (b x))-p‖^2
    rw [S.inverse_eq i htar,b.left_inv hix,hv,S.inverse_eq i hz',← dist_eq_norm]
    exact pow_le_pow_left₀ dist_nonneg (show dist (S.position (b.symm z)) p ≤ r from hcut hz) 2
  exact hc.2.1 i x hix hv hmax.fderiv_eq_zero

/-- Removing precisely the spherical boundary gives an embedded open
topological disk, in both the material and the spatial surface. -/
public theorem IsComponentLabeling.open_disks
    (h : S.IsComponentLabeling p a r m D)
    (hS : ContMDiff IP 𝓘(ℝ, E) ∞ S.position) (j : Fin m)
    (he : IsClosedEmbedding ((D j).domRestrict S.position)) :
    IsOpen (D j ∩ (U)) ∧ IsEmbedding ((D j ∩ (U)).domRestrict S.position) ∧
    Nonempty (↥(D j ∩ (U)) ≃ₜ ↥(ball (0:ℂ) 2)) ∧
    Nonempty (↥(S.position '' (D j ∩ (U))) ≃ₜ ↥(ball (0:ℂ) 2)) := by
  have hi := h.interior_eq j
  have ho := h.open_part j
  obtain ⟨hc,b,hb⟩ := h
  obtain ⟨C,hC,e,hc'⟩ := hc.exists_material_disk hS (b j)
  obtain ⟨u⟩ := C.open_disk_of_outer_coordinates e hc'
  have hx : D j ∩ (U) = interior C.SigmaBar := by rw [← hi,hb,hC]
  let v := (Homeomorph.setCongr hx).trans u
  have hf : IsEmbedding ((D j ∩ (U)).domRestrict S.position) :=
    he.isEmbedding.comp (IsEmbedding.inclusion inter_subset_left)
  have hIm : range ((D j ∩ (U)).domRestrict S.position) = S.position '' (D j ∩ (U)) := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x.val,x.property,rfl⟩
    rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  exact ⟨ho,hf,⟨v⟩,⟨(hf.toHomeomorph.trans (Homeomorph.setCongr hIm)).symm.trans v⟩⟩


omit [IsManifold IP ∞ M] in
/-- The full position–plane measure and the Euclidean area of the open
disk are unchanged on adjoining its regular boundary. -/
public theorem IsComponentLabeling.open_disk_measures [Nonempty M]
    (h : S.IsComponentLabeling p a r m D)
    (h3 : ∀ i, ContDiffOn ℝ 3 (S.position ∘ S.inverse i) (S.charts i).target)
    (j : Fin m) (he : IsClosedEmbedding ((D j).domRestrict S.position)) :
    S.partVarifold (D j ∩ (U)) = S.partVarifold (D j) ∧
    (μHE[2] : Measure E).restrict (S.position '' (D j ∩ (U))) =
      surfaceVarifoldMass (S.partVarifold (D j)) := by
  have hr : 0 < r := by linarith [h.1.1.1,h.1.1.2]
  obtain ⟨_,_,_,_,_,_,C,_⟩ := S.exists_regularBall_curvatureIdentity p hr h.1.2.1 h3
  have hD : D j ⊆ S.position ⁻¹' closedBall p r := by
    obtain ⟨_,b,hb⟩ := h
    rw [hb]
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have hμ : S.area.restrict (D j ∩ (U)) = S.area.restrict (D j) := by
    rw [← Measure.restrict_restrict (h.closed_part j).measurableSet,
      Measure.restrict_congr_set C.openBall_ae_eq_closedBall,
      Measure.restrict_restrict (h.closed_part j).measurableSet,
      inter_eq_self_of_subset_left hD]
  constructor
  · unfold partVarifold
    rw [hμ]
  rw [image_inter_preimage,inter_comm,← Measure.restrict_restrict measurableSet_ball,
    ← h.image_area j he,mass_partVarifold,
    Measure.restrict_map S.proper.continuous.measurable measurableSet_ball,
    Measure.restrict_restrict (S.proper.continuous.measurable measurableSet_ball),inter_comm,hμ]

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
