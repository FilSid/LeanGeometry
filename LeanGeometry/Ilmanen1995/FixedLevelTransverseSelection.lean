module

public import LeanGeometry.Ilmanen1995.MaterialLevelSelection
import all LeanGeometry.Ilmanen1995.MaterialLevelSelection
import LeanGeometry.Ilmanen1995.ProperSliceScalarCoarea
import LeanGeometry.Ilmanen1995.ScalarSard
import Mathlib.Topology.Compactness.Lindelof

/-! # Successive normal crossings with a fixed regular cutting level -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

local notation "Plane" => ℝ × ℝ

variable {M E : Type*} [TopologicalSpace M] [SecondCountableTopology M] [ChartedSpace Plane M]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

namespace ProperImmersedSurfaceSlice

/-- The regular-level charts and arclength exist at any prescribed value
whose entire material level is regular. Here the value is fixed before
the coarea construction. -/
public theorem exists_regularMaterialScalarLevel_at
    (S : ProperImmersedSurfaceSlice M E) (f : M → ℝ) (hf : Measurable f)
    (hd : ∀ j, ContDiffOn ℝ 2 (f ∘ S.inverse j) (S.charts j).target)
    (u : ℝ) (hReg : ∀ j x, x ∈ (S.charts j).source → f x = u →
      fderiv ℝ (f ∘ S.inverse j) (S.charts j x) ≠ 0) :
    ∃ L : RegularMaterialScalarLevel S f, L.value = u := by
  obtain ⟨_, e, q, m, _, _, hCover,hCharts,hSmooth,hTransitions,hRank,hArc,hSupport,_,_⟩ :=
    S.exists_scalar_coarea f hf hd
  let R := {x : M | ∃ j, x ∈ (S.charts j).source ∧
    fderiv ℝ (f ∘ S.inverse j) (S.charts j x) ≠ 0}
  have hSub : f ⁻¹' {u} ⊆ R := by
    intro x hx
    obtain ⟨j,hj⟩ := S.cover x
    exact ⟨j,hj,hReg j x hj hx⟩
  have hFull : f ⁻¹' {u} ⊆ ⋃ j, (e j).source := hCover.symm ▸ hSub
  have hOn : (m u).restrict (f ⁻¹' {u}) = m u := by
    rw [← inter_eq_right.mpr hSub]
    exact hSupport u
  exact ⟨⟨u,e,q,m u,hCover,hCharts,hSmooth,hTransitions,hRank,fun j ↦ hArc j u,hFull,hOn⟩,rfl⟩

omit [SecondCountableTopology M] [BorelSpace M] [Nonempty M] in
/-- A smooth material scalar is regular in every covering chart at
almost every value. This statement has no curvature or length premise. -/
public theorem ae_regular_material_chart_values (S : ProperImmersedSurfaceSlice M E)
    (f : M → ℝ) (hd : ∀ j, ContDiffOn ℝ 2 (f ∘ S.inverse j) (S.charts j).target) :
    ∀ᵐ u ∂volume, ∀ j x, x ∈ (S.charts j).source → f x = u →
      fderiv ℝ (f ∘ S.inverse j) (S.charts j x) ≠ 0 := by
  rw [ae_all_iff]
  intro j
  let F := f ∘ S.inverse j
  have hNull := volume_image_critical_points_eq_zero_of_contDiffOn (S.charts j).open_target (hd j)
  have hAvoid : ∀ᵐ u ∂volume, u ∉ F '' {z ∈ (S.charts j).target | fderiv ℝ F z = 0} :=
    ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using hNull)
  filter_upwards [hAvoid] with u hu x hx heq hZero
  have hT := (S.charts j).map_source hx
  have hV : F (S.charts j x) = u := by
    change f (S.inverse j (S.charts j x)) = u
    rwa [S.inverse_eq j hT, (S.charts j).left_inv hx]
  exact hu ⟨S.charts j x,⟨hT,hZero⟩,hV⟩

set_option maxHeartbeats 800000 in
/-- Keep one actual regular level fixed, and select successive values for
any finite family of admissible smooth scores. Each new level crosses
the fixed level and all past levels transversely. Pair crossings are
excluded when choosing every later value, including crossings with the
fixed level. This permits a boundary fixed before selecting the disks. -/
public theorem exists_transverse_levels_with_fixed_level
    (S : ProperImmersedSurfaceSlice M E) {b : M → ℝ} (B : RegularMaterialScalarLevel S b)
    {N : ℕ} (f : Fin N → M → ℝ) (hC : ∀ i, Continuous (f i))
    (hf : ∀ i j, ContDiffOn ℝ 2 (f i ∘ S.inverse j) (S.charts j).target)
    (lo hi : Fin N → ℝ) (hInterval : ∀ i, lo i < hi i) :
    ∃ L : ∀ i, RegularMaterialScalarLevel S (f i),
      (∀ i, (L i).value ∈ Ioo (lo i) (hi i)) ∧
      (∀ i j x, x ∈ (S.charts j).source → f i x = (L i).value →
        fderiv ℝ (f i ∘ S.inverse j) (S.charts j x) ≠ 0) ∧
      (∀ i, B.IsTransverseToValue (f i) (L i).value) ∧
      (∀ i j, i < j → (L i).IsTransverseToValue (f j) (L j).value ∧
        Disjoint (b ⁻¹' {B.value} ∩ f i ⁻¹' {(L i).value}) (f j ⁻¹' {(L j).value})) ∧
      (∀ i j k, i < j → j < k →
        Disjoint (f i ⁻¹' {(L i).value} ∩ f j ⁻¹' {(L j).value}) (f k ⁻¹' {(L k).value})) := by
  classical
  let A (i : Fin N) := RegularMaterialScalarLevel S (f i)
  let Reg (i : Fin N) (u : ℝ) := ∀ j x, x ∈ (S.charts j).source → f i x = u →
      fderiv ℝ (f i ∘ S.inverse j) (S.charts j x) ≠ 0
  let G (i : Fin N) (L : A i) := L.value ∈ Ioo (lo i) (hi i) ∧ Reg i L.value ∧
    B.IsTransverseToValue (f i) L.value
  let P (i j : Fin N) (L : A i) (L' : A j) := L.IsTransverseToValue (f j) L'.value ∧
    Disjoint (b ⁻¹' {B.value} ∩ f i ⁻¹' {L.value}) (f j ⁻¹' {L'.value})
  let T (i j k : Fin N) (L : A i) (L' : A j) (L'' : A k) :=
    Disjoint (f i ⁻¹' {L.value} ∩ f j ⁻¹' {L'.value}) (f k ⁻¹' {L''.value})
  have hC₁ (i : Fin N) (j : ℕ) := (hf i j).of_le (show (1 : ℕ∞ω) ≤ 2 by decide)
  obtain ⟨L,hG,hP,hT⟩ := exists_fin_family_with_ordered_constraints A G P T (by
    intro k v hOld hPrev
    let Old := {i : Fin N // i < k}
    let cut (i : Old) := f i.val ⁻¹' {(v i.val i.property).value}
    have hAvoidDisc (D : Set M) (hD : IsDiscrete D) : ∀ᵐ u ∂volume, u ∉ f k '' D := by
      have hCount : D.Countable := IsLindelof.of_coe.countable_of_isDiscrete hD
      exact ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using
        (hCount.image (f k)).measure_zero (volume : Measure ℝ))
    have hTrans : ∀ᵐ u ∂volume, ∀ i : Old,
        (v i.val i.property).IsTransverseToValue (f k) u :=
      ae_all_iff.mpr fun i ↦
        (v i.val i.property).ae_vertical_fderiv_ne_zero_of_original (f k) (hC₁ k)
    have hAvoidFixed : ∀ᵐ u ∂volume, ∀ i : Old, u ∉ f k '' (b ⁻¹' {B.value} ∩ cut i) :=
      ae_all_iff.mpr fun i ↦ hAvoidDisc _
        (B.isDiscrete_inter_of_isTransverseToValue (f i.val) (hC₁ i.val) (hOld _ i.property).2.2)
    have hAvoidPair : ∀ᵐ u ∂volume, ∀ i j : Old, i.val < j.val → u ∉ f k '' (cut i ∩ cut j) := by
      rw [ae_all_iff]
      intro i
      rw [ae_all_iff]
      intro j
      by_cases hij : i.val < j.val
      · exact (hAvoidDisc _ ((v i.val i.property).isDiscrete_inter_of_isTransverseToValue
          (f j.val) (hC₁ j.val) (hPrev i.val j.val hij j.property).1)).mono fun _ h _ ↦ h
      · exact Eventually.of_forall fun _ h ↦ (hij h).elim
    have hReg : ∀ᵐ u ∂volume, Reg k u := S.ae_regular_material_chart_values (f k) (hf k)
    have hFixed : ∀ᵐ u ∂volume, B.IsTransverseToValue (f k) u :=
      B.ae_vertical_fderiv_ne_zero_of_original (f k) (hC₁ k)
    have hμ : (ae (volume.restrict (Ioo (lo k) (hi k)))).NeBot := ae_neBot.mpr (by
      intro hzero
      have hv := congrArg (fun μ : Measure ℝ ↦ μ univ) hzero
      have hv' : ENNReal.ofReal (hi k - lo k) = 0 := by
        simpa only [Measure.restrict_apply_univ, Real.volume_Ioo, FunLike.coe_zero, Pi.zero_apply] using hv
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hInterval k))).ne' hv')
    let : (ae (volume.restrict (Ioo (lo k) (hi k)))).NeBot := hμ
    obtain ⟨u, hu, hRu,hBu,hPu,hAu,hTu⟩ :=
      ((ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Ioo (lo k) (hi k)))).and
        (ae_restrict_of_ae (hReg.and (hFixed.and (hTrans.and (hAvoidFixed.and hAvoidPair)))))).exists
    obtain ⟨w,hw⟩ := S.exists_regularMaterialScalarLevel_at (f k) (hC k).measurable (hf k) u hRu
    refine ⟨w,⟨hw.symm ▸ hu,hw.symm ▸ hRu,hw.symm ▸ hBu⟩,?_,?_⟩
    · intro i hi'
      exact ⟨hw.symm ▸ hPu ⟨i,hi'⟩,
        disjoint_left.mpr fun x hx hxNew ↦ hAu ⟨i,hi'⟩ ⟨x,hx,hw ▸ hxNew⟩⟩
    · intro i j hij hj
      exact disjoint_left.mpr fun x hx hxNew ↦
        hTu ⟨i,hij.trans hj⟩ ⟨j,hj⟩ hij ⟨x,hx,hw ▸ hxNew⟩)
  exact ⟨L,fun i ↦ (hG i).1,fun i ↦ (hG i).2.1,fun i ↦ (hG i).2.2,hP,hT⟩

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
