module

public import LeanGeometry.Ilmanen1995.AtlasGenusSeamExcision
import all LeanGeometry.Ilmanen1995.PunctureRemovalSubsurfacePush
public import LeanGeometry.Ilmanen1995.GaussianBlowupSelection
public import LeanGeometry.Ilmanen1995.SelectedGaussProjectionCovers
public import LeanGeometry.Ilmanen1995.ClosedDiscreteConcentration
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Bases

/-! # Shrinking a second-countable smooth surface to `Type 0`

Every Hausdorff, second-countable smooth `ℝ × ℝ`-manifold `M : Type u` admits a
`Type 0` copy `M₀ : Type` equipped with a smooth Borel diffeomorphism
`e : Diffeomorph IP IP M₀ M ∞`. This module constructs `M₀` via the countable
basis embedding `x ↦ {n : ℕ | x ∈ b n}` into `Set ℕ : Type` and transports:
- `CompactSmoothSubsurface` and `materialTwiceCappedGenus` (via
  `materialEulerCharacteristic_congr_univ`),
- `ProperImmersedSurfaceSlice` (preserving `position`, `varifold`,
  `curvatureEnergyMeasure`, `defectLIntegral`, `gaussianDefectLIntegral`,
  and `area.map e`),
- `HasConvergingMaterialSlices`, `HasCurvatureConcentrationSet`, and
  `HasGaussianBlowupSelection` (re-invoking
  `exists_gauss_patch_projection_covers_on_selected_smallCurvature_slices`
  directly on `M₀`).
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

universe u

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

private theorem locallyConnectedSpace_of_homeomorph {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [LocallyConnectedSpace A] (e : A ≃ₜ B) :
    LocallyConnectedSpace B := by
  rw [locallyConnectedSpace_iff_subsets_isOpen_isConnected]
  intro y U hU
  have hpre : e ⁻¹' U ∈ 𝓝 (e.symm y) := by
    have : Tendsto e (𝓝 (e.symm y)) (𝓝 (e (e.symm y))) := e.continuous.continuousAt
    rw [e.apply_symm_apply] at this
    exact this hU
  obtain ⟨V, hVsub, hVopen, hyV, hVconn⟩ :=
    (locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp inferInstance) (e.symm y) (e ⁻¹' U) hpre
  refine ⟨e '' V, ?_, e.isOpenMap V hVopen, ⟨e.symm y, hyV, e.apply_symm_apply y⟩,
    hVconn.image e e.continuous.continuousOn⟩
  rintro _ ⟨x, hx, rfl⟩; exact hVsub hx

private noncomputable def connectedComponentsEquivOfHomeomorph {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B) :
    ConnectedComponents A ≃ ConnectedComponents B where
  toFun := Quotient.map' e fun x₁ x₂ h ↦ by
    change connectedComponent x₁ = connectedComponent x₂ at h
    have hx₁ : x₁ ∈ connectedComponent x₂ := h ▸ mem_connectedComponent
    have hsub : e '' connectedComponent x₂ ⊆ connectedComponent (e x₂) :=
      ((isConnected_connectedComponent (x := x₂)).isPreconnected.image e e.continuous.continuousOn).subset_connectedComponent
        (mem_image_of_mem e (mem_connectedComponent (x := x₂)))
    exact (connectedComponent_eq (hsub (mem_image_of_mem e hx₁))).symm
  invFun := Quotient.map' e.symm fun y₁ y₂ h ↦ by
    change connectedComponent y₁ = connectedComponent y₂ at h
    have hy₁ : y₁ ∈ connectedComponent y₂ := h ▸ mem_connectedComponent
    have hsub : e.symm '' connectedComponent y₂ ⊆ connectedComponent (e.symm y₂) :=
      ((isConnected_connectedComponent (x := y₂)).isPreconnected.image e.symm e.symm.continuous.continuousOn).subset_connectedComponent
        (mem_image_of_mem e.symm (mem_connectedComponent (x := y₂)))
    exact (connectedComponent_eq (hsub (mem_image_of_mem e.symm hy₁))).symm
  left_inv c := by
    induction c using Quotient.ind with
    | _ x =>
      change Quotient.mk'' (e.symm (e x)) = Quotient.mk'' x
      rw [e.symm_apply_apply]
  right_inv c := by
    induction c using Quotient.ind with
    | _ y =>
      change Quotient.mk'' (e (e.symm y)) = Quotient.mk'' y
      rw [e.apply_symm_apply]

section ManifoldShrink

/-- Existence of a `Type 0` model `M₀` smoothly diffeomorphic (and Borel
measurable-equivalent) to any Hausdorff, second-countable smooth `Plane`-manifold
`M : Type u`. -/
public theorem exists_type0_smooth_surface_equiv
    (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M]
    [Nonempty M] :
    ∃ (M₀ : Type) (_ : TopologicalSpace M₀) (_ : T2Space M₀)
      (_ : SecondCountableTopology M₀) (_ : ChartedSpace Plane M₀)
      (_ : IsManifold IP ∞ M₀) (_ : MeasurableSpace M₀) (_ : BorelSpace M₀)
      (_ : Nonempty M₀) (e : Diffeomorph IP IP M₀ M ∞),
      Measurable e ∧ Measurable e.symm := by
  classical
  obtain ⟨enum, hB_basis⟩ := TopologicalSpace.exists_seq_basis M
  let f : M → Set ℕ := fun x ↦ {n : ℕ | x ∈ enum n}
  have hf_inj : Injective f := by
    intro x y hxy
    by_contra hne
    have hopen : IsOpen ({y}ᶜ : Set M) := isClosed_singleton.isOpen_compl
    obtain ⟨U, ⟨n, rfl⟩, hxU, hUsub⟩ := hB_basis.mem_nhds_iff.mp (hopen.mem_nhds hne)
    have hxn : n ∈ f x := hxU
    have hyn : n ∈ f y := hxy ▸ hxn
    exact hUsub hyn rfl
  let M₀ : Type := Set.range f
  let e_eq : M₀ ≃ M := (Equiv.ofInjective f hf_inj).symm
  let t₀ : TopologicalSpace M₀ := TopologicalSpace.induced e_eq inferInstance
  let : TopologicalSpace M₀ := t₀
  have he_ind : Topology.IsInducing e_eq := ⟨rfl⟩
  have he_homeo : M₀ ≃ₜ M :=
    { toEquiv := e_eq
      continuous_toFun := he_ind.continuous
      continuous_invFun := he_ind.continuous_iff.mpr (by
        have hcomp : (⇑e_eq ∘ e_eq.invFun) = id := funext e_eq.apply_symm_apply
        rw [hcomp]
        exact continuous_id) }
  have : T2Space M₀ := he_homeo.isEmbedding.t2Space
  have : SecondCountableTopology M₀ := he_homeo.isEmbedding.secondCountableTopology
  have : Nonempty M₀ := ⟨e_eq.symm (Classical.arbitrary M)⟩
  let m₀ : MeasurableSpace M₀ := MeasurableSpace.comap e_eq inferInstance
  let : MeasurableSpace M₀ := m₀
  have : BorelSpace M₀ := by
    refine ⟨?_⟩
    change MeasurableSpace.comap e_eq (inferInstance : MeasurableSpace M) = borel M₀
    rw [BorelSpace.measurable_eq (α := M)]
    exact (borel_comap (f := e_eq)).symm
  let pullChart : OpenPartialHomeomorph M Plane → OpenPartialHomeomorph M₀ Plane :=
    fun c ↦ he_homeo.toOpenPartialHomeomorph.trans c
  let c₀ : ChartedSpace Plane M₀ :=
    { atlas := pullChart '' (inferInstance : ChartedSpace Plane M).atlas
      chartAt := fun x ↦ pullChart (chartAt Plane (he_homeo x))
      mem_chart_source := fun x ↦ by
        simp [pullChart, mem_chart_source]
      chart_mem_atlas := fun x ↦ ⟨chartAt Plane (he_homeo x), chart_mem_atlas _ _, rfl⟩ }
  let : ChartedSpace Plane M₀ := c₀
  have : HasGroupoid M₀ (contDiffGroupoid ∞ IP) := by
    refine ⟨?_⟩
    rintro _ _ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
    have hmem : c₁.symm.trans c₂ ∈ contDiffGroupoid ∞ IP :=
      StructureGroupoid.compatible (contDiffGroupoid ∞ IP) hc₁ hc₂
    have heq : (pullChart c₁).symm.trans (pullChart c₂) = c₁.symm.trans c₂ := by
      ext z <;> simp [pullChart]
    simpa only [heq] using hmem
  have : IsManifold IP ∞ M₀ := {}
  have hcm_to : ContMDiff IP IP ∞ (he_homeo : M₀ → M) := by
    intro x
    rw [contMDiffAt_iff]
    refine ⟨he_homeo.continuous.continuousAt, ?_⟩
    have hchart : (extChartAt IP (he_homeo x) ∘ he_homeo ∘ (extChartAt IP x).symm) =ᶠ[𝓝 (extChartAt IP x x)] id := by
      have htgt : (chartAt Plane (he_homeo x)).target ∈ 𝓝 (chartAt Plane (he_homeo x) (he_homeo x)) :=
        (chartAt Plane (he_homeo x)).open_target.mem_nhds
          ((chartAt Plane (he_homeo x)).map_source (mem_chart_source Plane (he_homeo x)))
      filter_upwards [htgt] with y hy
      change (chartAt Plane (he_homeo x))
        (he_homeo (he_homeo.symm ((chartAt Plane (he_homeo x)).symm y))) = y
      rw [he_homeo.apply_symm_apply, (chartAt Plane (he_homeo x)).right_inv hy]
    exact contDiffWithinAt_id.congr_of_eventuallyEq
      (nhdsWithin_le_nhds hchart) (by
        change (chartAt Plane (he_homeo x))
          (he_homeo (he_homeo.symm ((chartAt Plane (he_homeo x)).symm
            (chartAt Plane (he_homeo x) (he_homeo x))))) =
          chartAt Plane (he_homeo x) (he_homeo x)
        rw [he_homeo.apply_symm_apply,
          (chartAt Plane (he_homeo x)).left_inv (mem_chart_source Plane (he_homeo x))])
  have hcm_inv : ContMDiff IP IP ∞ (he_homeo.symm : M → M₀) := by
    intro y
    rw [contMDiffAt_iff]
    refine ⟨he_homeo.symm.continuous.continuousAt, ?_⟩
    have hx_eq : he_homeo (he_homeo.symm y) = y := he_homeo.apply_symm_apply y
    have hchart : (extChartAt IP (he_homeo.symm y) ∘ he_homeo.symm ∘ (extChartAt IP y).symm) =ᶠ[𝓝 (extChartAt IP y y)] id := by
      have htgt : (chartAt Plane y).target ∈ 𝓝 (chartAt Plane y y) :=
        (chartAt Plane y).open_target.mem_nhds
          ((chartAt Plane y).map_source (mem_chart_source Plane y))
      filter_upwards [htgt] with z hz
      change (chartAt Plane (he_homeo (he_homeo.symm y)))
        (he_homeo (he_homeo.symm ((chartAt Plane y).symm z))) = z
      rw [hx_eq, he_homeo.apply_symm_apply, (chartAt Plane y).right_inv hz]
    exact contDiffWithinAt_id.congr_of_eventuallyEq
      (nhdsWithin_le_nhds hchart) (by
        change (chartAt Plane (he_homeo (he_homeo.symm y)))
          (he_homeo (he_homeo.symm ((chartAt Plane y).symm (chartAt Plane y y)))) =
          chartAt Plane y y
        rw [hx_eq, he_homeo.apply_symm_apply,
          (chartAt Plane y).left_inv (mem_chart_source Plane y)])
  let e : Diffeomorph IP IP M₀ M ∞ :=
    { toEquiv := he_homeo.toEquiv
      contMDiff_toFun := hcm_to
      contMDiff_invFun := hcm_inv }
  exact ⟨M₀, t₀, inferInstance, inferInstance, c₀, inferInstance, m₀, inferInstance,
    inferInstance, e, e.continuous.measurable, e.symm.continuous.measurable⟩

end ManifoldShrink

section SubsurfaceTransport

/-- Transport a `CompactSmoothSubsurface` along a smooth diffeomorphism `e`. -/
@[expose] public noncomputable def CompactSmoothSubsurface.mapDiffeomorph
    {A B : Type*} [TopologicalSpace A] [ChartedSpace Plane A]
    [TopologicalSpace B] [ChartedSpace Plane B] {n : ℕ∞ω}
    (e : Diffeomorph IP IP A B n) (S : CompactSmoothSubsurface A n) :
    CompactSmoothSubsurface B n :=
  let h : ↥S.carrier ≃ₜ ↥(e '' S.carrier) :=
    { toFun := fun x ↦ ⟨e x.1, mem_image_of_mem e x.2⟩
      invFun := fun y ↦ ⟨e.symm y.1, by
        obtain ⟨x, hx, hxy⟩ := y.2
        simpa [← hxy] using hx⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  letI : ChartedSpace (EuclideanHalfSpace 2) ↥S.carrier := S.atlas
  let pullHalf : OpenPartialHomeomorph ↥S.carrier (EuclideanHalfSpace 2) →
      OpenPartialHomeomorph ↥(e '' S.carrier) (EuclideanHalfSpace 2) :=
    fun c ↦ h.symm.toOpenPartialHomeomorph.trans c
  let cB : ChartedSpace (EuclideanHalfSpace 2) ↥(e '' S.carrier) :=
    { atlas := pullHalf '' S.atlas.atlas
      chartAt := fun y ↦ pullHalf (chartAt (EuclideanHalfSpace 2) (h.symm y))
      mem_chart_source := fun y ↦ by
        simp [pullHalf, mem_chart_source]
      chart_mem_atlas := fun y ↦ ⟨chartAt _ _, chart_mem_atlas _ _, rfl⟩ }
  { carrier := e '' S.carrier
    isCompact_carrier := S.isCompact_carrier.image e.continuous
    atlas := cB
    isManifold_carrier := by
      let : ChartedSpace (EuclideanHalfSpace 2) ↥(e '' S.carrier) := cB
      let : IsManifold (𝓡∂ 2) n ↥S.carrier := S.isManifold_carrier
      have : HasGroupoid ↥(e '' S.carrier) (contDiffGroupoid n (𝓡∂ 2)) := by
        refine ⟨?_⟩
        rintro _ _ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
        have hmem := StructureGroupoid.compatible (contDiffGroupoid n (𝓡∂ 2)) hc₁ hc₂
        have heq : (pullHalf c₁).symm.trans (pullHalf c₂) = c₁.symm.trans c₂ := by
          ext z
          · simp [pullHalf]
          · simp [pullHalf]
          · simp [pullHalf]
        simpa only [heq] using hmem
      exact {}
    smooth_inclusion := by
      let : ChartedSpace (EuclideanHalfSpace 2) ↥(e '' S.carrier) := cB
      let : IsManifold (𝓡∂ 2) n ↥S.carrier := S.isManifold_carrier
      have h_symm_sm : ContMDiff (𝓡∂ 2) (𝓡∂ 2) n (h.symm : ↥(e '' S.carrier) → ↥S.carrier) := by
        intro y
        rw [contMDiffAt_iff]
        refine ⟨h.symm.continuous.continuousAt, ?_⟩
        have hfn : (extChartAt (𝓡∂ 2) (h.symm y) ∘ h.symm ∘ (extChartAt (𝓡∂ 2) y).symm) =ᶠ[𝓝[range (𝓡∂ 2)] (extChartAt (𝓡∂ 2) y y)] id := by
          have htgt : (extChartAt (𝓡∂ 2) y).target ∈ 𝓝[range (𝓡∂ 2)] (extChartAt (𝓡∂ 2) y y) :=
            extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 2) y
          filter_upwards [htgt] with z hz
          have hz_r : z ∈ range (𝓡∂ 2) := by
            simpa [extChartAt_target] using hz.1
          have hz_c : (𝓡∂ 2).symm z ∈ (chartAt (EuclideanHalfSpace 2) (h.symm y)).target := by
            have hct : chartAt (EuclideanHalfSpace 2) y =
                pullHalf (chartAt (EuclideanHalfSpace 2) (h.symm y)) := rfl
            have hz2 := hz.2
            rw [hct] at hz2
            simpa [pullHalf] using hz2
          change (𝓡∂ 2) (chartAt (EuclideanHalfSpace 2) (h.symm y)
            (h.symm (h ((chartAt (EuclideanHalfSpace 2) (h.symm y)).symm ((𝓡∂ 2).symm z))))) = z
          rw [h.symm_apply_apply, (chartAt _ _).right_inv hz_c]
          exact (𝓡∂ 2).right_inv hz_r
        have hval : (extChartAt (𝓡∂ 2) (h.symm y) ∘ h.symm ∘ (extChartAt (𝓡∂ 2) y).symm)
            (extChartAt (𝓡∂ 2) y y) = extChartAt (𝓡∂ 2) y y := by
          change (𝓡∂ 2) (chartAt (EuclideanHalfSpace 2) (h.symm y)
            (h.symm (h ((chartAt (EuclideanHalfSpace 2) (h.symm y)).symm
              ((𝓡∂ 2).symm ((𝓡∂ 2) (chartAt (EuclideanHalfSpace 2) (h.symm y) (h.symm y)))))))) =
            (𝓡∂ 2) (chartAt (EuclideanHalfSpace 2) (h.symm y) (h.symm y))
          rw [(𝓡∂ 2).left_inv (chartAt (EuclideanHalfSpace 2) (h.symm y) (h.symm y)),
            h.symm_apply_apply,
            (chartAt _ _).left_inv (mem_chart_source _ _)]
        exact contDiffWithinAt_id.congr_of_eventuallyEq hfn hval
      have heq_incl : (Subtype.val : ↥(e '' S.carrier) → B) =
          (e : A → B) ∘ (Subtype.val : ↥S.carrier → A) ∘ (h.symm : ↥(e '' S.carrier) → ↥S.carrier) := by
        ext y; simp [h]
      rw [heq_incl]
      exact e.contMDiff.comp (S.smooth_inclusion.comp h_symm_sm)
    locallyConnected_boundary := by
      let : ChartedSpace (EuclideanHalfSpace 2) ↥(e '' S.carrier) := cB
      have hbd : ∀ y : ↥(e '' S.carrier),
          y ∈ (𝓡∂ 2).boundary ↥(e '' S.carrier) ↔ h.symm y ∈ (𝓡∂ 2).boundary ↥S.carrier := by
        intro y
        change extChartAt (𝓡∂ 2) y y ∈ frontier (range (𝓡∂ 2)) ↔
          extChartAt (𝓡∂ 2) (h.symm y) (h.symm y) ∈ frontier (range (𝓡∂ 2))
        rfl
      let hb : ↥((𝓡∂ 2).boundary ↥S.carrier) ≃ₜ ↥((𝓡∂ 2).boundary ↥(e '' S.carrier)) :=
        { toFun := fun x ↦ ⟨h x.1, (hbd (h x.1)).mpr (by simp [h, x.2])⟩
          invFun := fun y ↦ ⟨h.symm y.1, (hbd y.1).mp y.2⟩
          left_inv := fun x ↦ Subtype.ext (h.symm_apply_apply x.1)
          right_inv := fun y ↦ Subtype.ext (h.apply_symm_apply y.1)
          continuous_toFun := (h.continuous.comp continuous_subtype_val).subtype_mk _
          continuous_invFun := (h.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
      have : LocallyConnectedSpace ↥((𝓡∂ 2).boundary ↥S.carrier) := S.locallyConnected_boundary
      exact locallyConnectedSpace_of_homeomorph hb }

/-- Carrier image formula for `CompactSmoothSubsurface.mapDiffeomorph`. -/
public theorem CompactSmoothSubsurface.mapDiffeomorph_carrier
    {A B : Type*} [TopologicalSpace A] [ChartedSpace Plane A]
    [TopologicalSpace B] [ChartedSpace Plane B] {n : ℕ∞ω}
    (e : Diffeomorph IP IP A B n) (S : CompactSmoothSubsurface A n) :
    (S.mapDiffeomorph e).carrier = e '' S.carrier := rfl

/-- Ambient boundary image formula for `CompactSmoothSubsurface.mapDiffeomorph`. -/
public theorem CompactSmoothSubsurface.mapDiffeomorph_ambientBoundary
    {A B : Type*} [TopologicalSpace A] [T2Space A] [ChartedSpace Plane A]
    [TopologicalSpace B] [T2Space B] [ChartedSpace Plane B]
    (e : Diffeomorph IP IP A B ∞) (S : CompactSmoothSubsurface A ∞) :
    (S.mapDiffeomorph e).ambientBoundary = e '' S.ambientBoundary := by
  let : ChartedSpace (EuclideanHalfSpace 2) ↥(S.mapDiffeomorph e).carrier := (S.mapDiffeomorph e).atlas
  let : ChartedSpace (EuclideanHalfSpace 2) ↥S.carrier := S.atlas
  have hbd : ∀ y : ↥(S.mapDiffeomorph e).carrier,
      y ∈ (S.mapDiffeomorph e).boundary ↔
        (⟨e.symm y.1, by
          have hy : y.1 ∈ e '' S.carrier := y.2
          obtain ⟨x, hx, hxy⟩ := hy
          simpa [← hxy] using hx⟩ : ↥S.carrier) ∈ S.boundary := by
    intro y
    change extChartAt (𝓡∂ 2) y y ∈ frontier (range (𝓡∂ 2)) ↔
      extChartAt (𝓡∂ 2) _ _ ∈ frontier (range (𝓡∂ 2))
    rfl
  ext b
  simp only [CompactSmoothSubsurface.ambientBoundary, mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨e.symm y.1, ⟨⟨e.symm y.1, ?_⟩, (hbd y).mp hy, rfl⟩, e.apply_symm_apply y.1⟩
    have hyc : y.1 ∈ e '' S.carrier := y.2
    obtain ⟨x, hx, hxy⟩ := hyc
    simpa [← hxy] using hx
  · rintro ⟨a, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨⟨e x.1, mem_image_of_mem e x.2⟩, (hbd _).mpr ?_, rfl⟩
    simpa only [e.symm_apply_apply] using hx

/-- Interior image formula for `CompactSmoothSubsurface.mapDiffeomorph`. -/
public theorem CompactSmoothSubsurface.mapDiffeomorph_carrier_sdiff_ambientBoundary
    {A B : Type*} [TopologicalSpace A] [T2Space A] [ChartedSpace Plane A]
    [TopologicalSpace B] [T2Space B] [ChartedSpace Plane B]
    (e : Diffeomorph IP IP A B ∞) (S : CompactSmoothSubsurface A ∞) :
    (S.mapDiffeomorph e).carrier \ (S.mapDiffeomorph e).ambientBoundary =
      e '' (S.carrier \ S.ambientBoundary) := by
  rw [S.mapDiffeomorph_carrier e, S.mapDiffeomorph_ambientBoundary e,
    ← Set.image_sdiff (f := (e : A → B)) e.injective]

/-- `twiceEulerDefect` is preserved across universe levels by `mapDiffeomorph`. -/
public theorem CompactSmoothSubsurface.twiceEulerDefect_mapDiffeomorph_univ
    {M₀ : Type} {M : Type u} [TopologicalSpace M₀] [ChartedSpace Plane M₀]
    [TopologicalSpace M] [ChartedSpace Plane M] {n : ℕ∞ω}
    (e : Diffeomorph IP IP M₀ M n) (S : CompactSmoothSubsurface M₀ n) :
    (S.mapDiffeomorph e).twiceEulerDefect = S.twiceEulerDefect := by
  have hmem : ∀ y : M, y ∈ (S.mapDiffeomorph e).carrier → e.symm y ∈ S.carrier := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hy
    simpa only [e.symm_apply_apply] using hx
  let h : ↥S.carrier ≃ₜ ↥(S.mapDiffeomorph e).carrier :=
    { toFun := fun x ↦ ⟨e x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨e.symm y.1, hmem y.1 y.2⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  have hχ : materialEulerCharacteristic ↥(S.mapDiffeomorph e).carrier =
      materialEulerCharacteristic ↥S.carrier :=
    (materialEulerCharacteristic_congr_univ h).symm
  have hc : Nat.card (ConnectedComponents ↥(S.mapDiffeomorph e).carrier) =
      Nat.card (ConnectedComponents ↥S.carrier) :=
    Nat.card_congr (connectedComponentsEquivOfHomeomorph h).symm
  let cA : ChartedSpace (EuclideanHalfSpace 2) ↥S.carrier := S.atlas
  let cB : ChartedSpace (EuclideanHalfSpace 2) ↥(S.mapDiffeomorph e).carrier := (S.mapDiffeomorph e).atlas
  have hbd : ∀ y : ↥(S.mapDiffeomorph e).carrier,
      y ∈ (S.mapDiffeomorph e).boundary ↔ h.symm y ∈ S.boundary := by
    intro y
    change extChartAt (𝓡∂ 2) y y ∈ frontier (range (𝓡∂ 2)) ↔
      extChartAt (𝓡∂ 2) (h.symm y) (h.symm y) ∈ frontier (range (𝓡∂ 2))
    rfl
  let hb : ↥S.boundary ≃ₜ ↥(S.mapDiffeomorph e).boundary :=
    { toFun := fun x ↦ ⟨h x.1, (hbd (h x.1)).mpr (by rw [h.symm_apply_apply]; exact x.2)⟩
      invFun := fun y ↦ ⟨h.symm y.1, (hbd y.1).mp y.2⟩
      left_inv := fun x ↦ Subtype.ext (h.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (h.apply_symm_apply y.1)
      continuous_toFun := (h.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (h.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  have hb_card : Nat.card (ConnectedComponents ↥(S.mapDiffeomorph e).boundary) =
      Nat.card (ConnectedComponents ↥S.boundary) :=
    Nat.card_congr (connectedComponentsEquivOfHomeomorph hb).symm
  unfold CompactSmoothSubsurface.twiceEulerDefect
  rw [hχ, hc, hb_card]

/-- `materialTwiceCappedGenus` is preserved across universe levels by a diffeomorphism `e`. -/
public theorem materialTwiceCappedGenus_le_of_diffeomorph_univ
    {M₀ : Type} {M : Type u} [TopologicalSpace M₀] [ChartedSpace Plane M₀]
    [TopologicalSpace M] [ChartedSpace Plane M] {n : ℕ∞ω}
    (e : Diffeomorph IP IP M₀ M n) {G : ℕ}
    (hG : materialTwiceCappedGenus n (univ : Set M) ≤ (G : ℕ∞)) :
    materialTwiceCappedGenus n (univ : Set M₀) ≤ (G : ℕ∞) := by
  rw [materialTwiceCappedGenus_le_nat_iff] at hG ⊢
  intro S _
  rw [← S.twiceEulerDefect_mapDiffeomorph_univ e]
  exact hG (S.mapDiffeomorph e) (subset_univ _)

end SubsurfaceTransport

section SliceTransport

variable {M₀ : Type} {M : Type u} {E : Type*}
  [TopologicalSpace M₀] [T2Space M₀] [SecondCountableTopology M₀]
  [ChartedSpace Plane M₀] [IsManifold IP ∞ M₀] [MeasurableSpace M₀] [BorelSpace M₀]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Pull back a `ProperImmersedSurfaceSlice` from `M` to `M₀` along a smooth
Borel diffeomorphism `e : Diffeomorph IP IP M₀ M ∞`. -/
@[expose] public noncomputable def ProperImmersedSurfaceSlice.pullback
    (e : Diffeomorph IP IP M₀ M ∞) (S : ProperImmersedSurfaceSlice M E) :
    ProperImmersedSurfaceSlice M₀ E where
  charts i := e.toHomeomorph.toOpenPartialHomeomorph.trans (S.charts i)
  inverse i z := e.symm (S.inverse i z)
  cover x := by
    obtain ⟨i, hi⟩ := S.cover (e x)
    exact ⟨i, by simp [hi]⟩
  position x := S.position (e x)
  proper := S.proper.comp e.toHomeomorph.isProperMap
  chartSmooth i := by
    have hfun : (e.toHomeomorph.toOpenPartialHomeomorph.trans (S.charts i)).symm =
        e.symm ∘ (S.charts i).symm := rfl
    have htgt : (e.toHomeomorph.toOpenPartialHomeomorph.trans (S.charts i)).target =
        (S.charts i).target := by simp
    rw [hfun, htgt]
    exact e.symm.contMDiff.comp_contMDiffOn (S.chartSmooth i)
  inverseMeasurable i := e.symm.continuous.measurable.comp (S.inverseMeasurable i)
  inverse_eq i z hz := by
    have hz' : z ∈ (S.charts i).target := by simpa using hz
    change e.symm (S.inverse i z) = e.symm ((S.charts i).symm z)
    rw [S.inverse_eq i hz']
  transitions i j := by
    have heq : ((e.toHomeomorph.toOpenPartialHomeomorph.trans (S.charts i)).symm.trans
        (e.toHomeomorph.toOpenPartialHomeomorph.trans (S.charts j))) =
        (S.charts i).symm.trans (S.charts j) := by
      ext z <;> simp
    simpa only [heq] using S.transitions i j
  smooth i := by
    have htgt : (e.toHomeomorph.toOpenPartialHomeomorph.trans (S.charts i)).target =
        (S.charts i).target := by simp
    rw [htgt]
    simpa only [Function.comp_def, e.apply_symm_apply] using S.smooth i
  frameIndependent i z hz := by
    have hz' : z ∈ (S.charts i).target := by simpa using hz
    simpa only [Function.comp_def, e.apply_symm_apply] using S.frameIndependent i z hz'
  area := S.area.map e.symm
  area_compact_finite := by
    let : IsFiniteMeasureOnCompacts S.area := S.area_compact_finite
    refine ⟨fun K hK ↦ ?_⟩
    rw [Measure.map_apply e.symm.continuous.measurable hK.measurableSet]
    have heq : e.symm ⁻¹' K = e '' K := by
      ext y; constructor
      · intro hy; exact ⟨e.symm y, hy, e.apply_symm_apply y⟩
      · rintro ⟨x, hx, rfl⟩; simpa using hx
    rw [heq]
    exact (hK.image e.continuous).measure_lt_top
  area_chart i := by
    have hsrc : (e.toHomeomorph.toOpenPartialHomeomorph.trans (S.charts i)).source =
        e ⁻¹' (S.charts i).source := by simp
    have htgt : (e.toHomeomorph.toOpenPartialHomeomorph.trans (S.charts i)).target =
        (S.charts i).target := by simp
    rw [hsrc, htgt]
    have hpre : (S.area.map e.symm).restrict (e ⁻¹' (S.charts i).source) =
        (S.area.restrict (S.charts i).source).map e.symm := by
      ext A hA
      rw [Measure.restrict_apply hA,
        Measure.map_apply e.symm.continuous.measurable
          (hA.inter (e.continuous.measurable (S.charts i).open_source.measurableSet)),
        Measure.map_apply e.symm.continuous.measurable hA,
        Measure.restrict_apply (e.symm.continuous.measurable hA)]
      congr 1; ext y; simp
    rw [hpre, S.area_chart i, Measure.map_map e.symm.continuous.measurable (S.inverseMeasurable i)]
    congr 1
    ext z
    simp [Function.comp_def]

set_option linter.unusedSectionVars false in
public theorem ProperImmersedSurfaceSlice.pullback_position_apply
    (e : Diffeomorph IP IP M₀ M ∞) (S : ProperImmersedSurfaceSlice M E) (x : M₀) :
    (S.pullback e).position x = S.position (e x) := rfl

set_option linter.unusedSectionVars false in
public theorem ProperImmersedSurfaceSlice.pullback_tangentPlane
    (e : Diffeomorph IP IP M₀ M ∞) (S : ProperImmersedSurfaceSlice M E) (x : M₀) :
    (S.pullback e).tangentPlane x = S.tangentPlane (e x) := by
  obtain ⟨i, hi⟩ := S.cover (e x)
  have hi₀ : x ∈ ((S.pullback e).charts i).source := by
    simp [ProperImmersedSurfaceSlice.pullback, hi]
  have h1 := materialSurfacePlane_eq_chart (S.pullback e).charts (S.pullback e).inverse
    (S.pullback e).cover (S.pullback e).position (S.pullback e).frameIndependent
    (S.pullback e).inverse_eq (fun a b ↦ ((S.pullback e).transitions a b).of_le (by norm_num))
    (S.pullback e).smooth hi₀
  have h2 := materialSurfacePlane_eq_chart S.charts S.inverse S.cover S.position S.frameIndependent
    S.inverse_eq (fun a b ↦ (S.transitions a b).of_le (by norm_num)) S.smooth hi
  have hfun : (S.pullback e).position ∘ (S.pullback e).inverse i = S.position ∘ S.inverse i := by
    ext w; simp [ProperImmersedSurfaceSlice.pullback]
  have hch : (S.pullback e).charts i x = S.charts i (e x) := rfl
  change materialSurfacePlane (S.pullback e).charts (S.pullback e).inverse
      (S.pullback e).cover (S.pullback e).position (S.pullback e).frameIndependent x =
    materialSurfacePlane S.charts S.inverse S.cover S.position S.frameIndependent (e x)
  rw [h1, h2]
  simp only [hfun, hch]

set_option linter.unusedSectionVars false in
public theorem ProperImmersedSurfaceSlice.pullback_meanCurvature
    (e : Diffeomorph IP IP M₀ M ∞) (S : ProperImmersedSurfaceSlice M E) (x : M₀) :
    (S.pullback e).meanCurvature x = S.meanCurvature (e x) := by
  obtain ⟨i, hi⟩ := S.cover (e x)
  have hi₀ : x ∈ ((S.pullback e).charts i).source := by
    simp [ProperImmersedSurfaceSlice.pullback, hi]
  have h1 := materialMeanCurvature_eq_chart (S.pullback e).charts (S.pullback e).inverse
    (S.pullback e).cover (S.pullback e).position
    (S.pullback e).inverse_eq (S.pullback e).transitions (S.pullback e).smooth
    (S.pullback e).frameIndependent hi₀
  have h2 := materialMeanCurvature_eq_chart S.charts S.inverse S.cover S.position
    S.inverse_eq S.transitions S.smooth S.frameIndependent hi
  have hfun : (S.pullback e).position ∘ (S.pullback e).inverse i = S.position ∘ S.inverse i := by
    ext w; simp [ProperImmersedSurfaceSlice.pullback]
  have hch : (S.pullback e).charts i x = S.charts i (e x) := rfl
  change materialMeanCurvature (S.pullback e).charts (S.pullback e).inverse
      (S.pullback e).cover (S.pullback e).position x =
    materialMeanCurvature S.charts S.inverse S.cover S.position (e x)
  rw [h1, h2, hfun, hch]

set_option linter.unusedSectionVars false in
public theorem ProperImmersedSurfaceSlice.pullback_secondFundamentalSq
    (e : Diffeomorph IP IP M₀ M ∞) (S : ProperImmersedSurfaceSlice M E) (x : M₀) :
    (S.pullback e).secondFundamentalSq x = S.secondFundamentalSq (e x) := by
  obtain ⟨i, hi⟩ := S.cover (e x)
  have hi₀ : x ∈ ((S.pullback e).charts i).source := by
    simp [ProperImmersedSurfaceSlice.pullback, hi]
  have hfun : (S.pullback e).position ∘ (S.pullback e).inverse i = S.position ∘ S.inverse i := by
    ext w; simp [ProperImmersedSurfaceSlice.pullback]
  have hch : (S.pullback e).charts i x = S.charts i (e x) := rfl
  rw [(S.pullback e).secondFundamentalSq_eq_chart hi₀, S.secondFundamentalSq_eq_chart hi,
    hfun, hch]

set_option linter.unusedSectionVars false in
public theorem ProperImmersedSurfaceSlice.pullback_residual
    (e : Diffeomorph IP IP M₀ M ∞) (S : ProperImmersedSurfaceSlice M E) (τ : ℝ) (x : M₀) :
    (S.pullback e).residual τ x = S.residual τ (e x) := by
  obtain ⟨i, hi⟩ := S.cover (e x)
  have hz : S.charts i (e x) ∈ (S.charts i).target := (S.charts i).map_source hi
  have hx1 : (S.pullback e).inverse i (S.charts i (e x)) = x := by
    rw [(S.pullback e).inverse_eq i (by simpa [ProperImmersedSurfaceSlice.pullback] using hz)]
    change e.symm ((S.charts i).symm (S.charts i (e x))) = x
    rw [(S.charts i).left_inv hi, e.symm_apply_apply]
  have hx2 : S.inverse i (S.charts i (e x)) = e x := by
    rw [S.inverse_eq i hz, (S.charts i).left_inv hi]
  have h1 := (S.pullback e).residual_eq_chart τ (i := i)
    (by simpa [ProperImmersedSurfaceSlice.pullback] using hz)
  have h2 := S.residual_eq_chart τ (i := i) hz
  rw [hx1] at h1
  rw [hx2] at h2
  have hfun : (S.pullback e).position ∘ (S.pullback e).inverse i = S.position ∘ S.inverse i := by
    ext w; simp [ProperImmersedSurfaceSlice.pullback]
  rw [hfun] at h1
  exact h1.trans h2.symm

set_option linter.unusedSectionVars false in
public theorem ProperImmersedSurfaceSlice.pullback_varifold
    (e : Diffeomorph IP IP M₀ M ∞) (S : ProperImmersedSurfaceSlice M E) :
    (S.pullback e).varifold = S.varifold := by
  unfold ProperImmersedSurfaceSlice.varifold immersedMaterialSurfaceVarifold
  have hmeas_to : Measurable (fun x : M₀ ↦ ((S.pullback e).position x, (S.pullback e).tangentPlane x)) :=
    (S.pullback e).proper.continuous.measurable.prodMk (S.pullback e).continuous_tangentPlane.measurable
  change (S.area.map e.symm).map (fun x : M₀ ↦ ((S.pullback e).position x, (S.pullback e).tangentPlane x)) =
    S.area.map (fun y : M ↦ (S.position y, S.tangentPlane y))
  rw [Measure.map_map hmeas_to e.symm.continuous.measurable]
  congr 1; ext y
  · simp [ProperImmersedSurfaceSlice.pullback_position_apply]
  · change ((S.pullback e).tangentPlane (e.symm y) : E →L[ℝ] E) _ = (S.tangentPlane y : E →L[ℝ] E) _
    rw [ProperImmersedSurfaceSlice.pullback_tangentPlane, e.apply_symm_apply]

set_option linter.unusedSectionVars false in
public theorem ProperImmersedSurfaceSlice.pullback_curvatureEnergyMeasure
    (e : Diffeomorph IP IP M₀ M ∞) (S : ProperImmersedSurfaceSlice M E) :
    (S.pullback e).curvatureEnergyMeasure = S.curvatureEnergyMeasure := by
  unfold ProperImmersedSurfaceSlice.curvatureEnergyMeasure
  ext B hB
  rw [Measure.map_apply (S.pullback e).proper.continuous.measurable hB,
    Measure.map_apply S.proper.continuous.measurable hB,
    withDensity_apply _ ((S.pullback e).proper.continuous.measurable hB),
    withDensity_apply _ (S.proper.continuous.measurable hB)]
  have hmeas_f : Measurable (fun x : M₀ ↦ ENNReal.ofReal ((S.pullback e).secondFundamentalSq x)) :=
    (ENNReal.continuous_ofReal.comp (S.pullback e).continuous_secondFundamentalSq).measurable
  change ∫⁻ x in e ⁻¹' (S.position ⁻¹' B), ENNReal.ofReal ((S.pullback e).secondFundamentalSq x)
      ∂(S.area.map e.symm) =
    ∫⁻ y in S.position ⁻¹' B, ENNReal.ofReal (S.secondFundamentalSq y) ∂S.area
  rw [setLIntegral_map (e.continuous.measurable (S.proper.continuous.measurable hB))
    hmeas_f e.symm.continuous.measurable]
  have hset : e.symm ⁻¹' (e ⁻¹' (S.position ⁻¹' B)) = S.position ⁻¹' B := by
    ext y; simp
  rw [hset]
  exact lintegral_congr fun y ↦ by
    simp [ProperImmersedSurfaceSlice.pullback_secondFundamentalSq]

set_option linter.unusedSectionVars false in
public theorem ProperImmersedSurfaceSlice.pullback_defectLIntegral
    (e : Diffeomorph IP IP M₀ M ∞) (S : ProperImmersedSurfaceSlice M E) (τ R : ℝ) :
    (S.pullback e).defectLIntegral τ R = S.defectLIntegral τ R := by
  unfold ProperImmersedSurfaceSlice.defectLIntegral ProperImmersedSurfaceSlice.preimageBall
  have hmeas_f : Measurable (fun x : M₀ ↦ ENNReal.ofReal (‖(S.pullback e).residual τ x‖ ^ 2)) :=
    (ENNReal.continuous_ofReal.comp (((S.pullback e).continuous_residual τ).norm.pow 2)).measurable
  change ∫⁻ x in e ⁻¹' (S.position ⁻¹' Metric.ball 0 R),
      ENNReal.ofReal (‖(S.pullback e).residual τ x‖ ^ 2) ∂(S.area.map e.symm) =
    ∫⁻ y in S.position ⁻¹' Metric.ball 0 R,
      ENNReal.ofReal (‖S.residual τ y‖ ^ 2) ∂S.area
  rw [setLIntegral_map (e.continuous.measurable (S.proper.continuous.measurable Metric.isOpen_ball.measurableSet))
    hmeas_f e.symm.continuous.measurable]
  have hset : e.symm ⁻¹' (e ⁻¹' (S.position ⁻¹' Metric.ball 0 R)) = S.position ⁻¹' Metric.ball 0 R := by
    ext y; simp
  rw [hset]
  exact lintegral_congr fun y ↦ by
    simp [ProperImmersedSurfaceSlice.pullback_residual]

set_option linter.unusedSectionVars false in
public theorem ProperImmersedSurfaceSlice.pullback_gaussianDefectLIntegral
    (e : Diffeomorph IP IP M₀ M ∞) (S : ProperImmersedSurfaceSlice M E)
    (y : E) (t₀ t : ℝ) :
    (S.pullback e).gaussianDefectLIntegral y t₀ t = S.gaussianDefectLIntegral y t₀ t := by
  unfold ProperImmersedSurfaceSlice.gaussianDefectLIntegral
  have hpos := (S.pullback e).proper.continuous
  have hH := (S.pullback e).continuous_meanCurvature
  have hP := (S.pullback e).continuous_tangentPlane
  have hN : Continuous (fun x : M₀ ↦ (S.pullback e).position x - y -
      ((S.pullback e).tangentPlane x).val ((S.pullback e).position x - y)) :=
    continuous_surfaceVarifoldNormalPosition.comp ((hpos.sub continuous_const).prodMk hP)
  have hmeas_f : Measurable (fun x : M₀ ↦
      ENNReal.ofReal (gaussianDefectIntegrand t₀ t ((S.pullback e).position x - y)
        ((S.pullback e).meanCurvature x)
        ((S.pullback e).position x - y -
          ((S.pullback e).tangentPlane x).val ((S.pullback e).position x - y)))) := by
    refine (ENNReal.continuous_ofReal.comp ?_).measurable
    unfold gaussianDefectIntegrand Huisken1990.backwardGaussian
    have hg : Continuous (fun x : M₀ ↦
        (4 * Real.pi * (t₀ - t)) ^ (-(((2 : ℕ) : ℝ) / 2)) *
          Real.exp (-(‖(S.pullback e).position x - y‖ ^ 2) / (4 * (t₀ - t)))) := by
      have hsq : Continuous (fun x : M₀ ↦ -(‖(S.pullback e).position x - y‖ ^ 2) / (4 * (t₀ - t))) :=
        (((hpos.sub continuous_const).norm.pow 2).neg).div_const _
      exact continuous_const.mul (Real.continuous_exp.comp hsq)
    exact hg.mul ((hH.add (hN.const_smul ((2 * (t₀ - t))⁻¹))).norm.pow 2)
  change ∫⁻ x, _ ∂(S.area.map e.symm) = _
  rw [lintegral_map hmeas_f e.symm.continuous.measurable]
  exact lintegral_congr fun z ↦ by
    simp only [ProperImmersedSurfaceSlice.pullback_position_apply,
      ProperImmersedSurfaceSlice.pullback_meanCurvature,
      ProperImmersedSurfaceSlice.pullback_tangentPlane, e.apply_symm_apply]

set_option linter.unusedSectionVars false in
/-- Transport `HasCurvatureConcentrationSet` from `M` to `M₀` along `e`. -/
public theorem HasCurvatureConcentrationSet.pullback
    (e : Diffeomorph IP IP M₀ M ∞)
    {S : ℕ → ProperImmersedSurfaceSlice M E} {Λ : Measure E} {N Q : Set E}
    {ε : ℝ} {B : ℝ → ℝ}
    (hQ : HasCurvatureConcentrationSet S Λ N Q ε B) :
    HasCurvatureConcentrationSet (fun j ↦ (S j).pullback e) Λ N Q ε B := by
  simpa [HasCurvatureConcentrationSet, ProperImmersedSurfaceSlice.pullback_curvatureEnergyMeasure]
    using hQ

set_option linter.unusedSectionVars false in
/-- Transport `HasGaussianBlowupSelection` from `M` to `M₀` along `e`,
re-generating `HasSelectedGaussProjectionCovers` directly on `M₀`. -/
public theorem HasGaussianBlowupSelection.pullback [Nonempty M₀]
    (e : Diffeomorph IP IP M₀ M ∞)
    {F : ℝ × M → E} {μ : ℝ → Measure M} {y : E} {T : ℝ} {k t : ℕ → ℝ}
    {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
    {ν Λ : Measure E} [Λ.Regular]
    {C : ℝ} {B : ℝ → ℝ}
    (hsel : HasGaussianBlowupSelection F μ y T k t S W ν Λ C B)
    (hmass : surfaceVarifoldMass W = ν)
    (hC0 : 0 ≤ C) :
    HasGaussianBlowupSelection
      (fun p : ℝ × M₀ ↦ F (p.1, e p.2))
      (fun s ↦ (μ s).map e.symm)
      y T k t (fun j ↦ (S j).pullback e) W ν Λ C B := by
  obtain ⟨hconv, hdg, hstep, hΛbd, hcov⟩ := hsel
  obtain ⟨hk, hz, ht, hPhys, hV, hA, hΛ, hH, hD⟩ := hconv
  have hconv₀ : HasConvergingMaterialSlices
      (fun p : ℝ × M₀ ↦ F (p.1, e p.2)) (fun s ↦ (μ s).map e.symm)
      y T k t (fun j ↦ (S j).pullback e) W ν Λ C := by
    refine ⟨hk, hz, ht, fun j ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨htj, htm, hpos, harea, hsm, hC3, hgr⟩ := hPhys j
      refine ⟨htj, htm, ?_, ?_, ?_, ?_, ?_⟩
      · ext x; change (S j).position (e x) = _; rw [hpos]; rfl
      · change (S j).area.map e.symm = _
        rw [harea]
        unfold parabolicMaterialMeasure
        ext A hA
        simp [Measure.map_apply e.symm.continuous.measurable hA]
      · exact hsm.comp e.contMDiff
      · intro i
        have htgt : (((S j).pullback e).charts i).target = ((S j).charts i).target := by
          simp [ProperImmersedSurfaceSlice.pullback]
        rw [htgt]
        simpa only [ProperImmersedSurfaceSlice.pullback, Function.comp_def, e.apply_symm_apply]
          using hC3 i
      · intro x r hr
        rw [ProperImmersedSurfaceSlice.pullback_varifold]
        exact hgr x r hr
    · simpa only [ProperImmersedSurfaceSlice.pullback_varifold] using hV
    · have heq : ∀ j,
          parabolicAreaFlowRescale y T (k j) (fun s ↦ ((μ s).map e.symm).map (fun x ↦ F (s, e x))) (t j) =
          parabolicAreaFlowRescale y T (k j) (fun s ↦ (μ s).map (fun z ↦ F (s, z))) (t j) := by
        intro j
        unfold parabolicAreaFlowRescale
        congr 1
        dsimp only
        have hm : Measurable (fun x : M₀ ↦ F (T + k j ^ 2 * t j, e x)) := by
          have := (hPhys j).2.2.2.2.1.continuous.measurable
          have hpos_eq := (hPhys j).2.2.1
          rw [hpos_eq] at this
          have hfun : (fun x : M₀ ↦ F (T + k j ^ 2 * t j, e x)) =
              (fun z : E ↦ k j • z + y) ∘ (fun x ↦ parabolicMaterialPosition y T (k j) F (t j, e x)) := by
            ext x
            simp [parabolicMaterialPosition, smul_smul, mul_inv_cancel₀ (hk j).ne']
          rw [hfun]
          exact (by fun_prop : Measurable fun z : E ↦ k j • z + y).comp (this.comp e.continuous.measurable)
        rw [Measure.map_map hm e.symm.continuous.measurable]
        congr 1; ext z; simp
      simpa only [heq] using hA
    · simpa only [ProperImmersedSurfaceSlice.pullback_curvatureEnergyMeasure] using hΛ
    · have hrg : ∀ j, range ((S j).pullback e).position = range (S j).position := fun j ↦ by
        ext z; constructor
        · rintro ⟨x, hx⟩; exact ⟨e x, hx⟩
        · rintro ⟨z', hz'⟩; exact ⟨e.symm z', by simpa [ProperImmersedSurfaceSlice.pullback] using hz'⟩
      simpa only [hrg] using hH
    · intro R hR
      simpa only [ProperImmersedSurfaceSlice.pullback_defectLIntegral] using hD R hR
  refine ⟨hconv₀, ?_, ?_, hΛbd, ?_⟩
  · simpa only [ProperImmersedSurfaceSlice.pullback_gaussianDefectLIntegral] using hdg
  · intro j
    simpa only [ProperImmersedSurfaceSlice.pullback_gaussianDefectLIntegral,
      ProperImmersedSurfaceSlice.pullback_curvatureEnergyMeasure] using hstep j
  · intro ε hε
    obtain ⟨Q, hQ, _⟩ := hcov ε hε
    refine ⟨Q, hQ.pullback e, ?_⟩
    intro x hx δ a b hδ ha hab hTilt
    have hxW : x ∈ (surfaceVarifoldMass W).support := hmass.symm ▸ hx.1
    have hsmall : Λ {x} < ENNReal.ofReal (ε ^ 2) := by
      rw [hQ.1] at hx; exact lt_of_not_ge hx.2
    exact exists_gauss_patch_projection_covers_on_selected_smallCurvature_slices
      (fun j ↦ (S j).pullback e)
      (fun j i ↦ (hconv₀.2.2.2.1 j).2.2.2.2.2.1 i)
      W Λ hconv₀.2.2.2.2.1 hconv₀.2.2.2.2.2.2.1 hC0
      (fun j z r hr ↦ (hconv₀.2.2.2.1 j).2.2.2.2.2.2 z r hr)
      hxW hsmall hδ ha hab hTilt

end SliceTransport

end LeanGeometry.Ilmanen1995
