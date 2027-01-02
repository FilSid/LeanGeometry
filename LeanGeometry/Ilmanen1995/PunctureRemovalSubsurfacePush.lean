module

public import LeanGeometry.Ilmanen1995.PunctureRemovalGenus
public import LeanGeometry.Ilmanen1995.BlowupAtlasLemma12
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Puncture-removal closure: boundary inward push & open-embedding pullback
(Ilmanen 1995, Theorem 1, Step 4)

This module proves the unconditional geometric reductions for puncture removal on
`X := TauCeti.PunctureFilling φ`:

1. **`pullback_compactSmoothSubsurface_of_openEmbedding` & `pullback_compactSmoothSubsurface_incl`**:
   any compact smooth subsurface `S` of `X` avoiding `range (PunctureFilling.center φ)` pulls back
   along the `C^∞` open embedding `PunctureFilling.incl φ : Y → X` to a compact smooth subsurface
   `S'` of `Y` with a boundary-preserving homeomorphism `S.carrier ≃ₜ S'.carrier`, hence
   `S.twiceEulerDefect = S'.twiceEulerDefect`.
2. **`exists_inward_push_halfSpace` & `exists_subsurface_avoiding_boundary_point`**:
   given any compact smooth subsurface `S` of a smooth `ℝ × ℝ`-manifold `X` and any boundary point
   `p ∈ S.boundary`, a localized global `C^∞` diffeomorphism `g(x, y) = (x, y + ε β(x, y))` inside
   a single half-space boundary chart pushes `S.carrier` strictly off `p.val` while remaining
   inside `S.carrier`, producing `S₁ : CompactSmoothSubsurface X ∞` with
   `S₁.carrier ⊆ S.carrier \ {p.val}` and a boundary-preserving homeomorphism
   `S.carrier ≃ₜ S₁.carrier`, hence `S₁.twiceEulerDefect = S.twiceEulerDefect`.
3. **`exists_subsurface_avoiding_boundary_finset`**:
   finite induction clears any finite set of points on `S.boundary` simultaneously while keeping
   already-avoided points avoided.
4. **`materialTwiceCappedGenus_punctureFilling_le_of_interior_excision`** and
   **`punctureFilling_isManifold_and_genus_of_interior_excision`**:
   combine (1)–(3) with `PunctureRemovalGenus.finite_center_indices_in_compact` so that only
   strictly interior puncture excision remains to bound
   `materialTwiceCappedGenus ∞ (univ : Set X) ≤ (G : ℕ∞)`.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "𝔻*" => Set.Elem (Metric.ball (0 : ℂ) 1 \ {0})

section HomeomorphTransport

variable {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]

/-- Transport a `ChartedSpace H β` back along a homeomorphism `e : α ≃ₜ β`. -/
@[expose, instance_reducible]
public def chartedSpaceOfHomeomorph {H : Type*} [TopologicalSpace H]
    (e : α ≃ₜ β) (c : ChartedSpace H β) : ChartedSpace H α where
  atlas := (fun f : OpenPartialHomeomorph β H ↦
    e.toOpenPartialHomeomorph.trans f) '' c.atlas
  chartAt a := e.toOpenPartialHomeomorph.trans (c.chartAt (e a))
  mem_chart_source a := by
    simp only [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
      Homeomorph.toOpenPartialHomeomorph_apply, univ_inter, mem_preimage]
    exact c.mem_chart_source (e a)
  chart_mem_atlas a := ⟨c.chartAt (e a), c.chart_mem_atlas (e a), rfl⟩

/-- Transport `HasGroupoid H G` back along a homeomorphism `e : α ≃ₜ β`. -/
public theorem hasGroupoid_of_homeomorph {H : Type*} [TopologicalSpace H]
    (e : α ≃ₜ β) (c : ChartedSpace H β) (G : StructureGroupoid H)
    (hG : @HasGroupoid H _ β _ c G) :
    @HasGroupoid H _ α _ (chartedSpaceOfHomeomorph e c) G := by
  let _ : ChartedSpace H β := c
  let _ : ChartedSpace H α := chartedSpaceOfHomeomorph e c
  refine ⟨?_⟩
  rintro _ _ ⟨f, hf, rfl⟩ ⟨f', hf', rfl⟩
  have hmem : f.symm ≫ₕ f' ∈ G := hG.compatible hf hf'
  have heq : (e.toOpenPartialHomeomorph.trans f).symm ≫ₕ
      (e.toOpenPartialHomeomorph.trans f') = f.symm ≫ₕ f' := by
    apply OpenPartialHomeomorph.ext
    · intro x
      change f' (e (e.symm (f.symm x))) = f' (f.symm x)
      rw [e.apply_symm_apply]
    · intro x
      change f (e (e.symm (f'.symm x))) = f (f'.symm x)
      rw [e.apply_symm_apply]
    · ext x
      simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        Homeomorph.toOpenPartialHomeomorph_target,
        Homeomorph.toOpenPartialHomeomorph_source, Homeomorph.toOpenPartialHomeomorph_symm_apply,
        Homeomorph.toOpenPartialHomeomorph_apply, preimage_univ, inter_univ, mem_inter_iff,
        mem_preimage, Homeomorph.apply_symm_apply, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
        OpenPartialHomeomorph.trans_apply, univ_inter]
  exact heq ▸ hmem

/-- Transport `IsManifold I n β` back along a homeomorphism `e : α ≃ₜ β`. -/
public theorem isManifold_of_homeomorph {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
    (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω)
    (e : α ≃ₜ β) (c : ChartedSpace H β) (hM : @IsManifold 𝕜 _ E _ _ H _ I n β _ c) :
    @IsManifold 𝕜 _ E _ _ H _ I n α _ (chartedSpaceOfHomeomorph e c) := by
  let _ : ChartedSpace H α := chartedSpaceOfHomeomorph e c
  have : HasGroupoid α (contDiffGroupoid n I) :=
    hasGroupoid_of_homeomorph e c (contDiffGroupoid n I) hM.toHasGroupoid
  exact IsManifold.mk

/-- A homeomorphism preserves the manifold boundary with respect to `chartedSpaceOfHomeomorph`. -/
public theorem mem_boundary_chartedSpaceOfHomeomorph
    (e : α ≃ₜ β) (c : ChartedSpace (EuclideanHalfSpace 2) β) (a : α) :
    (letI := chartedSpaceOfHomeomorph e c; a ∈ (𝓡∂ 2).boundary α) ↔
      (letI := c; e a ∈ (𝓡∂ 2).boundary β) := by
  let _ : ChartedSpace (EuclideanHalfSpace 2) β := c
  let _ : ChartedSpace (EuclideanHalfSpace 2) α := chartedSpaceOfHomeomorph e c
  change (𝓡∂ 2).IsBoundaryPoint a ↔ (𝓡∂ 2).IsBoundaryPoint (e a)
  rw [ModelWithCorners.isBoundaryPoint_iff, ModelWithCorners.isBoundaryPoint_iff]
  change (extChartAt (𝓡∂ 2) a a) ∈ frontier (range (𝓡∂ 2)) ↔
    (extChartAt (𝓡∂ 2) (e a) (e a)) ∈ frontier (range (𝓡∂ 2))
  simp only [extChartAt, OpenPartialHomeomorph.extend_coe, Function.comp_apply]
  change (𝓡∂ 2) ((c.chartAt (e a)) (e a)) ∈ frontier (range (𝓡∂ 2)) ↔
    (𝓡∂ 2) ((c.chartAt (e a)) (e a)) ∈ frontier (range (𝓡∂ 2))
  rfl

/-- A homeomorphism induces a homeomorphism on manifold boundaries for `chartedSpaceOfHomeomorph`. -/
public def boundaryHomeomorph_of_homeomorph
    (e : α ≃ₜ β) (c : ChartedSpace (EuclideanHalfSpace 2) β) :
    @Subtype α (fun a ↦ letI := chartedSpaceOfHomeomorph e c; a ∈ (𝓡∂ 2).boundary α) ≃ₜ
    @Subtype β (fun b ↦ letI := c; b ∈ (𝓡∂ 2).boundary β) where
  toFun a := ⟨e a.val, (mem_boundary_chartedSpaceOfHomeomorph e c a.val).mp a.property⟩
  invFun b := ⟨e.symm b.val, (mem_boundary_chartedSpaceOfHomeomorph e c (e.symm b.val)).mpr (by
    simpa only [Homeomorph.apply_symm_apply] using b.property)⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a.val)
  right_inv b := Subtype.ext (e.apply_symm_apply b.val)
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

end HomeomorphTransport

section PullbackIncl

set_option maxHeartbeats 400000 in
/-- Pull back a `CompactSmoothSubsurface X ∞` along a `C^∞` open embedding `j : Y → X`
whose inverse on `range j` is `C^∞`, preserving carrier topology, boundary, and
`twiceEulerDefect`. -/
public theorem pullback_compactSmoothSubsurface_of_openEmbedding.{u}
    {Y X : Type u} [TopologicalSpace Y] [Nonempty Y] [ChartedSpace Plane Y]
    [TopologicalSpace X] [ChartedSpace Plane X]
    {j : Y → X} (hj_emb : IsOpenEmbedding j)
    (hj_inv_smooth : ∀ x ∈ range j,
      ContMDiffAt IP IP ∞ (hj_emb.toPartialHomeomorph).symm x)
    (S : CompactSmoothSubsurface X ∞) (hS_sub : S.carrier ⊆ range j) :
    ∃ S' : CompactSmoothSubsurface Y ∞,
      S'.carrier = j ⁻¹' S.carrier ∧
      S.twiceEulerDefect = S'.twiceEulerDefect := by
  let K' : Set Y := j ⁻¹' S.carrier
  have hK'_compact : IsCompact K' :=
    hj_emb.isInducing.isCompact_preimage' S.isCompact_carrier hS_sub
  let jP : PartialHomeomorph Y X := hj_emb.toPartialHomeomorph
  have hjP_target : jP.target = range j := by
    simp [jP, IsEmbedding.toPartialHomeomorph_target]
  have hinv_mem : ∀ x : S.carrier, jP.symm x.val ∈ K' := fun x ↦ by
    have hx : x.val ∈ jP.target := hjP_target.symm ▸ hS_sub x.property
    have hmap : j (jP.symm x.val) = x.val := jP.right_inv hx
    change j (jP.symm x.val) ∈ S.carrier
    rw [hmap]
    exact x.property
  let e : K' ≃ₜ S.carrier :=
    { toFun := fun y ↦ ⟨j y.val, y.property⟩
      invFun := fun x ↦ ⟨jP.symm x.val, hinv_mem x⟩
      left_inv := fun y ↦ Subtype.ext (jP.left_inv (mem_univ y.val))
      right_inv := fun x ↦ Subtype.ext (jP.right_inv (hjP_target.symm ▸ hS_sub x.property))
      continuous_toFun := (hj_emb.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := Continuous.subtype_mk
        (jP.symm.continuousOn.comp_continuous continuous_subtype_val
          fun x ↦ show x.val ∈ jP.target from hjP_target.symm ▸ hS_sub x.property) hinv_mem }
  let atlas' : ChartedSpace (EuclideanHalfSpace 2) K' :=
    chartedSpaceOfHomeomorph e S.atlas
  have hMan' : @IsManifold ℝ _ E2 _ _ (EuclideanHalfSpace 2) _ (𝓡∂ 2) ∞ K' _ atlas' :=
    isManifold_of_homeomorph (𝓡∂ 2) ∞ e S.atlas S.isManifold_carrier
  have hSmooth' :
      letI := atlas'
      ContMDiff (𝓡∂ 2) IP ∞ (Subtype.val : K' → Y) := by
    let _ : ChartedSpace (EuclideanHalfSpace 2) S.carrier := S.atlas
    let _ : ChartedSpace (EuclideanHalfSpace 2) K' := atlas'
    intro y
    have h1 : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (e : K' → S.carrier) y := by
      rw [contMDiffAt_iff]
      refine ⟨e.continuous.continuousAt, ?_⟩
      have heq : EqOn (extChartAt (𝓡∂ 2) (e y) ∘ e ∘ (extChartAt (𝓡∂ 2) y).symm) id
          (extChartAt (𝓡∂ 2) y).target := by
        intro z hz
        have hzr : z ∈ range (𝓡∂ 2) := by
          simpa [extChartAt, OpenPartialHomeomorph.extend_target] using hz.1
        have hzt : (𝓡∂ 2).symm z ∈ (S.atlas.chartAt (e y)).target := by
          have hz' : z ∈ ((chartAt (EuclideanHalfSpace 2) y).extend (𝓡∂ 2)).target := hz
          rw [OpenPartialHomeomorph.extend_target] at hz'
          have h1 : (𝓡∂ 2).symm z ∈ (e.toOpenPartialHomeomorph.trans (S.atlas.chartAt (e y))).target := hz'.1
          simpa [OpenPartialHomeomorph.trans_target] using h1
        change (𝓡∂ 2) ((S.atlas.chartAt (e y))
          (e (e.symm ((S.atlas.chartAt (e y)).symm ((𝓡∂ 2).symm z))))) = z
        rw [e.apply_symm_apply, (S.atlas.chartAt (e y)).right_inv hzt, (𝓡∂ 2).right_inv hzr]
      have hnhds : (extChartAt (𝓡∂ 2) y).target ∈ 𝓝[range (𝓡∂ 2)] (extChartAt (𝓡∂ 2) y y) :=
        extChartAt_target_mem_nhdsWithin y
      exact contDiffWithinAt_id.congr_of_eventuallyEq
        (Eventually.mono hnhds fun z hz ↦ heq hz)
        (heq (mem_extChartAt_target y))
    have h2 : ContMDiffAt (𝓡∂ 2) IP ∞ (Subtype.val : S.carrier → X) (e y) :=
      S.smooth_inclusion (e y)
    have h3 : ContMDiffAt IP IP ∞ jP.symm (e y).val :=
      hj_inv_smooth (e y).val (hS_sub (e y).property)
    have hcomp := (h3.comp (e y) h2).comp y h1
    refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
    change z.val = jP.symm (j z.val)
    exact (jP.left_inv (mem_univ z.val)).symm
  have hLC' :
      letI := atlas'
      LocallyConnectedSpace ((𝓡∂ 2).boundary K') := by
    let _ := S.atlas
    let _ := atlas'
    let hb := boundaryHomeomorph_of_homeomorph e S.atlas
    have : LocallyConnectedSpace ((𝓡∂ 2).boundary S.carrier) := S.locallyConnected_boundary
    exact Topology.IsOpenEmbedding.locallyConnectedSpace (f := hb) hb.isOpenEmbedding
  let S' : CompactSmoothSubsurface Y ∞ := ⟨K', hK'_compact, atlas', hMan', hSmooth', hLC'⟩
  refine ⟨S', rfl, ?_⟩
  exact twiceEulerDefect_eq_of_homeomorph S S' e.symm
    (boundaryHomeomorph_of_homeomorph e S.atlas).symm

/-- Every compact smooth subsurface of `PunctureFilling φ` avoiding all added puncture
centers pulls back along `PunctureFilling.incl φ` to a compact smooth subsurface of `Y`
with identical `twiceEulerDefect`. -/
public theorem pullback_compactSmoothSubsurface_incl.{u}
    {Y ι : Type u} [TopologicalSpace Y] [Nonempty Y] [ChartedSpace ℂ Y] [IsManifold IC ∞ Y]
    {φ : ι → 𝔻* → Y} (hφ_emb : ∀ i, IsOpenEmbedding (φ i))
    (hφ_atlas : ∀ i, PunctureFilling.puncturedDiscChart (hφ_emb i) ∈
      IsManifold.maximalAtlas IC ∞ Y)
    (S :
      letI : ChartedSpace Plane (PunctureFilling φ) :=
        @chartedSpacePlaneOfComplex (PunctureFilling φ) _ (PunctureFilling.chartedSpace hφ_emb)
      CompactSmoothSubsurface (PunctureFilling φ) ∞)
    (havoid :
      letI : ChartedSpace Plane (PunctureFilling φ) :=
        @chartedSpacePlaneOfComplex (PunctureFilling φ) _ (PunctureFilling.chartedSpace hφ_emb)
      ∀ i : ι, PunctureFilling.center φ i ∉ S.carrier) :
    letI : ChartedSpace Plane Y := chartedSpacePlaneOfComplex Y
    letI : ChartedSpace Plane (PunctureFilling φ) :=
      @chartedSpacePlaneOfComplex (PunctureFilling φ) _ (PunctureFilling.chartedSpace hφ_emb)
    ∃ S' : CompactSmoothSubsurface Y ∞,
      S'.carrier = PunctureFilling.incl φ ⁻¹' S.carrier ∧
      S.twiceEulerDefect = S'.twiceEulerDefect := by
  let _ : ChartedSpace ℂ (PunctureFilling φ) := PunctureFilling.chartedSpace hφ_emb
  let _ : ChartedSpace Plane (PunctureFilling φ) := chartedSpacePlaneOfComplex (PunctureFilling φ)
  let _ : ChartedSpace Plane Y := chartedSpacePlaneOfComplex Y
  have hφ_cont : ∀ i, Continuous (φ i) := fun i ↦ (hφ_emb i).continuous
  have hj_emb : IsOpenEmbedding (PunctureFilling.incl φ) :=
    PunctureFilling.isOpenEmbedding_incl hφ_cont
  have hjP_src : (hj_emb.toPartialHomeomorph).symm.source = range (PunctureFilling.incl φ) := by
    simp [IsEmbedding.toPartialHomeomorph_target]
  have hS_sub : S.carrier ⊆ range (PunctureFilling.incl φ) := by
    intro x hx
    induction x using PunctureFilling.induction with
    | incl y => exact mem_range_self y
    | center i => exact (havoid i hx).elim
  have hj_inv_smooth : ∀ x ∈ range (PunctureFilling.incl φ),
      ContMDiffAt IP IP ∞ (hj_emb.toPartialHomeomorph).symm x := by
    rintro _ ⟨y₀, rfl⟩
    rw [contMDiffAt_iff]
    refine ⟨(hj_emb.toPartialHomeomorph).symm.continuousOn.continuousAt
      (by rw [hjP_src]; exact hj_emb.isOpen_range.mem_nhds (mem_range_self y₀)), ?_⟩
    let c_y₀ : OpenPartialHomeomorph Y ℂ := chartAt ℂ y₀
    let c_x₀ : OpenPartialHomeomorph (PunctureFilling φ) ℂ := chartAt ℂ (PunctureFilling.incl φ y₀)
    have hleft : (hj_emb.toPartialHomeomorph).symm (PunctureFilling.incl φ y₀) = y₀ :=
      (hj_emb.toPartialHomeomorph).left_inv (mem_univ y₀)
    have hc : c_x₀ (PunctureFilling.incl φ y₀) = c_y₀ y₀ := by
      simp [c_x₀, c_y₀]
    have hopen : IsOpen (complexToPlaneCLE.symm ⁻¹' c_x₀.target : Set Plane) :=
      c_x₀.open_target.preimage complexToPlaneCLE.symm.continuous
    have hev : (extChartAt IP ((hj_emb.toPartialHomeomorph).symm (PunctureFilling.incl φ y₀)) ∘
        (hj_emb.toPartialHomeomorph).symm ∘
        (extChartAt IP (PunctureFilling.incl φ y₀)).symm) =ᶠ[𝓝[range IP]
          (extChartAt IP (PunctureFilling.incl φ y₀) (PunctureFilling.incl φ y₀))] id := by
      refine Eventually.filter_mono nhdsWithin_le_nhds ?_
      filter_upwards [hopen.mem_nhds (by
        have hval : extChartAt IP (PunctureFilling.incl φ y₀) (PunctureFilling.incl φ y₀) =
            complexToPlaneCLE (c_y₀ y₀) := by
          change complexToPlaneCLE (c_x₀ (PunctureFilling.incl φ y₀)) = complexToPlaneCLE (c_y₀ y₀)
          rw [hc]
        rw [hval, mem_preimage, complexToPlaneCLE.symm_apply_apply, ← hc]
        exact c_x₀.map_source (mem_chart_source ℂ _))] with z hz
      have hz_t : complexToPlaneCLE.symm z ∈ c_x₀.target := hz
      have hsymm : c_x₀.symm (complexToPlaneCLE.symm z) =
          PunctureFilling.incl φ (c_y₀.symm (complexToPlaneCLE.symm z)) := by
        simp [c_x₀, c_y₀]
      have hz_ty : complexToPlaneCLE.symm z ∈ c_y₀.target := by
        rwa [PunctureFilling.chartAt_incl_target] at hz_t
      have hlinv : ∀ w : Y, (hj_emb.toPartialHomeomorph).symm (PunctureFilling.incl φ w) = w :=
        fun w ↦ (hj_emb.toPartialHomeomorph).left_inv (mem_univ w)
      rw [Function.comp_apply, Function.comp_apply, hleft]
      change complexToPlaneCLE
        (c_y₀ ((hj_emb.toPartialHomeomorph).symm (c_x₀.symm (complexToPlaneCLE.symm z)))) = z
      rw [hsymm, hlinv, c_y₀.right_inv hz_ty, complexToPlaneCLE.apply_symm_apply]
    exact contDiffWithinAt_id.congr_of_eventuallyEq hev (by
      rw [Function.comp_apply, Function.comp_apply, hleft]
      change complexToPlaneCLE
        (c_y₀ ((hj_emb.toPartialHomeomorph).symm
          (c_x₀.symm (complexToPlaneCLE.symm (complexToPlaneCLE (c_x₀ (PunctureFilling.incl φ y₀))))))) =
        complexToPlaneCLE (c_x₀ (PunctureFilling.incl φ y₀))
      rw [complexToPlaneCLE.symm_apply_apply, c_x₀.left_inv (mem_chart_source ℂ _),
        hleft, ← hc])
  have _ := hφ_atlas
  exact pullback_compactSmoothSubsurface_of_openEmbedding hj_emb hj_inv_smooth S hS_sub

end PullbackIncl

section InwardBoundaryPush

/-- Localized `C^∞` inward-push diffeomorphism on `ℝ²`: given `c : EuclideanSpace ℝ (Fin 2)`
with `c 1 = 0` and `r > 0`, produces a `C^∞` homeomorphism `g : E2 ≃ₜ E2` with `C^∞` inverse
such that:
- `g = id` outside `Metric.ball c r`,
- `g` preserves the upper half-space `{v | 0 ≤ v 1}`,
- `c ∉ g '' {v | 0 ≤ v 1}`. -/
public theorem exists_inward_push_halfSpace (c : E2) (hc : c 1 = 0) {r : ℝ} (hr : 0 < r) :
    ∃ g : E2 ≃ₜ E2,
      ContDiff ℝ ∞ g ∧
      ContDiff ℝ ∞ g.symm ∧
      (∀ v : E2, r ≤ ‖v - c‖ → g v = v) ∧
      (∀ v : E2, 0 ≤ v 1 → 0 ≤ (g v) 1) ∧
      (∀ v : E2, 0 ≤ v 1 → g v ≠ c) := by
  let β : ContDiffBump c :=
    ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hβ_smooth : ContDiff ℝ ∞ (β : E2 → ℝ) := β.contDiff
  have hβ_fderiv_cont : Continuous (fun v : E2 ↦ ‖fderiv ℝ (β : E2 → ℝ) v‖) :=
    (hβ_smooth.continuous_fderiv (by simp)).norm
  have hK_compact : IsCompact (Metric.closedBall c (r / 2)) := isCompact_closedBall c (r / 2)
  have hK_ne : (Metric.closedBall c (r / 2)).Nonempty :=
    ⟨c, Metric.mem_closedBall_self (by positivity)⟩
  obtain ⟨v₀, _, hv₀_max⟩ := hK_compact.exists_isMaxOn hK_ne hβ_fderiv_cont.continuousOn
  let M : ℝ := ‖fderiv ℝ (β : E2 → ℝ) v₀‖
  have hM_nn : 0 ≤ M := norm_nonneg _
  have hβ_deriv_le : ∀ v : E2, ‖fderiv ℝ (β : E2 → ℝ) v‖ ≤ M := by
    intro v
    by_cases hv : v ∈ Metric.closedBall c (r / 2)
    · exact hv₀_max hv
    · have hzero : (β : E2 → ℝ) =ᶠ[𝓝 v] 0 := by
        have hopen : IsOpen (Metric.closedBall c (r / 2))ᶜ :=
          Metric.isClosed_closedBall.isOpen_compl
        filter_upwards [hopen.mem_nhds hv] with w hw
        apply β.zero_of_le_dist
        have := not_le.mp (show ¬ dist w c ≤ r / 2 from hw)
        exact this.le
      rw [hzero.fderiv_eq]
      simp [hM_nn]
  have hβ_lip : ∀ u v : E2, ‖(β : E2 → ℝ) u - (β : E2 → ℝ) v‖ ≤ M * ‖u - v‖ := by
    intro u v
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ ↦ hβ_smooth.differentiable (by simp) x)
      (fun x _ ↦ hβ_deriv_le x) convex_univ (mem_univ v) (mem_univ u)
  let ε : ℝ := min (r / 4) (1 / (2 * (M + 1)))
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hεM : ε * M ≤ 1 / 2 := by
    have h1 : ε ≤ 1 / (2 * (M + 1)) := min_le_right _ _
    have h2 : ε * (M + 1) ≤ 1 / 2 := by
      calc ε * (M + 1) ≤ (1 / (2 * (M + 1))) * (M + 1) :=
            mul_le_mul_of_nonneg_right h1 (by linarith)
        _ = 1 / 2 := by field_simp
    nlinarith
  let e1 : E2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have he1_norm : ‖e1‖ = 1 := by simp [e1]
  have he1_zero : e1 0 = 0 := by simp [e1]
  have he1_one : e1 1 = 1 := by simp [e1]
  let f : E2 → E2 := fun v ↦ v + (ε * β v) • e1
  have hf_smooth : ContDiff ℝ ∞ f :=
    contDiff_id.add ((contDiff_const.mul hβ_smooth).smul contDiff_const)
  have hf_coord0 : ∀ v : E2, (f v) 0 = v 0 := by
    intro v; simp [f, he1_zero]
  have hf_coord1 : ∀ v : E2, (f v) 1 = v 1 + ε * β v := by
    intro v; simp [f, he1_one]
  have hf_eq_id : ∀ v : E2, r / 2 ≤ ‖v - c‖ → f v = v := by
    intro v hv
    have hβ0 : β v = 0 := β.zero_of_le_dist (by rwa [dist_eq_norm])
    simp [f, hβ0]
  have hf_pres : ∀ v : E2, 0 ≤ v 1 → 0 ≤ (f v) 1 := by
    intro v hv
    rw [hf_coord1]
    exact add_nonneg hv (mul_nonneg hε_pos.le (β.nonneg))
  have hf_avoid : ∀ v : E2, 0 ≤ v 1 → f v ≠ c := by
    intro v hv heq
    have h0 : v 0 = c 0 := by
      have := congrArg (fun w : E2 ↦ w 0) heq
      rwa [hf_coord0] at this
    have h1 : v 1 + ε * β v = 0 := by
      have := congrArg (fun w : E2 ↦ w 1) heq
      rwa [hf_coord1, hc] at this
    have hβ_nn : 0 ≤ ε * β v := mul_nonneg hε_pos.le β.nonneg
    have hv1 : v 1 = 0 := by linarith
    have hβ0 : β v = 0 := by nlinarith
    have hvc : v = c := by
      ext i
      fin_cases i
      · exact h0
      · exact hv1.trans hc.symm
    rw [hvc, β.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))] at hβ0
    norm_num at hβ0
  have hf_inj : Injective f := by
    intro u v huv
    have h0 : u 0 = v 0 := by
      have := congrArg (fun w : E2 ↦ w 0) huv
      rwa [hf_coord0, hf_coord0] at this
    have h1 : u 1 - v 1 = -(ε * (β u - β v)) := by
      have := congrArg (fun w : E2 ↦ w 1) huv
      rw [hf_coord1, hf_coord1] at this
      linarith
    have hnorm_uv : ‖u - v‖ = |u 1 - v 1| := by
      rw [EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_two, h0, Real.sqrt_sq_eq_abs]
    have hbound : |u 1 - v 1| ≤ (1 / 2 : ℝ) * |u 1 - v 1| := by
      calc |u 1 - v 1| = |-(ε * (β u - β v))| := by rw [h1]
        _ = ε * |β u - β v| := by rw [abs_neg, abs_mul, abs_of_pos hε_pos]
        _ ≤ ε * (M * ‖u - v‖) := by
          gcongr
          simpa [Real.norm_eq_abs] using hβ_lip u v
        _ = (ε * M) * |u 1 - v 1| := by rw [hnorm_uv]; ring
        _ ≤ (1 / 2) * |u 1 - v 1| := mul_le_mul_of_nonneg_right hεM (abs_nonneg _)
    have h1_eq : u 1 = v 1 := sub_eq_zero.mp (abs_eq_zero.mp (by linarith [abs_nonneg (u 1 - v 1)]))
    ext i
    fin_cases i
    · exact h0
    · exact h1_eq
  have hf_surj : Surjective f := by
    intro w
    let e0 : E2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let γ : ℝ → E2 := fun y ↦ (w 0) • e0 + y • e1
    let h : ℝ → ℝ := fun y ↦ (f (γ y)) 1
    have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have hh_cont : Continuous h :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous.comp (hf_smooth.continuous.comp hγ_cont)
    let a : ℝ := min (w 1) (c 1 - r / 2) - 1
    let b : ℝ := max (w 1) (c 1 + r / 2) + 1
    have hab : a ≤ b := by
      have : min (w 1) (c 1 - r / 2) ≤ max (w 1) (c 1 + r / 2) :=
        (min_le_left _ _).trans (le_max_left _ _)
      linarith
    have hha : h a ≤ w 1 := by
      have hdist : r / 2 ≤ ‖γ a - c‖ := by
        have h1 : r / 2 ≤ |(γ a - c) 1| := by
          have : (γ a - c) 1 = a - c 1 := by simp [γ, e0, e1]
          rw [this, abs_of_neg (by linarith [min_le_right (w 1) (c 1 - r / 2)])]
          linarith [min_le_right (w 1) (c 1 - r / 2)]
        exact h1.trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (γ a - c) 1)
      change (f (γ a)) 1 ≤ w 1
      rw [hf_eq_id (γ a) hdist]
      simp [γ, e0, e1]
      linarith [min_le_left (w 1) (c 1 - r / 2)]
    have hhb : w 1 ≤ h b := by
      have hdist : r / 2 ≤ ‖γ b - c‖ := by
        have h1 : r / 2 ≤ |(γ b - c) 1| := by
          have : (γ b - c) 1 = b - c 1 := by simp [γ, e0, e1]
          rw [this, abs_of_pos (by linarith [le_max_right (w 1) (c 1 + r / 2)])]
          linarith [le_max_right (w 1) (c 1 + r / 2)]
        exact h1.trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (γ b - c) 1)
      change w 1 ≤ (f (γ b)) 1
      rw [hf_eq_id (γ b) hdist]
      simp [γ, e0, e1]
      linarith [le_max_left (w 1) (c 1 + r / 2)]
    obtain ⟨y, _, hy⟩ := intermediate_value_Icc hab hh_cont.continuousOn ⟨hha, hhb⟩
    refine ⟨γ y, ?_⟩
    ext i
    fin_cases i
    · simp [hf_coord0, γ, e0, e1]
    · exact hy
  -- 2-Lipschitz lower bound: `‖u - v‖ ≤ 2 * ‖f u - f v‖`.
  have hf_antilip : ∀ u v : E2, ‖u - v‖ ≤ 2 * ‖f u - f v‖ := by
    intro u v
    have hβ_uv : |β u - β v| ≤ M * ‖u - v‖ := by
      simpa [Real.norm_eq_abs] using hβ_lip u v
    have heq_vec : u - v = (f u - f v) - (ε * (β u - β v)) • e1 := by
      ext i
      change u i - v i = (u i + ε * β u * e1 i) - (v i + ε * β v * e1 i) - ε * (β u - β v) * e1 i
      ring
    have hstep : ‖u - v‖ ≤ ‖f u - f v‖ + (1 / 2) * ‖u - v‖ := by
      calc ‖u - v‖ = ‖(f u - f v) - (ε * (β u - β v)) • e1‖ := by rw [heq_vec]
        _ ≤ ‖f u - f v‖ + ‖(ε * (β u - β v)) • e1‖ := norm_sub_le _ _
        _ = ‖f u - f v‖ + ε * |β u - β v| := by
            rw [norm_smul, he1_norm, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hε_pos]
        _ ≤ ‖f u - f v‖ + ε * (M * ‖u - v‖) := by gcongr
        _ = ‖f u - f v‖ + (ε * M) * ‖u - v‖ := by ring
        _ ≤ ‖f u - f v‖ + (1 / 2) * ‖u - v‖ := by gcongr
    linarith
  let e : E2 ≃ E2 := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have he_symm_cont : Continuous e.symm := by
    refine (LipschitzWith.of_dist_le_mul (K := 2) fun w₁ w₂ ↦ ?_).continuous
    have := hf_antilip (e.symm w₁) (e.symm w₂)
    have hw₁ : f (e.symm w₁) = w₁ := e.apply_symm_apply w₁
    have hw₂ : f (e.symm w₂) = w₂ := e.apply_symm_apply w₂
    rw [hw₁, hw₂] at this
    simpa [dist_eq_norm] using this
  let g : E2 ≃ₜ E2 := ⟨e, hf_smooth.continuous, he_symm_cont⟩
  -- `g.symm` is `C^∞` via the inverse function theorem (`fderiv ℝ f v` is invertible everywhere).
  have hgsymm_smooth : ContDiff ℝ ∞ g.symm := by
    rw [contDiff_iff_contDiffAt]
    intro w
    let v : E2 := g.symm w
    have hfv : f v = w := g.apply_symm_apply w
    have hfd_inj : Injective (fderiv ℝ f v) := by
      intro u₁ u₂ hu
      have hd : fderiv ℝ f v (u₁ - u₂) = 0 := by rw [map_sub, hu, sub_self]
      have hfd_eq : fderiv ℝ f v =
          ContinuousLinearMap.id ℝ E2 +
            (ε • fderiv ℝ (β : E2 → ℝ) v).smulRight e1 := by
        have h1 : HasFDerivAt (fun x : E2 ↦ (ε * β x) • e1)
            ((ε • fderiv ℝ (β : E2 → ℝ) v).smulRight e1) v :=
          (((hβ_smooth.differentiable (by simp) v).hasFDerivAt.const_mul ε).smul_const e1)
        exact ((hasFDerivAt_id v).add h1).fderiv
      have heval : (u₁ - u₂) + (ε * fderiv ℝ (β : E2 → ℝ) v (u₁ - u₂)) • e1 = 0 := by
        simpa [hfd_eq] using hd
      have hstep : ‖u₁ - u₂‖ ≤ (1 / 2) * ‖u₁ - u₂‖ := by
        have hneg : u₁ - u₂ = -((ε * fderiv ℝ (β : E2 → ℝ) v (u₁ - u₂)) • e1) :=
          eq_neg_of_add_eq_zero_left heval
        calc ‖u₁ - u₂‖ = ‖(ε * fderiv ℝ (β : E2 → ℝ) v (u₁ - u₂)) • e1‖ := by
              conv_lhs => rw [hneg]
              exact norm_neg _
          _ = ε * |fderiv ℝ (β : E2 → ℝ) v (u₁ - u₂)| := by
              rw [norm_smul, he1_norm, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hε_pos]
          _ ≤ ε * (‖fderiv ℝ (β : E2 → ℝ) v‖ * ‖u₁ - u₂‖) := by
              gcongr; exact (fderiv ℝ (β : E2 → ℝ) v).le_opNorm (u₁ - u₂)
          _ ≤ ε * (M * ‖u₁ - u₂‖) := by gcongr; exact hβ_deriv_le v
          _ = (ε * M) * ‖u₁ - u₂‖ := by ring
          _ ≤ (1 / 2) * ‖u₁ - u₂‖ := mul_le_mul_of_nonneg_right hεM (norm_nonneg _)
      exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (u₁ - u₂)]))
    let L : E2 ≃L[ℝ] E2 :=
      LinearEquiv.toContinuousLinearEquiv
        (LinearEquiv.ofBijective (fderiv ℝ f v).toLinearMap
          ⟨hfd_inj, LinearMap.injective_iff_surjective.mp hfd_inj⟩)
    have hL_eq : (L : E2 →L[ℝ] E2) = fderiv ℝ f v := by
      ext u; rfl
    have hfd_at : HasFDerivAt f (L : E2 →L[ℝ] E2) v := by
      rw [hL_eq]
      exact (hf_smooth.differentiable (by simp) v).hasFDerivAt
    have hhas : HasStrictFDerivAt f (L : E2 →L[ℝ] E2) v :=
      hf_smooth.contDiffAt.hasStrictFDerivAt hfd_at (by simp)
    have hloc : ContDiffAt ℝ ∞ (hhas.localInverse f L v) w := by
      rw [← hfv]
      exact hf_smooth.contDiffAt.to_localInverse (f := f) (f' := L) hfd_at (by simp)
    refine hloc.congr_of_eventuallyEq ?_
    have hnhds : (hhas.toOpenPartialHomeomorph f).target ∈ 𝓝 w := by
      rw [← hfv]
      exact (hhas.toOpenPartialHomeomorph f).open_target.mem_nhds
        ((hhas.toOpenPartialHomeomorph f).map_source hhas.mem_toOpenPartialHomeomorph_source)
    filter_upwards [hnhds] with z hz
    have happ := (hhas.toOpenPartialHomeomorph f).right_inv hz
    have hfun : f ((hhas.localInverse f L v) z) = z := happ
    exact g.injective (by
      change f (g.symm z) = f ((hhas.localInverse f L v) z)
      exact (g.apply_symm_apply z).trans hfun.symm)
  exact ⟨g, hf_smooth, hgsymm_smooth, fun v hv ↦ hf_eq_id v (by linarith), hf_pres, hf_avoid⟩

end InwardBoundaryPush

section BoundaryPointRemoval

private noncomputable def swap01 : E2 ≃ₗᵢ[ℝ] E2 where
  toFun v := WithLp.toLp 2 (fun i : Fin 2 ↦ v (if i = 0 then 1 else 0))
  invFun v := WithLp.toLp 2 (fun i : Fin 2 ↦ v (if i = 0 then 1 else 0))
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' u v := by ext i; fin_cases i <;> rfl
  map_smul' a v := by ext i; fin_cases i <;> rfl
  norm_map' v := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [add_comm]

private theorem exists_inward_push_halfSpace0 (c : E2) (hc : c 0 = 0) {r : ℝ} (hr : 0 < r) :
    ∃ g : E2 ≃ₜ E2,
      ContDiff ℝ ∞ g ∧
      ContDiff ℝ ∞ g.symm ∧
      (∀ v : E2, r / 2 ≤ ‖v - c‖ → g v = v) ∧
      (∀ v : E2, 0 ≤ v 0 → 0 ≤ (g v) 0) ∧
      (∀ v : E2, 0 ≤ v 0 → g v ≠ c) := by
  have hc' : (swap01 c) 1 = 0 := hc
  obtain ⟨g₀, hg₀_s, hg₀_si, hg₀_id, hg₀_p, hg₀_a⟩ := exists_inward_push_halfSpace (c := swap01 c) hc' (half_pos hr)
  let g : E2 ≃ₜ E2 := (swap01.toHomeomorph.trans g₀).trans swap01.symm.toHomeomorph
  refine ⟨g, ?_, ?_, ?_, ?_, ?_⟩
  · exact swap01.symm.contDiff.comp (hg₀_s.comp swap01.contDiff)
  · exact swap01.symm.contDiff.comp (hg₀_si.comp swap01.contDiff)
  · intro v hv
    have hv' : r / 2 ≤ ‖swap01 v - swap01 c‖ := by
      rw [← map_sub, swap01.norm_map]; exact hv
    change swap01.symm (g₀ (swap01 v)) = v
    rw [hg₀_id (swap01 v) hv', swap01.symm_apply_apply]
  · intro v hv
    exact hg₀_p (swap01 v) hv
  · intro v hv heq
    apply hg₀_a (swap01 v) hv
    have := congrArg swap01 heq
    simpa [g] using this

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace Plane X]

/-- The ambient image in `X` of the manifold boundary of a `CompactSmoothSubsurface X ∞`. -/
public noncomputable def CompactSmoothSubsurface.ambientBoundary (S : CompactSmoothSubsurface X ∞) : Set X :=
  (Subtype.val : S.carrier → X) '' S.boundary

set_option maxHeartbeats 400000 in
/-- Given a compact smooth subsurface `S : CompactSmoothSubsurface X ∞`, a boundary point
`p ∈ S.ambientBoundary`, and a finite set `avoid : Finset X` with `p ∉ avoid`, push `S` strictly
inward inside a single boundary half-space chart centered at `p` to obtain `S₁` with:
- `S₁.carrier ⊆ S.carrier \ {p}`,
- `(avoid : Set X) ∩ S.carrier ⊆ S₁.carrier`,
- boundary and interior points of `avoid` preserved,
- and `S.twiceEulerDefect = S₁.twiceEulerDefect`. -/
public theorem exists_subsurface_avoiding_boundary_point
    (S : CompactSmoothSubsurface X ∞) {p : X}
    (hp : p ∈ S.ambientBoundary) (avoid : Finset X) (hp_avoid : p ∉ avoid) :
    ∃ S₁ : CompactSmoothSubsurface X ∞,
      S₁.carrier ⊆ S.carrier \ {p} ∧
      (∀ q ∈ avoid, q ∈ S.carrier → q ∈ S₁.carrier) ∧
      (∀ q ∈ avoid, q ∈ S.ambientBoundary → q ∈ S₁.ambientBoundary) ∧
      (∀ q ∈ avoid, q ∈ S.carrier \ S.ambientBoundary → q ∈ S₁.carrier \ S₁.ambientBoundary) ∧
      S.twiceEulerDefect = S₁.twiceEulerDefect := by
  let _ : ChartedSpace (EuclideanHalfSpace 2) S.carrier := S.atlas
  obtain ⟨ps, hps_bdry, rfl⟩ := hp
  let p : X := ps.val
  have hpS : p ∈ S.carrier := ps.property
  let φ := S.atlas.chartAt ps
  let ψ := extChartAt (𝓡∂ 2) ps
  let c : E2 := ψ ps
  have hrange_eq : range (𝓡∂ 2) = {v : E2 | 0 ≤ v 0} := by
    ext v
    constructor
    · rintro ⟨y, rfl⟩
      exact y.2
    · intro hv
      exact ⟨⟨v, hv⟩, rfl⟩
  have hc_bdry : c 0 = 0 := by
    have hfront : c ∈ frontier (range (𝓡∂ 2)) :=
      (ModelWithCorners.isBoundaryPoint_iff (I := 𝓡∂ 2) (x := ps)).mp hps_bdry
    rw [hrange_eq, frontier_eq_closure_inter_closure] at hfront
    obtain ⟨hv1, hv2⟩ := hfront
    have h1 : IsClosed {w : E2 | 0 ≤ w 0} :=
      isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous
    rw [h1.closure_eq] at hv1
    by_contra hne
    have hpos : 0 < c 0 := lt_of_le_of_ne hv1 (Ne.symm hne)
    have hopen : IsOpen {w : E2 | 0 < w 0} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous
    obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.mp hv2 _ hopen hpos
    exact hw2 (show 0 ≤ w 0 from le_of_lt hw1)
  have htarget_nhds : ψ.target ∈ 𝓝[range (𝓡∂ 2)] c := extChartAt_target_mem_nhdsWithin ps
  rw [Metric.mem_nhdsWithin_iff] at htarget_nhds
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := htarget_nhds
  classical
  let avoidPts : Finset E2 :=
    (avoid.filter fun q ↦ ∃ hq : q ∈ S.carrier, ⟨q, hq⟩ ∈ φ.source).image fun q ↦
      if h : ∃ hq : q ∈ S.carrier, ⟨q, hq⟩ ∈ φ.source then ψ ⟨q, h.choose⟩ else c
  have hc_not_avoid : c ∉ avoidPts := by
    intro hmem
    simp only [avoidPts, Finset.mem_image, Finset.mem_filter] at hmem
    obtain ⟨q, ⟨hq_av, hqS, hq_src⟩, hq_eq⟩ := hmem
    have hq_ex : ∃ hq : q ∈ S.carrier, ⟨q, hq⟩ ∈ φ.source := ⟨hqS, hq_src⟩
    rw [dite_eq_left hq_ex] at hq_eq
    have hq_inj : (⟨q, hqS⟩ : S.carrier) = ps :=
      ψ.injOn (by simpa [ψ, extChartAt] using hq_src) (mem_extChartAt_source ps) hq_eq
    have : q = p := congrArg Subtype.val hq_inj
    exact hp_avoid (by change p ∈ avoid; rwa [← this])
  have hex_r : ∃ r > 0, r < r₀ ∧ ∀ w ∈ avoidPts, r / 2 ≤ ‖w - c‖ := by
    by_cases hne : avoidPts.Nonempty
    · let dmin : ℝ := avoidPts.inf' hne fun w ↦ ‖w - c‖
      have hdmin_pos : 0 < dmin := by
        rw [Finset.lt_inf'_iff]
        intro w hw
        exact norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hc_not_avoid (h ▸ hw))
      refine ⟨min (r₀ / 2) dmin, by positivity, ?_, ?_⟩
      · exact (min_le_left _ _).trans_lt (by linarith)
      · intro w hw
        calc min (r₀ / 2) dmin / 2 ≤ dmin / 2 := by gcongr; exact min_le_right _ _
          _ ≤ dmin := by linarith
          _ ≤ ‖w - c‖ := Finset.inf'_le _ hw
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨r₀ / 2, by linarith, by linarith, fun w hw ↦ by simp [hne] at hw⟩
  obtain ⟨r, hr_pos, hr_lt, hr_avoid⟩ := hex_r
  obtain ⟨g, hg_smooth, _, hg_id, hg_pres, hg_avoid⟩ :=
    exists_inward_push_halfSpace0 c hc_bdry hr_pos
  have hg_ball : ∀ v : E2, ‖v - c‖ < r / 2 → ‖g v - c‖ < r / 2 := by
    intro v hv
    by_contra hge
    push Not at hge
    have heq : g (g v) = g v := hg_id (g v) hge
    have : g v = v := g.injective heq
    rw [this] at hge
    linarith
  have hr_range_sub : ∀ v ∈ range (𝓡∂ 2), ‖v - c‖ < r → v ∈ ψ.target := fun v hv hnorm ↦
    hr₀_sub ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hnorm.trans hr_lt, hv⟩
  have hψ_nonneg : ∀ x ∈ ψ.source, 0 ≤ (ψ x) 0 := fun x hx ↦ by
    have : ψ x ∈ range (𝓡∂ 2) := extChartAt_target_subset_range ps (ψ.map_source hx)
    rwa [hrange_eq] at this
  let hfun : S.carrier → S.carrier := fun x ↦
    if hx : x ∈ ψ.source ∧ ‖ψ x - c‖ < r / 2 then ψ.symm (g (ψ x)) else x
  have hhfun_eq_id : ∀ x : S.carrier, ¬ (x ∈ ψ.source ∧ ‖ψ x - c‖ < r / 2) → hfun x = x :=
    fun x hx ↦ dite_eq_right hx
  have hhfun_gx_mem : ∀ x : S.carrier, x ∈ ψ.source → ‖ψ x - c‖ < r / 2 → g (ψ x) ∈ ψ.target :=
    fun x hx1 hx2 ↦ hr_range_sub (g (ψ x))
      (hrange_eq.symm ▸ hg_pres (ψ x) (hψ_nonneg x hx1))
      ((hg_ball (ψ x) hx2).trans (by linarith))
  have hhfun_mem_range : ∀ x : S.carrier, hfun x ≠ ps := by
    intro x
    by_cases hx : x ∈ ψ.source ∧ ‖ψ x - c‖ < r / 2
    · simp only [hfun, dite_eq_left hx]
      intro heq
      have hgv_mem : g (ψ x) ∈ ψ.target := hhfun_gx_mem x hx.1 hx.2
      have : g (ψ x) = c := by
        calc g (ψ x) = ψ (ψ.symm (g (ψ x))) := (ψ.right_inv hgv_mem).symm
          _ = ψ ps := congrArg ψ heq
      exact hg_avoid (ψ x) (hψ_nonneg x hx.1) this
    · simp only [hfun, dite_eq_right hx]
      intro heq
      exact hx ⟨heq ▸ mem_extChartAt_source ps, by rw [heq]; simp [c, hr_pos]⟩
  have hhfun_avoid : ∀ q ∈ avoid, ∀ hq : q ∈ S.carrier, hfun ⟨q, hq⟩ = ⟨q, hq⟩ := by
    intro q hq_av hqS
    apply hhfun_eq_id
    rintro ⟨hq_src, hq_norm⟩
    have hq_chart : ⟨q, hqS⟩ ∈ φ.source := by simpa [ψ, extChartAt] using hq_src
    have hw_mem : ψ ⟨q, hqS⟩ ∈ avoidPts := by
      simp only [avoidPts, Finset.mem_image, Finset.mem_filter]
      refine ⟨q, ⟨hq_av, hqS, hq_chart⟩, ?_⟩
      rw [dite_eq_left ⟨hqS, hq_chart⟩]
    linarith [hr_avoid _ hw_mem]
  have hhfun_inj : Injective hfun := by
    intro x y hxy
    by_cases hx : x ∈ ψ.source ∧ ‖ψ x - c‖ < r / 2
    · by_cases hy : y ∈ ψ.source ∧ ‖ψ y - c‖ < r / 2
      · simp only [hfun, dite_eq_left hx, dite_eq_left hy] at hxy
        have hg_eq : g (ψ x) = g (ψ y) := by
          have := congrArg ψ hxy
          rwa [ψ.right_inv (hhfun_gx_mem x hx.1 hx.2),
               ψ.right_inv (hhfun_gx_mem y hy.1 hy.2)] at this
        exact ψ.injOn hx.1 hy.1 (g.injective hg_eq)
      · simp only [hfun, dite_eq_left hx, dite_eq_right hy] at hxy
        have hgx_mem := hhfun_gx_mem x hx.1 hx.2
        have hy_src : y ∈ ψ.source := hxy ▸ ψ.map_target hgx_mem
        have hψy : ψ y = g (ψ x) := by rw [← hxy, ψ.right_inv hgx_mem]
        exact (hy ⟨hy_src, by rw [hψy]; exact hg_ball (ψ x) hx.2⟩).elim
    · by_cases hy : y ∈ ψ.source ∧ ‖ψ y - c‖ < r / 2
      · simp only [hfun, dite_eq_right hx, dite_eq_left hy] at hxy
        have hgy_mem := hhfun_gx_mem y hy.1 hy.2
        have hx_src : x ∈ ψ.source := hxy.symm ▸ ψ.map_target hgy_mem
        have hψx : ψ x = g (ψ y) := by rw [hxy, ψ.right_inv hgy_mem]
        exact (hx ⟨hx_src, by rw [hψx]; exact hg_ball (ψ y) hy.2⟩).elim
      · simpa only [hfun, dite_eq_right hx, dite_eq_right hy] using hxy
  have hhfun_smooth : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ hfun := by
    intro x
    by_cases hx : x ∈ ψ.source ∧ ‖ψ x - c‖ < r
    · have hopen_ball : IsOpen (ψ.source ∩ ψ ⁻¹' Metric.ball c r) :=
        (continuousOn_extChartAt ps).isOpen_inter_preimage (isOpen_extChartAt_source ps) Metric.isOpen_ball
      have hx_open : x ∈ ψ.source ∩ ψ ⁻¹' Metric.ball c r :=
        ⟨hx.1, by simpa [Metric.mem_ball, dist_eq_norm] using hx.2⟩
      have hev : hfun =ᶠ[𝓝 x] fun z ↦ ψ.symm (g (ψ z)) := by
        filter_upwards [hopen_ball.mem_nhds hx_open] with z ⟨hz1, _⟩
        by_cases hlt : ‖ψ z - c‖ < r / 2
        · exact dite_eq_left ⟨hz1, hlt⟩
        · push Not at hlt
          change (if hx : z ∈ ψ.source ∧ ‖ψ z - c‖ < r / 2 then ψ.symm (g (ψ z)) else z) = ψ.symm (g (ψ z))
          rw [dite_eq_right (by rintro ⟨_, h⟩; linarith), hg_id (ψ z) hlt, ψ.left_inv hz1]
      have hgx_mem : g (ψ x) ∈ ψ.target :=
        hr_range_sub (g (ψ x)) (hrange_eq.symm ▸ hg_pres (ψ x) (hψ_nonneg x hx.1)) (by
          by_cases hlt : ‖ψ x - c‖ < r / 2
          · exact (hg_ball (ψ x) hlt).trans (by linarith)
          · push Not at hlt; rw [hg_id (ψ x) hlt]; exact hx.2)
      have : IsManifold (𝓡∂ 2) ∞ S.carrier := S.isManifold_carrier
      have hψ_smooth : ContMDiffWithinAt (𝓡∂ 2) 𝓘(ℝ, E2) ∞ ψ ψ.source x :=
        (contMDiffOn_extChartAt (I := 𝓡∂ 2) (x := ps) x
          (by simpa [ψ, extChartAt] using hx.1)).mono (by simp [ψ, extChartAt])
      have hψs_smooth : ContMDiffWithinAt 𝓘(ℝ, E2) (𝓡∂ 2) ∞ ψ.symm ψ.target (g (ψ x)) :=
        contMDiffOn_extChartAt_symm (I := 𝓡∂ 2) (x := ps) (g (ψ x)) hgx_mem
      have hmaps : MapsTo (fun z ↦ g (ψ z)) (ψ.source ∩ ψ ⁻¹' Metric.ball c r) ψ.target := by
        rintro z ⟨hz1, hz2⟩
        have hz_lt : ‖ψ z - c‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz2
        exact hr_range_sub (g (ψ z)) (hrange_eq.symm ▸ hg_pres (ψ z) (hψ_nonneg z hz1)) (by
          by_cases hlt : ‖ψ z - c‖ < r / 2
          · exact (hg_ball (ψ z) hlt).trans (by linarith)
          · push Not at hlt; rw [hg_id (ψ z) hlt]; exact hz_lt)
      have hgψ_smooth : ContMDiffWithinAt (𝓡∂ 2) 𝓘(ℝ, E2) ∞ (fun z ↦ g (ψ z))
          (ψ.source ∩ ψ ⁻¹' Metric.ball c r) x :=
        hg_smooth.contMDiff.contMDiffAt.comp_contMDiffWithinAt x (hψ_smooth.mono inter_subset_left)
      have hcompW : ContMDiffWithinAt (𝓡∂ 2) (𝓡∂ 2) ∞ (fun z ↦ ψ.symm (g (ψ z)))
          (ψ.source ∩ ψ ⁻¹' Metric.ball c r) x :=
        hψs_smooth.comp x hgψ_smooth hmaps
      have hcomp : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (fun z ↦ ψ.symm (g (ψ z))) x :=
        hcompW.contMDiffAt (hopen_ball.mem_nhds hx_open)
      exact hcomp.congr_of_eventuallyEq hev
    · have hclosed : IsClosed (ψ.source ∩ ψ ⁻¹' Metric.closedBall c (r / 2)) := by
        have hK : IsCompact (Metric.closedBall c (r / 2) ∩ range (𝓡∂ 2)) :=
          (isCompact_closedBall c (r / 2)).inter_right
            (by rw [hrange_eq]; exact isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous)
        have hK_sub : Metric.closedBall c (r / 2) ∩ range (𝓡∂ 2) ⊆ ψ.target := fun v ⟨hv1, hv2⟩ ↦
          hr_range_sub v hv2 (by
            have : ‖v - c‖ ≤ r / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hv1
            linarith)
        have hpre : ψ.source ∩ ψ ⁻¹' Metric.closedBall c (r / 2) =
            ψ.symm '' (Metric.closedBall c (r / 2) ∩ range (𝓡∂ 2)) := by
          ext z
          constructor
          · rintro ⟨hz1, hz2⟩
            refine ⟨ψ z, ⟨hz2, extChartAt_target_subset_range ps (ψ.map_source hz1)⟩,
              ψ.left_inv hz1⟩
          · rintro ⟨v, ⟨hv1, hv2⟩, rfl⟩
            have hvt : v ∈ ψ.target := hK_sub ⟨hv1, hv2⟩
            exact ⟨ψ.map_target hvt, by change ψ (ψ.symm v) ∈ Metric.closedBall c (r / 2); rw [ψ.right_inv hvt]; exact hv1⟩
        rw [hpre]
        exact (hK.image_of_continuousOn ((continuousOn_extChartAt_symm ps).mono hK_sub)).isClosed
      have hx_not : x ∉ ψ.source ∩ ψ ⁻¹' Metric.closedBall c (r / 2) := by
        rintro ⟨hx1, hx2⟩
        have : ‖ψ x - c‖ ≤ r / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx2
        exact hx ⟨hx1, by linarith⟩
      have hev : hfun =ᶠ[𝓝 x] id := by
        filter_upwards [hclosed.isOpen_compl.mem_nhds hx_not] with z hz
        apply hhfun_eq_id
        rintro ⟨hz1, hz2⟩
        exact hz ⟨hz1, by simpa [Metric.mem_closedBall, dist_eq_norm] using hz2.le⟩
      exact contMDiffAt_id.congr_of_eventuallyEq hev
  let emb : S.carrier → X := fun x ↦ (hfun x).val
  have hemb_inj : Injective emb := Subtype.val_injective.comp hhfun_inj
  have hemb_cont : Continuous emb := continuous_subtype_val.comp hhfun_smooth.continuous
  have _ : CompactSpace S.carrier := isCompact_iff_compactSpace.mp S.isCompact_carrier
  let K₁ : Set X := range emb
  have hK₁_compact : IsCompact K₁ := isCompact_range hemb_cont
  have hK₁_sub : K₁ ⊆ S.carrier \ {p} := by
    rintro _ ⟨x, rfl⟩
    exact ⟨(hfun x).property, fun heq ↦ hhfun_mem_range x (Subtype.ext heq)⟩
  let e_emb : IsClosedEmbedding emb := hemb_cont.isClosedEmbedding hemb_inj
  let e : K₁ ≃ₜ S.carrier :=
    (IsEmbedding.toHomeomorph e_emb.isEmbedding).symm
  let atlas₁ : ChartedSpace (EuclideanHalfSpace 2) K₁ :=
    chartedSpaceOfHomeomorph e S.atlas
  have hMan₁ : @IsManifold ℝ _ E2 _ _ (EuclideanHalfSpace 2) _ (𝓡∂ 2) ∞ K₁ _ atlas₁ :=
    isManifold_of_homeomorph (𝓡∂ 2) ∞ e S.atlas S.isManifold_carrier
  have hSmooth₁ :
      letI := atlas₁
      ContMDiff (𝓡∂ 2) IP ∞ (Subtype.val : K₁ → X) := by
    let _ : ChartedSpace (EuclideanHalfSpace 2) K₁ := atlas₁
    intro y
    have h1 : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (e : K₁ → S.carrier) y := by
      rw [contMDiffAt_iff]
      refine ⟨e.continuous.continuousAt, ?_⟩
      have heq : EqOn (extChartAt (𝓡∂ 2) (e y) ∘ e ∘ (extChartAt (𝓡∂ 2) y).symm) id
          (extChartAt (𝓡∂ 2) y).target := by
        intro z hz
        have hzr : z ∈ range (𝓡∂ 2) := by
          simpa [extChartAt, OpenPartialHomeomorph.extend_target] using hz.1
        have hzt : (𝓡∂ 2).symm z ∈ (S.atlas.chartAt (e y)).target := by
          have hz' : z ∈ ((chartAt (EuclideanHalfSpace 2) y).extend (𝓡∂ 2)).target := hz
          rw [OpenPartialHomeomorph.extend_target] at hz'
          have h1 : (𝓡∂ 2).symm z ∈ (e.toOpenPartialHomeomorph.trans (S.atlas.chartAt (e y))).target := hz'.1
          simpa [OpenPartialHomeomorph.trans_target] using h1
        change (𝓡∂ 2) ((S.atlas.chartAt (e y))
          (e (e.symm ((S.atlas.chartAt (e y)).symm ((𝓡∂ 2).symm z))))) = z
        rw [e.apply_symm_apply, (S.atlas.chartAt (e y)).right_inv hzt, (𝓡∂ 2).right_inv hzr]
      have hnhds : (extChartAt (𝓡∂ 2) y).target ∈ 𝓝[range (𝓡∂ 2)] (extChartAt (𝓡∂ 2) y y) :=
        extChartAt_target_mem_nhdsWithin y
      exact contDiffWithinAt_id.congr_of_eventuallyEq
        (Eventually.mono hnhds fun z hz ↦ heq hz)
        (heq (mem_extChartAt_target y))
    have hcomp := (S.smooth_inclusion (hfun (e y))).comp y ((hhfun_smooth (e y)).comp y h1)
    refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
    have hz : e.symm (e z) = z := e.symm_apply_apply z
    change z.val = (hfun (e z)).val
    exact (congrArg Subtype.val hz).symm
  have hLC₁ :
      letI := atlas₁
      LocallyConnectedSpace ((𝓡∂ 2).boundary K₁) := by
    let _ := atlas₁
    let hb := boundaryHomeomorph_of_homeomorph e S.atlas
    have : LocallyConnectedSpace ((𝓡∂ 2).boundary S.carrier) := S.locallyConnected_boundary
    exact Topology.IsOpenEmbedding.locallyConnectedSpace (f := hb) hb.isOpenEmbedding
  let S₁ : CompactSmoothSubsurface X ∞ := ⟨K₁, hK₁_compact, atlas₁, hMan₁, hSmooth₁, hLC₁⟩
  refine ⟨S₁, hK₁_sub, ?_, ?_, ?_, ?_⟩
  · intro q hq_av hqS
    exact ⟨⟨q, hqS⟩, congrArg Subtype.val (hhfun_avoid q hq_av hqS)⟩
  · intro q hq_av hq_bdry
    obtain ⟨qs, hqs_b, rfl⟩ := hq_bdry
    have hqK₁ : qs.val ∈ K₁ := ⟨qs, congrArg Subtype.val (hhfun_avoid qs.val hq_av qs.property)⟩
    refine ⟨⟨qs.val, hqK₁⟩, ?_, rfl⟩
    have he_eq : e ⟨qs.val, hqK₁⟩ = qs := by
      apply e.symm.injective
      rw [e.symm_apply_apply]
      apply Subtype.ext
      exact (congrArg Subtype.val (hhfun_avoid qs.val hq_av qs.property)).symm
    exact (mem_boundary_chartedSpaceOfHomeomorph e S.atlas ⟨qs.val, hqK₁⟩).mpr (by
      rw [he_eq]; exact hqs_b)
  · intro q hq_av ⟨hqS, hq_nb⟩
    have hqK₁ : q ∈ K₁ := ⟨⟨q, hqS⟩, congrArg Subtype.val (hhfun_avoid q hq_av hqS)⟩
    refine ⟨hqK₁, ?_⟩
    rintro ⟨qs₁, hqs₁_b, hqs₁_eq⟩
    have he_eq : e qs₁ = ⟨q, hqS⟩ := by
      apply e.symm.injective
      rw [e.symm_apply_apply]
      apply Subtype.ext
      exact hqs₁_eq.trans (congrArg Subtype.val (hhfun_avoid q hq_av hqS)).symm
    have hmem : e qs₁ ∈ (letI := S.atlas; (𝓡∂ 2).boundary S.carrier) :=
      (mem_boundary_chartedSpaceOfHomeomorph e S.atlas qs₁).mp hqs₁_b
    rw [he_eq] at hmem
    exact hq_nb ⟨⟨q, hqS⟩, hmem, rfl⟩
  · exact twiceEulerDefect_eq_of_homeomorph S S₁ e.symm
      (boundaryHomeomorph_of_homeomorph e S.atlas).symm

/-- Push all points of a finite set `F` lying in `S.ambientBoundary` strictly inward
simultaneously, producing a compact smooth subsurface `S₁` avoiding `F`, preserving interior
points of `avoid`, and with identical `twiceEulerDefect`. -/
public theorem exists_subsurface_avoiding_boundary_finset
    (S : CompactSmoothSubsurface X ∞) (F avoid : Finset X)
    (hF_bdry : ∀ p ∈ F, p ∈ S.carrier → p ∈ S.ambientBoundary)
    (hdisj : Disjoint F avoid) :
    ∃ S₁ : CompactSmoothSubsurface X ∞,
      S₁.carrier ⊆ S.carrier \ (F : Set X) ∧
      (∀ q ∈ avoid, q ∈ S.carrier \ S.ambientBoundary → q ∈ S₁.carrier \ S₁.ambientBoundary) ∧
      S.twiceEulerDefect = S₁.twiceEulerDefect := by
  classical
  have hgen : ∀ (G : Finset X), (∀ p ∈ G, p ∈ S.carrier → p ∈ S.ambientBoundary) →
      ∀ (av : Finset X), Disjoint G av →
      ∃ S₁ : CompactSmoothSubsurface X ∞,
        S₁.carrier ⊆ S.carrier \ (G : Set X) ∧
        (∀ q ∈ av, q ∈ S.carrier → q ∈ S₁.carrier) ∧
        (∀ q ∈ av, q ∈ S.ambientBoundary → q ∈ S₁.ambientBoundary) ∧
        (∀ q ∈ av, q ∈ S.carrier \ S.ambientBoundary → q ∈ S₁.carrier \ S₁.ambientBoundary) ∧
        S.twiceEulerDefect = S₁.twiceEulerDefect := by
    intro G
    induction G using Finset.induction_on with
    | empty =>
      intro _ av _
      exact ⟨S, by simp, fun _ _ h ↦ h, fun _ _ h ↦ h, fun _ _ h ↦ h, rfl⟩
    | @insert p G hpG ih =>
      intro hbdry av hdisj
      have hdisjG : Disjoint G (insert p av) := by
        rw [Finset.disjoint_insert_right]
        exact ⟨hpG, (Finset.disjoint_insert_left.mp hdisj).2⟩
      obtain ⟨S₀, hS₀_sub, hS₀_av, hS₀_av_b, hS₀_av_i, hS₀_def⟩ :=
        ih (fun q hq ↦ hbdry q (Finset.mem_insert_of_mem hq)) (insert p av) hdisjG
      by_cases hpS₀ : p ∈ S₀.carrier
      · have hpS : p ∈ S.carrier := (hS₀_sub hpS₀).1
        have hp_bdry_S : p ∈ S.ambientBoundary := hbdry p (Finset.mem_insert_self p G) hpS
        have hp_bdry_S₀ : p ∈ S₀.ambientBoundary := hS₀_av_b p (Finset.mem_insert_self p av) hp_bdry_S
        have hp_not_av : p ∉ av := (Finset.disjoint_insert_left.mp hdisj).1
        obtain ⟨S₁, hS₁_sub, hS₁_av, hS₁_av_b, hS₁_av_i, hS₁_def⟩ :=
          exists_subsurface_avoiding_boundary_point S₀ hp_bdry_S₀ av hp_not_av
        refine ⟨S₁, ?_, ?_, ?_, ?_, hS₀_def.trans hS₁_def⟩
        · intro x hx
          obtain ⟨hxS₀, hxp⟩ := hS₁_sub hx
          obtain ⟨hxS, hxG⟩ := hS₀_sub hxS₀
          refine ⟨hxS, ?_⟩
          intro hmem
          simp only [Finset.mem_coe, Finset.mem_insert] at hmem
          exact hmem.elim hxp hxG
        · intro q hq hqS
          exact hS₁_av q hq (hS₀_av q (Finset.mem_insert_of_mem hq) hqS)
        · intro q hq hqb
          exact hS₁_av_b q hq (hS₀_av_b q (Finset.mem_insert_of_mem hq) hqb)
        · intro q hq hqi
          exact hS₁_av_i q hq (hS₀_av_i q (Finset.mem_insert_of_mem hq) hqi)
      · refine ⟨S₀, ?_, ?_, ?_, ?_, hS₀_def⟩
        · intro x hx
          obtain ⟨hxS, hxG⟩ := hS₀_sub hx
          refine ⟨hxS, ?_⟩
          intro hmem
          simp only [Finset.mem_coe, Finset.mem_insert] at hmem
          rcases hmem with rfl | hmem
          · exact hpS₀ hx
          · exact hxG hmem
        · intro q hq hqS
          exact hS₀_av q (Finset.mem_insert_of_mem hq) hqS
        · intro q hq hqb
          exact hS₀_av_b q (Finset.mem_insert_of_mem hq) hqb
        · intro q hq hqi
          exact hS₀_av_i q (Finset.mem_insert_of_mem hq) hqi
  obtain ⟨S₁, hsub, _, _, havi, hdef⟩ := hgen F hF_bdry avoid hdisj
  exact ⟨S₁, hsub, havi, hdef⟩

end BoundaryPointRemoval

section PunctureRemovalReduction

/-- **Puncture-removal genus bound reduced purely to interior-point excision**:
All boundary puncture points are removed unconditionally via `exists_subsurface_avoiding_boundary_finset`,
and the resulting puncture-free subsurface is pulled back along `PunctureFilling.incl φ`
unconditionally via `pullback_compactSmoothSubsurface_incl`. -/
public theorem materialTwiceCappedGenus_punctureFilling_le_of_interior_excision.{u}
    {Y ι : Type u} [TopologicalSpace Y] [T2Space Y] [Nonempty Y] [ChartedSpace ℂ Y] [IsManifold IC ∞ Y]
    {φ : ι → 𝔻* → Y} (hφ_emb : ∀ i, IsOpenEmbedding (φ i))
    (hφ_atlas : ∀ i, PunctureFilling.puncturedDiscChart (hφ_emb i) ∈
      IsManifold.maximalAtlas IC ∞ Y)
    [T2Space (PunctureFilling φ)]
    {G : ℕ}
    (hY_genus :
      letI : ChartedSpace Plane Y := chartedSpacePlaneOfComplex Y
      materialTwiceCappedGenus ∞ (univ : Set Y) ≤ (G : ℕ∞))
    (hInteriorExcise :
      letI : ChartedSpace Plane (PunctureFilling φ) :=
        @chartedSpacePlaneOfComplex (PunctureFilling φ) _ (PunctureFilling.chartedSpace hφ_emb)
      letI := Classical.decEq (PunctureFilling φ)
      ∀ (S : CompactSmoothSubsurface (PunctureFilling φ) ∞) (F_int : Finset ι),
        (∀ i ∈ F_int, PunctureFilling.center φ i ∈ S.carrier \ S.ambientBoundary) →
        ∃ S₀ : CompactSmoothSubsurface (PunctureFilling φ) ∞,
          S₀.carrier ⊆ S.carrier \ (F_int.image (PunctureFilling.center φ) : Set (PunctureFilling φ)) ∧
          S.twiceEulerDefect ≤ S₀.twiceEulerDefect) :
    letI : ChartedSpace Plane (PunctureFilling φ) :=
      @chartedSpacePlaneOfComplex (PunctureFilling φ) _ (PunctureFilling.chartedSpace hφ_emb)
    materialTwiceCappedGenus ∞ (univ : Set (PunctureFilling φ)) ≤ (G : ℕ∞) := by
  classical
  let _ : ChartedSpace ℂ (PunctureFilling φ) := PunctureFilling.chartedSpace hφ_emb
  let _ : ChartedSpace Plane (PunctureFilling φ) := chartedSpacePlaneOfComplex (PunctureFilling φ)
  let _ : ChartedSpace Plane Y := chartedSpacePlaneOfComplex Y
  refine materialTwiceCappedGenus_punctureFilling_le_of_defect_le_excision hφ_emb hY_genus ?_
  intro S F hF_iff
  let F_bdry_pts : Finset (PunctureFilling φ) :=
    (F.filter fun i ↦ PunctureFilling.center φ i ∈ S.ambientBoundary).image (PunctureFilling.center φ)
  let F_int : Finset ι := F.filter fun i ↦ PunctureFilling.center φ i ∈ S.carrier \ S.ambientBoundary
  let F_int_pts : Finset (PunctureFilling φ) := F_int.image (PunctureFilling.center φ)
  have hbdry_all : ∀ p ∈ F_bdry_pts, p ∈ S.carrier → p ∈ S.ambientBoundary := by
    intro p hp _
    simp only [F_bdry_pts, Finset.mem_image, Finset.mem_filter] at hp
    obtain ⟨i, ⟨_, hib⟩, rfl⟩ := hp
    exact hib
  have hdisj : Disjoint F_bdry_pts F_int_pts := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [F_bdry_pts, Finset.mem_image, Finset.mem_filter] at hp1
    simp only [F_int_pts, F_int, Finset.mem_image, Finset.mem_filter] at hp2
    obtain ⟨i, ⟨_, hib⟩, rfl⟩ := hp1
    obtain ⟨j, ⟨_, _, hjnb⟩, hjeq⟩ := hp2
    exact hjnb (hjeq ▸ hib)
  obtain ⟨S₀, hS₀_sub, hS₀_int, hS₀_def⟩ :=
    exists_subsurface_avoiding_boundary_finset S F_bdry_pts F_int_pts hbdry_all hdisj
  have hF_int_S₀ : ∀ i ∈ F_int, PunctureFilling.center φ i ∈ S₀.carrier \ S₀.ambientBoundary := by
    intro i hi
    exact hS₀_int (PunctureFilling.center φ i) (Finset.mem_image_of_mem _ hi)
      (Finset.mem_filter.mp hi).2
  obtain ⟨S₁, hS₁_sub, hS₁_def⟩ := hInteriorExcise S₀ F_int hF_int_S₀
  have havoid : ∀ i : ι, PunctureFilling.center φ i ∉ S₁.carrier := by
    intro i hiS₁
    have hiS₀ : PunctureFilling.center φ i ∈ S₀.carrier := (hS₁_sub hiS₁).1
    have hiS : PunctureFilling.center φ i ∈ S.carrier := (hS₀_sub hiS₀).1
    have hiF : i ∈ F := (hF_iff i).mp hiS
    have hnot_bdry : PunctureFilling.center φ i ∉ S.ambientBoundary := fun hib ↦
      (hS₀_sub hiS₀).2 (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hiF, hib⟩)))
    have hi_int : i ∈ F_int := Finset.mem_filter.mpr ⟨hiF, hiS, hnot_bdry⟩
    exact (hS₁_sub hiS₁).2 (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hi_int))
  obtain ⟨S', _, hS'_def⟩ := pullback_compactSmoothSubsurface_incl hφ_emb hφ_atlas S₁ havoid
  exact ⟨S', hS₀_def.le.trans (hS₁_def.trans hS'_def.le)⟩

end PunctureRemovalReduction

end LeanGeometry.Ilmanen1995
