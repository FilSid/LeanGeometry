module

public import LeanGeometry.Ilmanen1995.RegularCut
public import LeanGeometry.Ilmanen1995.SliceLength
public import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # The boundary curves of a regular cut

Fixing the first coordinate in a regular product chart gives genuine
one-dimensional charts on the level set, with the inherited topology.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function Metric Set MeasureTheory
open scoped ContDiff Manifold Topology ENNReal

local notation "Plane" => ℝ × ℝ

/-- The transverse coordinate of a product chart restricts to a chart of the
regular fiber; its inverse is the actual material parametrization on that
fiber. -/
public theorem exists_regular_level_chart_of_product_chart
    {X : Type*} [TopologicalSpace X] {u : Set X} {f : X → ℝ} {r : ℝ}
    {e : OpenPartialHomeomorph X Plane} (heu : e.source ⊆ u)
    (he : ∀ p ∈ e.source, (e p).1 = f p)
    (x : {p ∈ u | f p = r}) (hx : x.val ∈ e.source) :
    ∃ c : OpenPartialHomeomorph {p ∈ u | f p = r} ℝ,
      x ∈ c.source ∧ c.source = Subtype.val ⁻¹' e.source ∧
      c.target = {s | (r, s) ∈ e.target} ∧
      (∀ p ∈ c.source, c p = (e p.val).2) ∧
      ∀ s ∈ c.target, (c.symm s).val = e.symm (r, s) := by
  classical
  let P := {p ∈ u | f p = r}
  let S : Set P := Subtype.val ⁻¹' e.source
  let T : Set ℝ := {s | (r, s) ∈ e.target}
  have hPair : Continuous (fun s : ℝ ↦ (r, s)) := continuous_const.prodMk continuous_id
  have hP (s : ℝ) (hs : s ∈ T) : e.symm (r, s) ∈ P := by
    have hp : e.symm (r, s) ∈ e.source := e.map_target hs
    refine ⟨heu hp, ?_⟩
    rw [← he _ hp, e.right_inv hs]
  let g (s : ℝ) : P := if hs : s ∈ T then ⟨e.symm (r, s), hP s hs⟩ else x
  have hg (s : ℝ) (hs : s ∈ T) : (g s).val = e.symm (r, s) := by
    simp only [g, dite_eq_left hs]
  have hFirst (p : P) (hp : p ∈ S) : (e p.val).1 = r :=
    (he _ hp).trans p.property.2
  have hPoint (p : P) (hp : p ∈ S) : (r, (e p.val).2) = e p.val :=
    Prod.ext (hFirst p hp).symm rfl
  have hF (p : P) (hp : p ∈ S) : (e p.val).2 ∈ T := hPoint p hp ▸ e.map_source hp
  have hG (s : ℝ) (hs : s ∈ T) : g s ∈ S := by
    change (g s).val ∈ e.source
    rw [hg s hs]
    exact e.map_target hs
  let c : OpenPartialHomeomorph P ℝ := {
    toFun := fun p ↦ (e p.val).2
    invFun := g
    source := S
    target := T
    map_source' := hF
    map_target' := hG
    left_inv' := by
      intro p hp
      apply Subtype.ext
      rw [hg _ (hF p hp), hPoint p hp, e.left_inv hp]
    right_inv' := by
      intro s hs
      rw [hg s hs, e.right_inv hs]
    open_source := e.open_source.preimage continuous_subtype_val
    open_target := e.open_target.preimage hPair
    continuousOn_toFun :=
      continuous_snd.comp_continuousOn <|
        e.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hp ↦ hp)
    continuousOn_invFun := Topology.IsInducing.subtypeVal.continuousOn_iff.mpr <|
      (e.symm.continuousOn.comp hPair.continuousOn (fun _ hs ↦ hs)).congr hg
    }
  exact ⟨c, hx, rfl, rfl, fun _ _ ↦ rfl, hg⟩

private structure SmoothLevelChart {n : WithTop ℕ∞} {X : Type*} [TopologicalSpace X]
    [ChartedSpace Plane X] {P : Set X} (r : ℝ) (c : OpenPartialHomeomorph P ℝ) where
  ambient : OpenPartialHomeomorph X Plane
  source_eq : c.source = Subtype.val ⁻¹' ambient.source
  target_eq : c.target = {s | (r, s) ∈ ambient.target}
  forward (p : P) (hp : p ∈ c.source) : c p = (ambient p.val).2
  inverse (s : ℝ) (hs : s ∈ c.target) : (c.symm s).val = ambient.symm (r, s)
  smoothForward : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) n ambient ambient.source
  smoothInverse : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) n ambient.symm ambient.target

private theorem SmoothLevelChart.contDiffOn_transition {n : WithTop ℕ∞}
    {X : Type*} [TopologicalSpace X] [ChartedSpace Plane X] {P : Set X} {r : ℝ}
    {c₁ c₂ : OpenPartialHomeomorph P ℝ}
    (h₁ : SmoothLevelChart (n := n) r c₁) (h₂ : SmoothLevelChart (n := n) r c₂) :
    ContDiffOn ℝ n (c₁.symm.trans c₂) (c₁.symm.trans c₂).source := by
  let D := (c₁.symm.trans c₂).source
  have htarget (s : ℝ) (hs : s ∈ D) : s ∈ c₁.target := hs.1
  have hsource (s : ℝ) (hs : s ∈ D) : c₁.symm s ∈ c₂.source := hs.2
  have h₁domain : MapsTo (fun s : ℝ ↦ (r, s)) D h₁.ambient.target := by
    intro s hs
    have ht := htarget s hs
    rw [h₁.target_eq] at ht
    exact ht
  have h₂domain : MapsTo (h₁.ambient.symm ∘ fun s : ℝ ↦ (r, s)) D h₂.ambient.source := by
    intro s hs
    have h := hsource s hs
    rw [h₂.source_eq] at h
    change (c₁.symm s).val ∈ h₂.ambient.source at h
    rwa [h₁.inverse s (htarget s hs)] at h
  have hPair : ContDiff ℝ n (fun s : ℝ ↦ (r, s)) := contDiff_const.prodMk contDiff_id
  have hG := (h₂.smoothForward.comp (h₁.smoothInverse.comp
      hPair.contDiffOn.contMDiffOn h₁domain) h₂domain).contDiffOn
  refine (contDiff_snd.comp_contDiffOn hG).congr ?_
  intro s hs
  change c₂ (c₁.symm s) = (h₂.ambient (h₁.ambient.symm (r, s))).2
  rw [h₂.forward _ (hsource s hs), h₁.inverse _ (htarget s hs)]

/-- A regular level of a smooth scalar function on a surface is a
one-dimensional manifold. Its inclusion into the material surface is smooth,
and the charts have exactly the inverse parametrizations of the ambient
regular product charts with the first coordinate fixed. -/
public theorem exists_isManifold_regular_level {n : WithTop ℕ∞} (hn : n ≠ 0)
    {X : Type*} [TopologicalSpace X] [ChartedSpace Plane X] [IsManifold 𝓘(ℝ, Plane) n X]
    {u : Set X} (hu : IsOpen u) {f : X → ℝ}
    (hf : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) n f u) {r : ℝ}
    (hreg : ∀ x ∈ u, f x = r → mvfderiv 𝓘(ℝ, Plane) f x ≠ 0) :
    ∃ A : ChartedSpace ℝ {p ∈ u | f p = r},
      letI := A
      IsManifold 𝓘(ℝ, ℝ) n {p ∈ u | f p = r} ∧
        ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) n (Subtype.val : {p ∈ u | f p = r} → X) ∧
        ∀ c ∈ A.atlas, ∃ e : OpenPartialHomeomorph X Plane,
          c.source = Subtype.val ⁻¹' e.source ∧ c.target = {s | (r, s) ∈ e.target} ∧
          ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) n e e.source ∧
          ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) n e.symm e.target ∧
          (∀ p ∈ e.source, (e p).1 = f p) ∧
          (∀ p ∈ c.source, c p = (e p.val).2) ∧
          ∀ s ∈ c.target, (c.symm s).val = e.symm (r, s) := by
  classical
  let P := {p ∈ u | f p = r}
  have hexists (x : P) : ∃ (c : OpenPartialHomeomorph P ℝ) (h : SmoothLevelChart (n := n) r c),
      x ∈ c.source ∧ ∀ p ∈ h.ambient.source, (h.ambient p).1 = f p := by
    obtain ⟨e, hxe, heu, hf₁, hf₂, he⟩ := exists_manifold_regular_product_chart
      hn hu hf x.property.1 (hreg x.val x.property.1 x.property.2)
    obtain ⟨c, hxc, hc₁, hc₂, hc₃, hc₄⟩ := exists_regular_level_chart_of_product_chart heu he x hxe
    exact ⟨c, ⟨e, hc₁, hc₂, hc₃, hc₄, hf₁, hf₂⟩, hxc, he⟩
  choose c d hc hfirst using hexists
  let A : ChartedSpace ℝ P :=
    { atlas := range c
      chartAt := c
      mem_chart_source := hc
      chart_mem_atlas := fun x ↦ mem_range_self x }
  let _ := A
  refine ⟨A, ?_, ?_, ?_⟩
  · apply isManifold_of_contDiffOn
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    simpa using (d x).contDiffOn_transition (d y)
  · intro p
    let h := d p
    have hx := hc p
    have hp := (c p).map_source hx
    have htar : (r, c p p) ∈ h.ambient.target := by
      rwa [h.target_eq] at hp
    have heq : (Subtype.val : P → X) =ᶠ[𝓝 p]
        (fun q : P ↦ h.ambient.symm (r, extChartAt 𝓘(ℝ, ℝ) p q)) := by
      filter_upwards [(c p).open_source.mem_nhds hx] with q hq
      change q.val = h.ambient.symm (r, c p q)
      rw [← h.inverse _ ((c p).map_source hq), (c p).left_inv hq]
    have hchart : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) n (extChartAt 𝓘(ℝ, ℝ) p) p :=
      contMDiffAt_extChartAt
    have hpair : ContDiff ℝ n (fun s : ℝ ↦ (r, s)) := contDiff_const.prodMk contDiff_id
    have hinv := (h.smoothInverse _ htar).contMDiffAt (h.ambient.open_target.mem_nhds htar)
    exact (hinv.comp p (hpair.contMDiff.contMDiffAt.comp p hchart)).congr_of_eventuallyEq heq
  · rintro _ ⟨x, rfl⟩
    exact ⟨(d x).ambient, (d x).source_eq, (d x).target_eq, (d x).smoothForward,
      (d x).smoothInverse, hfirst x, (d x).forward, (d x).inverse⟩

/-- Inside the domain of a proper map to an open ball, the material level at a
strictly smaller positive regular radius is a compact one-dimensional
manifold with smooth inclusion. There are finitely many connected components;
each component is compact, open in the level, and connected. -/
public theorem exists_isManifold_compact_regular_radius_level {n : WithTop ℕ∞} (hn : n ≠ 0)
    {X E : Type*} [TopologicalSpace X] [ChartedSpace Plane X] [IsManifold 𝓘(ℝ, Plane) n X]
    [PseudoMetricSpace E] [ProperSpace E] {x : E} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {F : X → ball x R} (hF : IsProperMap F)
    (hρ : ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) n (fun p ↦ dist (F p : E) x ^ 2))
    (hreg : ∀ p : X, dist (F p : E) x = r →
      mvfderiv 𝓘(ℝ, Plane) (fun q ↦ dist (F q : E) x ^ 2) p ≠ 0) :
    let P : Set X := (fun p ↦ (F p : E)) ⁻¹' sphere x r
    IsCompact P ∧ ∃ A : ChartedSpace ℝ P,
      letI := A
      IsManifold 𝓘(ℝ, ℝ) n P ∧ ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) n (Subtype.val : P → X) ∧
        Finite (ConnectedComponents P) ∧
        ∀ p : P, IsCompact (connectedComponent p) ∧ IsOpen (connectedComponent p) ∧
          IsConnected (connectedComponent p) := by
  dsimp only
  have hK : IsCompact ((fun p ↦ (F p : E)) ⁻¹' sphere x r) := by
    change IsCompact (F ⁻¹' (((↑) : ball x R → E) ⁻¹' sphere x r))
    apply hF.isCompact_preimage
    exact Topology.IsInducing.subtypeVal.isCompact_preimage' (isCompact_sphere x r)
      (sphere_subset_closedBall.trans ((closedBall_subset_ball hrR).trans_eq Subtype.range_coe.symm))
  refine ⟨hK, ?_⟩
  let ρ (p : X) := dist (F p : E) x ^ 2
  have hEq (p : X) : ρ p = r ^ 2 ↔ dist (F p : E) x = r :=
    sq_eq_sq₀ dist_nonneg hr.le
  have hP : {p ∈ (univ : Set X) | ρ p = r ^ 2} =
      (fun p ↦ (F p : E)) ⁻¹' sphere x r := by
    ext p
    change (p ∈ univ ∧ ρ p = r ^ 2) ↔ dist (F p : E) x = r
    rw [and_iff_right (mem_univ p), hEq]
  rw [← hP] at hK ⊢
  obtain ⟨A, hAM, hAI, _⟩ := exists_isManifold_regular_level hn isOpen_univ
    (hρ.contMDiffOn (s := univ)) (fun p _ hp ↦ hreg p ((hEq p).mp hp))
  let _ := A
  have : CompactSpace {p ∈ (univ : Set X) | ρ p = r ^ 2} := isCompact_iff_compactSpace.mp hK
  have : LocallyConnectedSpace {p ∈ (univ : Set X) | ρ p = r ^ 2} :=
    ChartedSpace.locallyConnectedSpace ℝ _
  exact ⟨A, hAM, hAI, inferInstance, fun _ ↦
    ⟨isClosed_connectedComponent.isCompact, isOpen_connectedComponent, isConnected_connectedComponent⟩⟩

/-- The actual boundary of a half-space cut whose boundary is the regular
radius is homeomorphic to the material level, by forgetting the intermediate
closed-ball subtype. -/
@[expose] public def regularRadiusBoundaryHomeomorph
    {X E : Type*} [TopologicalSpace X] [PseudoMetricSpace E] {x : E} {r R : ℝ}
    {F : X → ball x R}
    [ChartedSpace (EuclideanHalfSpace 2) ((fun p ↦ (F p : E)) ⁻¹' closedBall x r : Set X)]
    (h : ∀ p : ((fun p ↦ (F p : E)) ⁻¹' closedBall x r : Set X),
      p ∈ (𝓡∂ 2).boundary ((fun p ↦ (F p : E)) ⁻¹' closedBall x r : Set X) ↔
        dist (F p.val : E) x = r) :
    (𝓡∂ 2).boundary ((fun p ↦ (F p : E)) ⁻¹' closedBall x r : Set X) ≃ₜ
      ((fun p ↦ (F p : E)) ⁻¹' sphere x r : Set X) where
  toFun p := ⟨p.val.val, (h p.val).mp p.property⟩
  invFun p :=
    ⟨⟨p.val, sphere_subset_closedBall p.property⟩,
      (h ⟨p.val, sphere_subset_closedBall p.property⟩).mpr p.property⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl
  continuous_toFun :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

private theorem exists_level_atlas_of_homeomorph {n : WithTop ℕ∞}
    {Y L : Type*} [TopologicalSpace Y] [TopologicalSpace L] [ChartedSpace ℝ L]
    [IsManifold 𝓘(ℝ, ℝ) n L] (h : Y ≃ₜ L) :
    ∃ A : ChartedSpace ℝ Y,
      letI := A
      IsManifold 𝓘(ℝ, ℝ) n Y ∧ ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) n h := by
  let c (y : Y) := h.transOpenPartialHomeomorph (chartAt ℝ (h y))
  have hc (y : Y) : y ∈ (c y).source := mem_chart_source ℝ (h y)
  let A : ChartedSpace ℝ Y :=
    { atlas := range c
      chartAt := c
      mem_chart_source := hc
      chart_mem_atlas := fun y ↦ mem_range_self y }
  let _ := A
  refine ⟨A, ?_, ?_⟩
  · refine { compatible := ?_ }
    rintro _ _ ⟨y, rfl⟩ ⟨z, rfl⟩
    simpa only [c, Homeomorph.transOpenPartialHomeomorph_symm_trans] using
      (contDiffGroupoid n 𝓘(ℝ, ℝ)).compatible (chart_mem_atlas ℝ (h y)) (chart_mem_atlas ℝ (h z))
  · intro y
    rw [contMDiffAt_iff]
    refine ⟨h.continuous.continuousAt, ?_⟩
    let e := chartAt ℝ (h y)
    have htarget : e (h y) ∈ e.target := e.map_source (mem_chart_source ℝ (h y))
    have heq : (fun t : ℝ ↦ e (h (h.symm (e.symm t)))) =ᶠ[𝓝 (e (h y))] id := by
      filter_upwards [e.open_target.mem_nhds htarget] with t ht
      rw [Homeomorph.apply_symm_apply, e.right_inv ht, id_eq]
    exact (contDiffAt_id.congr_of_eventuallyEq heq).contDiffWithinAt

/-- The boundary of a proper regular-radius cut has a compact smooth
one-dimensional manifold structure, with smooth material inclusion and
finitely many connected components. The structure is induced by the actual
regular fiber via the boundary homeomorphism. -/
public theorem exists_isManifold_compact_regular_cut_boundary {n : WithTop ℕ∞} (hn : n ≠ 0)
    {X E : Type*} [TopologicalSpace X] [ChartedSpace Plane X] [IsManifold 𝓘(ℝ, Plane) n X]
    [PseudoMetricSpace E] [ProperSpace E] {x : E} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {F : X → ball x R} (hF : IsProperMap F)
    (hρ : ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) n (fun p ↦ dist (F p : E) x ^ 2))
    (hreg : ∀ p : X, dist (F p : E) x = r →
      mvfderiv 𝓘(ℝ, Plane) (fun q ↦ dist (F q : E) x ^ 2) p ≠ 0)
    [ChartedSpace (EuclideanHalfSpace 2) ((fun p ↦ (F p : E)) ⁻¹' closedBall x r : Set X)]
    (hboundary : ∀ p : ((fun p ↦ (F p : E)) ⁻¹' closedBall x r : Set X),
      p ∈ (𝓡∂ 2).boundary ((fun p ↦ (F p : E)) ⁻¹' closedBall x r : Set X) ↔
        dist (F p.val : E) x = r) :
    let B := (𝓡∂ 2).boundary ((fun p ↦ (F p : E)) ⁻¹' closedBall x r : Set X)
    IsCompact B ∧ ∃ A : ChartedSpace ℝ B,
      letI := A
      IsManifold 𝓘(ℝ, ℝ) n B ∧ ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) n (fun p : B ↦ p.val.val) ∧
        Finite (ConnectedComponents B) := by
  dsimp only
  obtain ⟨hK, A, hAM, hAI, _, _⟩ :=
    exists_isManifold_compact_regular_radius_level hn hr hrR hF hρ hreg
  let B := (𝓡∂ 2).boundary ((fun p ↦ (F p : E)) ⁻¹' closedBall x r : Set X)
  let L : Set X := (fun p ↦ (F p : E)) ⁻¹' sphere x r
  let h : B ≃ₜ L := regularRadiusBoundaryHomeomorph hboundary
  let _ := A
  have : IsManifold 𝓘(ℝ, ℝ) n L := hAM
  have : CompactSpace L := isCompact_iff_compactSpace.mp hK
  have : CompactSpace B := h.symm.compactSpace
  obtain ⟨C, hC, hSmooth⟩ := exists_level_atlas_of_homeomorph (n := n) h
  let _ := C
  have : LocallyConnectedSpace B := ChartedSpace.locallyConnectedSpace ℝ _
  exact ⟨isCompact_iff_compactSpace.mpr ‹CompactSpace B›, C, hC, hAI.comp hSmooth, inferInstance⟩

/-- Restricting a chart immersion to a regular fiber produces a regular
parametrized curve: its speed is nonzero. -/
public theorem deriv_regular_level_curve_ne_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Plane → E} {r s : ℝ} (hG : DifferentiableAt ℝ G (r, s))
    (hImm : Injective (fderiv ℝ G (r, s))) :
    deriv (fun t ↦ G (r, t)) s ≠ 0 := by
  rw [deriv_prod_fixed_fst G hG]
  intro h
  have hzero : ((0, 1) : Plane) = 0 := hImm (h.trans (map_zero _).symm)
  exact one_ne_zero (congrArg Prod.snd hzero)

/-- Arclength in an actual level chart is the slice density used by coarea.
The material point in the weight is the chart inverse, so immersed sheets
remain distinct. An extension of the ambient inverse outside its chart target
does not affect the formula. -/
public theorem lintegral_regular_level_chart_eq_coareaSlice
    {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : Set X} {r : ℝ} {e : OpenPartialHomeomorph X Plane}
    {c : OpenPartialHomeomorph P ℝ}
    (hcTarget : c.target = {s | (r, s) ∈ e.target})
    (hcInverse : ∀ s ∈ c.target, (c.symm s).val = e.symm (r, s))
    (F : X → E) (p : Plane → X) (hp : EqOn p e.symm e.target)
    (hF : ContDiffOn ℝ 1 (F ∘ p) e.target) (g : X → ℝ≥0∞) :
    (∫⁻ s in c.target, g (c.symm s).val * ENNReal.ofReal ‖deriv (fun t ↦ F (c.symm t).val) s‖) =
      ∫⁻ s, g (p (r, s)) * coareaSliceDensity (F ∘ p) e.target (r, s) := by
  classical
  rw [← lintegral_indicator c.open_target.measurableSet]
  apply lintegral_congr
  intro s
  have hT (t : ℝ) : t ∈ c.target ↔ (r, t) ∈ e.target := by rw [hcTarget]; rfl
  by_cases hs : s ∈ c.target
  · have hse : (r, s) ∈ e.target := (hT s).mp hs
    have hsDiff := ((hF (r, s) hse).contDiffAt (e.open_target.mem_nhds hse)).differentiableAt
      one_ne_zero
    have hev : (fun t ↦ F (c.symm t).val) =ᶠ[𝓝 s] (fun t ↦ (F ∘ p) (r, t)) := by
      filter_upwards [c.open_target.mem_nhds hs] with t ht
      exact congrArg F ((hcInverse t ht).trans (hp ((hT t).mp ht)).symm)
    have hpt : (c.symm s).val = p (r, s) := (hcInverse s hs).trans (hp hse).symm
    rw [indicator_of_mem hs, hpt, hev.deriv_eq, deriv_prod_fixed_fst (F ∘ p) hsDiff,
      coareaSliceDensity, indicator_of_mem hse]
  · have hse : (r, s) ∉ e.target := fun h ↦ hs ((hT s).mpr h)
    rw [indicator_of_notMem hs, coareaSliceDensity, indicator_of_notMem hse, mul_zero]

end LeanGeometry.Ilmanen1995
