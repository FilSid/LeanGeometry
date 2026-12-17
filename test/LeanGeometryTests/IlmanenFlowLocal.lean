module

import LeanGeometry.Ilmanen1995

/-! Public clients of the disk graph, contact and mean curvature estimates. -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace

local notation "Plane" => ℝ × ℝ

section Selected

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

example
    (S : ℕ → ProperImmersedSurfaceSlice M E)
    (hC3 : ∀ j i, ContDiffOn ℝ 3 ((S j).position ∘ (S j).inverse i) ((S j).charts i).target)
    (W : Measure (SurfaceVarifoldPoint E)) [IsFiniteMeasureOnCompacts W]
    (Λ : Measure E) [Λ.OuterRegular]
    (hV : VagueMeasureTendsto (fun j ↦ (S j).varifold) atTop W)
    (hA : VagueMeasureTendsto (fun j ↦ (S j).curvatureEnergyMeasure) atTop Λ)
    {Ω : ℝ} (hΩ₀ : 0 ≤ Ω)
    (hΩ : ∀ j y r, 0 < r →
      surfaceVarifoldMass (S j).varifold (Metric.ball y r) ≤ ENNReal.ofReal (Ω * r^2))
    {x : E} (hx : x ∈ (surfaceVarifoldMass W).support) {ε : ℝ≥0∞} (hSmall : Λ {x} < ε)
    {δ a b : ℝ} (hδ : 0 < δ) (ha : 0 < a) (hab : a < b)
    (hTilt : 2 * Real.sqrt (b ^ 2 + 2 * δ * b) < 1) :
    HasSelectedGaussProjectionDiskGraphs S Λ Ω x ε δ a b :=
  exists_gauss_patch_projection_disk_graphs_on_selected_smallCurvature_slices
    S hC3 W Λ hV hA hΩ₀ hΩ hx hSmall hδ ha hab hTilt

-- The output of the prescribed-zoom theorem can be used without reselecting times.
example {S : ℕ → ProperImmersedSurfaceSlice M E} {Λ : Measure E}
    {Ω : ℝ} {x : E} {ε : ℝ≥0∞} {δ a b : ℝ}
    (h : HasSelectedGaussProjectionCovers S Λ Ω x ε δ a b) :
    HasSelectedGaussProjectionDiskGraphs S Λ Ω x ε δ a b :=
  h.diskGraphs

end Selected

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

example
    (S : ProperImmersedSurfaceSlice M E) (P : Submodule ℝ E)
    {U : Set M} {B : Set P}
    (hCover : IsCoveringMapOn (U.domRestrict (P.orthogonalProjectionOnto ∘ S.position)) B)
    (hLocal : ∀ V : Set P, IsOpen V → V ⊆ B → ∀ x ∈ U,
      (P.orthogonalProjectionOnto ∘ S.position) x ∈ V → ∀ i, x ∈ (S.charts i).source →
      ∃ e : OpenPartialHomeomorph M P, x ∈ e.source ∧ e.source ⊆ U ∩ (S.charts i).source ∧
        e.target ⊆ V ∧ EqOn e (P.orthogonalProjectionOnto ∘ S.position) e.source ∧
        ContDiffOn ℝ 2 (S.charts i ∘ e.symm) e.target ∧
        ContDiffOn ℝ 2 (S.position ∘ e.symm) e.target)
    {w : P} {r : ℝ} (hr : 0 < r) (hDB : Metric.ball w r ⊆ B)
    (hFin : (U ∩ (P.orthogonalProjectionOnto ∘ S.position) ⁻¹' {w}).Finite)
    {n : ℕ} (hn : Nat.card ↥(U ∩ (P.orthogonalProjectionOnto ∘ S.position) ⁻¹' {w}) = n) :
    S.HasProjectionGraphs P U (Metric.ball w r) n :=
  S.projectionDiskGraphs_of_cover P hCover hLocal hr hDB hFin hn

end LeanGeometry.Ilmanen1995

section IlmanenPlanarStationaryMarks

open LeanGeometry.Ilmanen1995 MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]

example (hW : IsWeakStaticSurfaceShrinker W) {f : E → ℝ}
    {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (hz : ∀ x ∈ (surfaceVarifoldMass W).support, x ∈ U → f x = 0)
    {p : SurfaceVarifoldPoint E} (hp : p ∈ W.support) (hpU : p.1 ∈ U) :
    p.2.val (gradient f p.1) = 0 :=
  hW.mark_gradient_eq_zero hU hf hz hp hpU

example (hW : IsStationarySurfaceVarifold W) {f : E → ℝ}
    {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (hz : ∀ x ∈ (surfaceVarifoldMass W).support, x ∈ U → f x = 0)
    {p : SurfaceVarifoldPoint E} (hp : p ∈ W.support) (hpU : p.1 ∈ U) :
    p.2.val (gradient f p.1) = 0 :=
  hW.mark_gradient_eq_zero hU hf hz hp hpU

example (hW : IsStationarySurfaceVarifold W)
    (L : Submodule ℝ E) (hL : Module.finrank ℝ L = 2) (y : E)
    {U : Set E} (hU : IsOpen U)
    (hS : ∀ x ∈ (surfaceVarifoldMass W).support, x ∈ U → x - y ∈ L)
    {p : SurfaceVarifoldPoint E} (hp : p ∈ W.support) (hpU : p.1 ∈ U) :
    p.2 = SurfacePlane.ofSubmodule L hL :=
  hW.mark_eq_of_support_subset_affinePlane L hL y hU hS hp hpU

example (hW : IsStationarySurfaceVarifold W)
    (L : Submodule ℝ E) (hL : Module.finrank ℝ L = 2) (y : E)
    (hS : ∀ x ∈ (surfaceVarifoldMass W).support, x - y ∈ L) :
    W = (surfaceVarifoldMass W).map (fun x ↦ (x, SurfacePlane.ofSubmodule L hL)) :=
  hW.eq_map_of_support_subset_affinePlane L hL y hS

end IlmanenPlanarStationaryMarks

section IlmanenMaterialSheetPhases

open LeanGeometry.Ilmanen1995 Filter Function MeasureTheory Set Topology
open scoped symmDiff

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : E ≃L[ℝ] V × ℝ) {U : Set E} {f : V → ℝ}

example (hU : IsOpen U) (hf : ContinuousOn f (sheetFootprint e U)) :
    IsOpen (U ∩ {z | (e z).2 < f (e z).1}) :=
  isOpen_inter_lowerSheetPhase e hU hf

example (hU : IsOpen U) (hf : ContinuousOn f (sheetFootprint e U)) :
    U ∩ frontier (lowerSheetPhase e f) = U ∩ {z | (e z).2 = f (e z).1} :=
  inter_frontier_lowerSheetPhase e hU hf

example (hU : IsOpen U) (hf : ContinuousOn f (sheetFootprint e U)) :
    U ∩ interior (closure (lowerSheetPhase e f)) = U ∩ lowerSheetPhase e f :=
  inter_interior_closure_lowerSheetPhase e hU hf

variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]

example (hU : IsOpen U) (hf : ContinuousOn f (sheetFootprint e U)) :
    ∀ᵐ z ∂μ, z ∈ U → (e z).2 ≠ f (e z).1 :=
  ae_ne_sheet_height e μ hU hf

example (hU : IsOpen U) (hfin : μ U ≠ ⊤)
    (hf : ContinuousOn f (sheetFootprint e U)) {F : ι → V → ℝ}
    (hF : ∀ k, ContinuousOn (F k) (sheetFootprint e U))
    (hlim : ∀ᵐ x ∂(Measure.addHaar : Measure V).restrict (sheetFootprint e U),
      Tendsto (fun k ↦ F k x) l (𝓝 (f x))) :
    Tendsto (fun k ↦ μ (U ∩ (lowerSheetPhase e f ∆ lowerSheetPhase e (F k)))) l (𝓝 0) :=
  tendsto_lowerSheetPhase_volume e μ hU hfin hf hF hlim

example {W M : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [FiniteDimensional ℝ E]
    [MeasurableSpace W] [BorelSpace W] [TopologicalSpace M] [l.NeBot]
    (d : E ≃L[ℝ] W × ℝ)
    (hU : IsOpen U) (hconn : IsPreconnected U) (hfin : μ U ≠ ⊤)
    {g : W → ℝ} {F : ι → V → ℝ} {G : ι → W → ℝ}
    (hf : ContinuousOn f (sheetFootprint e U)) (hg : ContinuousOn g (sheetFootprint d U))
    (hF : ∀ k, ContinuousOn (F k) (sheetFootprint e U))
    (hG : ∀ k, ContinuousOn (G k) (sheetFootprint d U))
    (hlimF : ∀ᵐ x ∂(Measure.addHaar : Measure V).restrict (sheetFootprint e U),
      Tendsto (fun k ↦ F k x) l (𝓝 (f x)))
    (hlimG : ∀ᵐ x ∂(Measure.addHaar : Measure W).restrict (sheetFootprint d U),
      Tendsto (fun k ↦ G k x) l (𝓝 (g x)))
    {η : ι → M → E} {a b : ι → Set M}
    (hdisks : ∀ᶠ k in l, Continuous (η k) ∧ Injective (η k) ∧
      IsConnected (a k) ∧ IsConnected (b k) ∧ Disjoint (a k) (b k) ∧
      η k '' a k = U ∩ {z | (e z).2 = F k (e z).1} ∧
      η k '' b k = U ∩ {z | (d z).2 = G k (d z).1})
    {z : E} (hz : z ∈ U)
    (he : (e z).2 = f (e z).1) (hd : (d z).2 = g (d z).1)
    (hfc : ContDiffAt ℝ 1 f (e z).1) (hgc : ContDiffAt ℝ 1 g (d z).1) :
    LinearMap.range (fderiv ℝ (sheetGraphParam e f) (e z).1).toLinearMap =
      LinearMap.range (fderiv ℝ (sheetGraphParam d g) (d z).1).toLinearMap :=
  tangent_eq_of_embedded_graph_limits e d μ hU hconn hfin hf hg hF hG
    hlimF hlimG hdisks hz he hd hfc hgc

end IlmanenMaterialSheetPhases

section IlmanenClassicalShrinkerComparison

open LeanGeometry.Ilmanen1995 Set

local notation "P" => ℝ × ℝ
local notation "e₁" => ((1, 0) : P)
local notation "e₂" => ((0, 1) : P)
local notation "D₁" => fderiv ℝ

variable {Ω : Set P} {u v : P → ℝ}

example :
    IsClassicalShrinkerGraphOn u Ω ↔ ContDiffOn ℝ 2 u Ω ∧ ∀ x ∈ Ω,
      let p : P := (D₁ u x e₁, D₁ u x e₂)
      D₁ (D₁ u) x e₁ e₁ + D₁ (D₁ u) x e₂ e₂ -
        D₁ (D₁ u) x p p / (1 + (p.1 ^ 2 + p.2 ^ 2)) +
        (u x - D₁ u x x) / 2 = 0 :=
  isClassicalShrinkerGraphOn_iff

example (ho : IsOpen Ω) (hc : IsPreconnected Ω)
    (hu : IsClassicalShrinkerGraphOn u Ω) (hv : IsClassicalShrinkerGraphOn v Ω)
    (hord : ∀ x ∈ Ω, v x ≤ u x) {z : P} (hz : z ∈ Ω) (he : u z = v z) : EqOn u v Ω :=
  eqOn_of_ordered_classicalShrinkerGraphs ho hc hu hv hord hz he

end IlmanenClassicalShrinkerComparison

section IlmanenEmbeddedShrinkerGraphLimits

open LeanGeometry.Ilmanen1995 Filter Function MeasureTheory Set Topology

local notation "P" => ℝ × ℝ

variable {Ω : Set P} {u v : P → ℝ} {ι M E : Type*} {l : Filter ι} [l.NeBot]
    {F G : ι → P → ℝ}

example
    (ho : IsOpen Ω) (hc : IsPreconnected Ω)
    (hu : ContinuousOn u Ω) (hv : ContinuousOn v Ω)
    (hF : ∀ j, ContinuousOn (F j) Ω) (hG : ∀ j, ContinuousOn (G j) Ω)
    (hd : ∀ᶠ j in l, ∀ x ∈ Ω, F j x ≠ G j x)
    (hf : ∀ᵐ x ∂(Measure.addHaar : Measure P).restrict Ω,
      Tendsto (fun j ↦ F j x) l (𝓝 (u x)))
    (hg : ∀ᵐ x ∂(Measure.addHaar : Measure P).restrict Ω,
      Tendsto (fun j ↦ G j x) l (𝓝 (v x))) :
    (∀ x ∈ Ω, u x ≤ v x) ∨ (∀ x ∈ Ω, v x ≤ u x) :=
  ordered_of_ae_limits_disjoint_graphs ho hc hu hv hF hG hd hf hg

variable [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃L[ℝ] P × ℝ)
    {η : ι → M → E} {a b : ι → Set M}

example
    (ho : IsOpen Ω) (hc : IsPreconnected Ω)
    (hu : IsClassicalShrinkerGraphOn u Ω) (hv : IsClassicalShrinkerGraphOn v Ω)
    (hF : ∀ j, ContinuousOn (F j) Ω) (hG : ∀ j, ContinuousOn (G j) Ω)
    (hpatch : ∀ᶠ j in l, Injective (η j) ∧ Disjoint (a j) (b j) ∧
      (∀ x ∈ Ω, e.symm (x, F j x) ∈ η j '' a j) ∧
      (∀ x ∈ Ω, e.symm (x, G j x) ∈ η j '' b j))
    (hf : ∀ᵐ x ∂(Measure.addHaar : Measure P).restrict Ω,
      Tendsto (fun j ↦ F j x) l (𝓝 (u x)))
    (hg : ∀ᵐ x ∂(Measure.addHaar : Measure P).restrict Ω,
      Tendsto (fun j ↦ G j x) l (𝓝 (v x)))
    {z : P} (hz : z ∈ Ω) (he : u z = v z) : EqOn u v Ω :=
  eqOn_of_ae_embedded_shrinker_graph_limits e ho hc hu hv hF hG hpatch hf hg hz he

example
    (ho : IsOpen Ω) (hc : IsPreconnected Ω)
    (hu : IsClassicalShrinkerGraphOn u Ω) (hv : IsClassicalShrinkerGraphOn v Ω)
    (hF : ∀ j, ContinuousOn (F j) Ω) (hG : ∀ j, ContinuousOn (G j) Ω)
    (hpatch : ∀ᶠ j in l, Injective (η j) ∧ Disjoint (a j) (b j) ∧
      (∀ x ∈ Ω, e.symm (x, F j x) ∈ η j '' a j) ∧
      (∀ x ∈ Ω, e.symm (x, G j x) ∈ η j '' b j))
    (hf : ∀ x ∈ Ω, Tendsto (fun j ↦ F j x) l (𝓝 (u x)))
    (hg : ∀ x ∈ Ω, Tendsto (fun j ↦ G j x) l (𝓝 (v x)))
    {z : P} (hz : z ∈ Ω) (he : u z = v z) : EqOn u v Ω :=
  eqOn_of_embedded_shrinker_graph_limits e ho hc hu hv hF hG hpatch hf hg hz he

end IlmanenEmbeddedShrinkerGraphLimits

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Huisken1990
open scoped ContDiff ENNReal Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M]
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E] {I : Set ℝ}

example
    (F : ℝ × M → E) (hI : IsOpen I)
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (I ×ˢ univ))
    (hImm : ∀ s ∈ I, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s,w)) x))
    {t T : ℝ} (ht : 0 ≤ t) (hT : t < T) (hWin : Icc 0 t ⊆ I)
    (hFlow : ∀ s ∈ Icc 0 t, ∀ x, HasDerivAt (fun u ↦ F (u,x))
      (materialImmersionMeanCurvature (fun w ↦ F (s,w)) x) s)
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0,x)) ⁻¹' Metric.ball y q)
      ≤ ENNReal.ofReal (D * Real.pi * q ^ 2)) :
    let H (s : ℝ) (x : M) := materialImmersionMeanCurvature (fun w ↦ F (s,w)) x
    let μ := smoothFlowArea F hF
    let w (s : ℝ) (x : M) := backwardGaussian 0 T (F (s,x)-y) s
    (∫⁻ x, ENNReal.ofReal (w t x) ∂μ t) +
      (∫⁻ s in Ioc 0 t, ∫⁻ x, ENNReal.ofReal (w s x * ‖H s x‖ ^ 2 / 2) ∂μ s) ≤
        ENNReal.ofReal (4 * Real.pi * T * D) ∧
    ∀ R : ℝ, (∫⁻ s in Ioc 0 t, ∫⁻ x in (fun z ↦ F (s,z)) ⁻¹' Metric.ball y R,
      ENNReal.ofReal (‖H s x‖ ^ 2) ∂μ s) < ⊤ :=
  meanCurvature_dissipation_of_initial_area_ratio F hI hF hImm ht hT hWin hFlow y hD hInitial

end LeanGeometry.Ilmanen1995
