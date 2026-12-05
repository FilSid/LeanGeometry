module

public import LeanGeometry.Ilmanen1995.RegularProductCharts
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Group.ContinuousDiv
import Mathlib.Topology.Algebra.Module.Equiv.Pi
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-! # Half-space charts on a regular planar cut

A regular product chart has the slicing function as its first coordinate.
Reflecting and translating the first coordinate sends the closed sublevel
to the Euclidean half-space, with the cutting level as the zero face.
-/

namespace LeanGeometry.Ilmanen1995

open Set Function
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "E₂" => EuclideanSpace ℝ (Fin 2)

private theorem exists_subtype_openPartialHomeomorph {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {e : OpenPartialHomeomorph X Y}
    {s : Set X} {t : Set Y} (h : e.IsImage s t) (p₀ : s) (q₀ : t) :
    ∃ c : OpenPartialHomeomorph s t, c.source = Subtype.val ⁻¹' e.source ∧
      c.target = Subtype.val ⁻¹' e.target ∧
      (∀ p ∈ c.source, (c p).val = e p.val) ∧
      ∀ q ∈ c.target, (c.symm q).val = e.symm q.val := by
  classical
  let f (p : s) : t :=
    if hp : p.val ∈ e.source then ⟨e p.val, (h hp).2 p.property⟩ else q₀
  let g (q : t) : s :=
    if hq : q.val ∈ e.target then ⟨e.symm q.val, (h.symm hq).2 q.property⟩ else p₀
  have hf (p : s) (hp : p.val ∈ e.source) : (f p).val = e p.val := by simp only [f, dite_eq_left hp]
  have hg (q : t) (hq : q.val ∈ e.target) : (g q).val = e.symm q.val := by simp only [g, dite_eq_left hq]
  have hfmem (p : s) (hp : p.val ∈ e.source) : (f p).val ∈ e.target :=
    (hf p hp).symm ▸ e.map_source hp
  have hgmem (q : t) (hq : q.val ∈ e.target) : (g q).val ∈ e.source :=
    (hg q hq).symm ▸ e.map_target hq
  let c : OpenPartialHomeomorph s t := {
    toFun := f
    invFun := g
    source := Subtype.val ⁻¹' e.source
    target := Subtype.val ⁻¹' e.target
    map_source' := hfmem
    map_target' := hgmem
    left_inv' := fun p hp ↦ Subtype.ext ((hg (f p) (hfmem p hp)).trans
      ((congrArg e.symm (hf p hp)).trans (e.left_inv hp)))
    right_inv' := fun q hq ↦ Subtype.ext ((hf (g q) (hgmem q hq)).trans
      ((congrArg e (hg q hq)).trans (e.right_inv hq)))
    open_source := e.open_source.preimage continuous_subtype_val
    open_target := e.open_target.preimage continuous_subtype_val
    continuousOn_toFun := Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
      ((e.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hp ↦ hp)).congr hf)
    continuousOn_invFun := Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
      ((e.symm.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hq ↦ hq)).congr hg)
    }
  exact ⟨c, rfl, rfl, hf, hg⟩

private noncomputable def cutNormalizer (r : ℝ) : Plane ≃ₜ E₂ :=
  (Homeomorph.prodCongr (Homeomorph.subLeft r) (Homeomorph.refl ℝ)).trans
    (((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 2)).symm).toHomeomorph)

private theorem cutNormalizer_apply_zero (r : ℝ) (z : Plane) : cutNormalizer r z 0 = r - z.1 := rfl

private theorem cutNormalizer_apply_one (r : ℝ) (z : Plane) : cutNormalizer r z 1 = z.2 := rfl

private theorem cutNormalizer_symm_apply (r : ℝ) (z : E₂) :
    (cutNormalizer r).symm z = (r - z 0, z 1) := by
  apply (cutNormalizer r).injective
  rw [Homeomorph.apply_symm_apply]
  ext i
  fin_cases i
  · change z 0 = cutNormalizer r (r - z 0, z 1) 0
    rw [cutNormalizer_apply_zero, sub_sub_cancel]
  · change z 1 = cutNormalizer r (r - z 0, z 1) 1
    rw [cutNormalizer_apply_one]

private theorem exists_normalized_cut_chart {X : Type*} [TopologicalSpace X]
    {P : Set X} {e : OpenPartialHomeomorph X Plane} {r : ℝ}
    (hP : ∀ p ∈ e.source, p ∈ P ↔ (e p).1 ≤ r)
    (x : P) (hx : x.val ∈ e.source) :
    ∃ c : OpenPartialHomeomorph P (EuclideanHalfSpace 2),
      x ∈ c.source ∧ c.source = Subtype.val ⁻¹' e.source ∧
      (∀ p ∈ c.source, ((c p).val 0, (c p).val 1) = (r - (e p.val).1, (e p.val).2)) ∧
      ∀ q ∈ c.target, (c.symm q).val = e.symm (r - q.val 0, q.val 1) := by
  let d := e.trans (cutNormalizer r).toOpenPartialHomeomorph
  have hdsrc : d.source = e.source := by simp [d]
  have h : d.IsImage P {z : E₂ | 0 ≤ z 0} := by
    intro p hp
    change 0 ≤ cutNormalizer r (e p) 0 ↔ p ∈ P
    rw [cutNormalizer_apply_zero, sub_nonneg, hP p (hdsrc ▸ hp)]
  obtain ⟨c, hcs, _, hcf, hci⟩ := exists_subtype_openPartialHomeomorph h x (0 : EuclideanHalfSpace 2)
  have hcs' : c.source = Subtype.val ⁻¹' e.source := hcs.trans (congrArg (preimage Subtype.val) hdsrc)
  refine ⟨c, hcs'.symm ▸ hx, hcs', ?_, ?_⟩
  · intro p hp
    rw [hcf p hp]
    change (cutNormalizer r (e p.val) 0, cutNormalizer r (e p.val) 1) = _
    rw [cutNormalizer_apply_zero, cutNormalizer_apply_one]
  · intro q hq
    rw [hci q hq]
    change e.symm ((cutNormalizer r).symm q.val) = _
    rw [cutNormalizer_symm_apply]

/-- Restricting the normalized product chart gives a chart of the cut into
the Euclidean half-space. Its first coordinate is the difference from the
cutting level. The second coordinate and inverse are the restrictions of
the ambient chart formulas. -/
public theorem exists_halfSpace_chart_of_regular_product_chart
    {X : Type*} [TopologicalSpace X] {u : Set X} {f : X → ℝ} {r : ℝ}
    {e : OpenPartialHomeomorph X Plane} (heu : e.source ⊆ u)
    (he : ∀ p ∈ e.source, (e p).1 = f p)
    (x : {p ∈ u | f p ≤ r}) (hx : x.val ∈ e.source) :
    ∃ c : OpenPartialHomeomorph {p ∈ u | f p ≤ r} (EuclideanHalfSpace 2),
      x ∈ c.source ∧ c.source = Subtype.val ⁻¹' e.source ∧
      (∀ p ∈ c.source, ((c p).val 0, (c p).val 1) = (r - f p.val, (e p.val).2)) ∧
      ∀ q ∈ c.target, (c.symm q).val = e.symm (r - q.val 0, q.val 1) := by
  have hP (p : X) (hp : p ∈ e.source) : p ∈ {z ∈ u | f z ≤ r} ↔ (e p).1 ≤ r := by
    change p ∈ u ∧ f p ≤ r ↔ (e p).1 ≤ r
    rw [he p hp, and_iff_right (heu hp)]
  obtain ⟨c, hxc, hcs, hcf, hci⟩ := exists_normalized_cut_chart hP x hx
  refine ⟨c, hxc, hcs, ?_, hci⟩
  intro p hp
  have hpe : p.val ∈ e.source := by
    change p ∈ Subtype.val ⁻¹' e.source
    exact hcs ▸ hp
  rw [hcf p hp, he _ hpe]

private theorem exists_halfSpace_chart_of_lt
    {X : Type*} [TopologicalSpace X] [ChartedSpace Plane X]
    {u : Set X} (hu : IsOpen u) {f : X → ℝ} (hf : ContinuousOn f u) {r : ℝ}
    (x : {p ∈ u | f p ≤ r}) (hx : f x.val < r) :
    ∃ c : OpenPartialHomeomorph {p ∈ u | f p ≤ r} (EuclideanHalfSpace 2),
      x ∈ c.source ∧ ∀ p ∈ c.source, f p.val < r ∧ 0 < (c p).val 0 := by
  let e₀ := chartAt Plane x.val
  let a := (e₀ x.val).1 + 1
  let W := (u ∩ f ⁻¹' Iio r) ∩ (e₀.source ∩ e₀ ⁻¹' Prod.fst ⁻¹' Iio a)
  have hW : IsOpen W :=
    (hf.isOpen_inter_preimage hu isOpen_Iio).inter
      (e₀.isOpen_inter_preimage (isOpen_Iio.preimage continuous_fst))
  let e := e₀.restrOpen W hW
  have hx₀ : x.val ∈ e₀.source := mem_chart_source Plane x.val
  have hxa : (e₀ x.val).1 < a := lt_add_one _
  have hxe : x.val ∈ e.source :=
    ⟨hx₀, ⟨x.property.1, hx⟩, hx₀, hxa⟩
  have hsource (p : X) (hp : p ∈ e.source) : p ∈ u ∧ f p < r ∧ (e p).1 < a :=
    ⟨hp.2.1.1, hp.2.1.2, hp.2.2.2⟩
  have hP (p : X) (hp : p ∈ e.source) : p ∈ {z ∈ u | f z ≤ r} ↔ (e p).1 ≤ a :=
    iff_of_true ⟨(hsource p hp).1, (hsource p hp).2.1.le⟩ (hsource p hp).2.2.le
  obtain ⟨c, hxc, hcs, hcf, _⟩ := exists_normalized_cut_chart hP x hxe
  refine ⟨c, hxc, fun p hp ↦ ?_⟩
  have hpe : p.val ∈ e.source := by
    change p ∈ Subtype.val ⁻¹' e.source
    exact hcs ▸ hp
  have hcoord : (c p).val 0 = a - (e p.val).1 := congrArg Prod.fst (hcf p hp)
  exact ⟨(hsource _ hpe).2.1, hcoord.symm ▸ sub_pos.mpr (hsource _ hpe).2.2⟩

/-- Local product coordinates along the cutting level, together with the
interior charts of the material surface, give a half-space atlas on the cut.
In every chart in this atlas the zero face is exactly the cutting level. -/
public theorem exists_chartedSpace_of_regular_sublevel
    {X : Type*} [TopologicalSpace X] [ChartedSpace Plane X]
    {u : Set X} (hu : IsOpen u) {f : X → ℝ} (hf : ContinuousOn f u) {r : ℝ}
    (hreg : ∀ x ∈ u, f x = r → ∃ e : OpenPartialHomeomorph X Plane,
      x ∈ e.source ∧ e.source ⊆ u ∧ ∀ y ∈ e.source, (e y).1 = f y) :
    ∃ A : ChartedSpace (EuclideanHalfSpace 2) {p ∈ u | f p ≤ r},
      ∀ c ∈ A.atlas, ∀ p ∈ c.source, (c p).val 0 = 0 ↔ f p.val = r := by
  classical
  let P := {p ∈ u | f p ≤ r}
  have hexists (x : P) : ∃ c : OpenPartialHomeomorph P (EuclideanHalfSpace 2),
      x ∈ c.source ∧ ∀ p ∈ c.source, (c p).val 0 = 0 ↔ f p.val = r := by
    rcases x.property.2.lt_or_eq with hlt | heq
    · obtain ⟨c, hxc, hc⟩ := exists_halfSpace_chart_of_lt hu hf x hlt
      exact ⟨c, hxc, fun p hp ↦ iff_of_false (hc p hp).2.ne' (hc p hp).1.ne⟩
    · obtain ⟨e, hxe, heu, he⟩ := hreg x.val x.property.1 heq
      obtain ⟨c, hxc, _, hc, _⟩ := exists_halfSpace_chart_of_regular_product_chart heu he x hxe
      refine ⟨c, hxc, fun p hp ↦ ?_⟩
      have hcoord : (c p).val 0 = r - f p.val := congrArg Prod.fst (hc p hp)
      rw [hcoord, sub_eq_zero, eq_comm]
  choose c hcx hc using hexists
  let A : ChartedSpace (EuclideanHalfSpace 2) P :=
    { atlas := range c
      chartAt := c
      mem_chart_source := hcx
      chart_mem_atlas := fun x ↦ mem_range_self x }
  refine ⟨A, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact hc x

/-- A regular sublevel of a smooth planar function has a half-space atlas
whose zero face is exactly the cutting level. -/
public theorem exists_chartedSpace_planar_regular_sublevel {n : WithTop ℕ∞} (hn : n ≠ 0)
    {u : Set Plane} (hu : IsOpen u) {f : Plane → ℝ} (hf : ContDiffOn ℝ n f u) {r : ℝ}
    (hreg : ∀ x ∈ u, f x = r → fderiv ℝ f x ≠ 0) :
    ∃ A : ChartedSpace (EuclideanHalfSpace 2) {p ∈ u | f p ≤ r},
      ∀ c ∈ A.atlas, ∀ p ∈ c.source, (c p).val 0 = 0 ↔ f p.val = r := by
  have : ChartedSpace Plane Plane := chartedSpaceSelf Plane
  refine exists_chartedSpace_of_regular_sublevel hu hf.continuousOn ?_
  intro x hxu hx
  obtain ⟨e, hxe, heu, _, _, he⟩ := exists_regular_product_chart hn hu hf hxu (hreg x hxu hx)
  exact ⟨e, hxe, fun _ hy ↦ (heu hy).1, he⟩

/-- In the Euclidean half-space model, a point belongs to the Mathlib manifold
boundary exactly when the first coordinate in its preferred chart is zero. -/
public theorem mem_boundary_halfSpace_iff {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] {x : M} :
    x ∈ (𝓡∂ 2).boundary M ↔ (chartAt (EuclideanHalfSpace 2) x x).val 0 = 0 := by
  change extChartAt (𝓡∂ 2) x x ∈ frontier (range (𝓡∂ 2)) ↔ _
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]
  change 0 = (chartAt (EuclideanHalfSpace 2) x x).val 0 ↔ _
  exact eq_comm

/-- A regular cutting level is the ambient frontier of the closed sublevel
inside the open material domain. -/
public theorem frontier_regular_sublevel_inter
    {X : Type*} [TopologicalSpace X] {u : Set X} (hu : IsOpen u)
    {f : X → ℝ} (hf : ContinuousOn f u) {r : ℝ}
    (hreg : ∀ x ∈ u, f x = r → ∃ e : OpenPartialHomeomorph X Plane,
      x ∈ e.source ∧ e.source ⊆ u ∧ ∀ y ∈ e.source, (e y).1 = f y) :
    u ∩ frontier {p ∈ u | f p ≤ r} = {p ∈ u | f p = r} := by
  let P := {p ∈ u | f p ≤ r}
  ext x
  change (x ∈ u ∧ x ∈ frontier P) ↔ (x ∈ u ∧ f x = r)
  refine and_congr_right fun hx ↦ ⟨?_, ?_⟩
  · intro hfront
    rcases lt_trichotomy (f x) r with hlt | heq | hgt
    · have hopen : IsOpen (u ∩ f ⁻¹' Iio r) := hf.isOpen_inter_preimage hu isOpen_Iio
      have hsub : u ∩ f ⁻¹' Iio r ⊆ P := fun _ hy ↦ ⟨hy.1, (mem_Iio.mp hy.2).le⟩
      have hint : x ∈ interior P := interior_maximal hsub hopen ⟨hx, hlt⟩
      exact (hfront.2 hint).elim
    · exact heq
    · have hopen : IsOpen (u ∩ f ⁻¹' Ioi r) := hf.isOpen_inter_preimage hu isOpen_Ioi
      have hsub : u ∩ f ⁻¹' Ioi r ⊆ Pᶜ :=
        fun _ hy hyP ↦ (not_lt_of_ge hyP.2) (mem_Ioi.mp hy.2)
      have hint : x ∈ interior Pᶜ := interior_maximal hsub hopen ⟨hx, hgt⟩
      rw [interior_compl] at hint
      exact (hint hfront.1).elim
  · intro heq
    obtain ⟨e, hxe, heu, he⟩ := hreg x hx heq
    have h : e.IsImage P ((Prod.fst : Plane → ℝ) ⁻¹' Iic r) := by
      intro p hp
      change (e p).1 ≤ r ↔ p ∈ u ∧ f p ≤ r
      rw [he p hp, and_iff_right (heu hp)]
    apply (h.frontier hxe).mp
    rw [← isOpenMap_fst.preimage_frontier_eq_frontier_preimage continuous_fst, frontier_Iic]
    change (e x).1 = r
    exact (he x hxe).trans heq

private theorem contDiff_cutNormalizer {n : WithTop ℕ∞} (r : ℝ) :
    ContDiff ℝ n (cutNormalizer r) := by
  let L : Plane ≃L[ℝ] E₂ :=
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 2)).symm
  change ContDiff ℝ n (fun p : Plane ↦ L (r - p.1, p.2))
  exact L.contDiff.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)

private theorem contDiff_cutNormalizer_symm {n : WithTop ℕ∞} (r : ℝ) :
    ContDiff ℝ n (cutNormalizer r).symm := by
  have h (i : Fin 2) : ContDiff ℝ n (fun p : E₂ ↦ p i) := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).contDiff
  have hAffine : ((cutNormalizer r).symm : E₂ → Plane) = fun p ↦ (r - p 0, p 1) :=
    funext (cutNormalizer_symm_apply r)
  rw [hAffine]
  exact (contDiff_const.sub (h 0)).prodMk (h 1)

private structure SmoothCutChart {n : WithTop ℕ∞} {X : Type*} [TopologicalSpace X]
    [ChartedSpace Plane X] {P : Set X} (c : OpenPartialHomeomorph P (EuclideanHalfSpace 2)) where
  ambient : OpenPartialHomeomorph X E₂
  source_eq : c.source = Subtype.val ⁻¹' ambient.source
  target_eq : c.target = Subtype.val ⁻¹' ambient.target
  forward (p : P) (hp : p ∈ c.source) : (c p).val = ambient p.val
  inverse (q : EuclideanHalfSpace 2) (hq : q ∈ c.target) : (c.symm q).val = ambient.symm q.val
  smoothForward : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, E₂) n ambient ambient.source
  smoothInverse : ContMDiffOn 𝓘(ℝ, E₂) 𝓘(ℝ, Plane) n ambient.symm ambient.target

private theorem exists_smooth_normalized_cut_chart {n : WithTop ℕ∞}
    {X : Type*} [TopologicalSpace X] [ChartedSpace Plane X]
    {P : Set X} {e : OpenPartialHomeomorph X Plane} {a : ℝ}
    (hP : ∀ p ∈ e.source, p ∈ P ↔ (e p).1 ≤ a)
    (hfe : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) n e e.source)
    (hie : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) n e.symm e.target)
    (x : P) (hx : x.val ∈ e.source) :
    ∃ c : OpenPartialHomeomorph P (EuclideanHalfSpace 2),
      Nonempty (SmoothCutChart (n := n) c) ∧ x ∈ c.source ∧
      c.source = Subtype.val ⁻¹' e.source ∧
      ∀ p ∈ c.source, (c p).val 0 = a - (e p.val).1 := by
  let d := e.trans (cutNormalizer a).toOpenPartialHomeomorph
  have hds : d.source = e.source := by simp [d]
  have hdt : d.target = (cutNormalizer a).symm ⁻¹' e.target := by simp [d]
  have h : d.IsImage P {z : E₂ | 0 ≤ z 0} := by
    intro p hp
    change 0 ≤ cutNormalizer a (e p) 0 ↔ p ∈ P
    rw [cutNormalizer_apply_zero, sub_nonneg, hP p (hds ▸ hp)]
  obtain ⟨c, hcs, hct, hcf, hci⟩ := exists_subtype_openPartialHomeomorph h x (0 : EuclideanHalfSpace 2)
  have hcs' : c.source = Subtype.val ⁻¹' e.source := hcs.trans (congrArg (preimage Subtype.val) hds)
  have hdf : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, E₂) n d d.source := by
    rw [hds]
    exact ((contDiff_cutNormalizer a).contDiffOn.contMDiffOn (s := univ)).comp hfe
      (mapsTo_univ _ _)
  have hdi : ContMDiffOn 𝓘(ℝ, E₂) 𝓘(ℝ, Plane) n d.symm d.target := by
    rw [hdt]
    exact hie.comp (contDiff_cutNormalizer_symm a).contDiffOn.contMDiffOn (mapsTo_preimage _ _)
  refine ⟨c, ⟨⟨d, hcs, hct, hcf, hci, hdf, hdi⟩⟩, hcs'.symm ▸ hx, hcs', ?_⟩
  intro p hp
  rw [hcf p hp]
  exact cutNormalizer_apply_zero a (e p.val)

private theorem SmoothCutChart.contDiffOn_transition {n : WithTop ℕ∞}
    {X : Type*} [TopologicalSpace X] [ChartedSpace Plane X] {P : Set X}
    {c₁ c₂ : OpenPartialHomeomorph P (EuclideanHalfSpace 2)}
    (h₁ : SmoothCutChart (n := n) c₁) (h₂ : SmoothCutChart (n := n) c₂) :
    ContDiffOn ℝ n ((𝓡∂ 2) ∘ (c₁.symm.trans c₂) ∘ (𝓡∂ 2).symm)
      ((𝓡∂ 2).symm ⁻¹' (c₁.symm.trans c₂).source ∩ range (𝓡∂ 2)) := by
  let I := 𝓡∂ 2
  let D := I.symm ⁻¹' (c₁.symm.trans c₂).source ∩ range I
  have hy₁ (z : E₂) (hz : z ∈ D) : I.symm z ∈ c₁.target := hz.1.1
  have hy₂ (z : E₂) (hz : z ∈ D) : c₁.symm (I.symm z) ∈ c₂.source := hz.1.2
  have hy₀ (z : E₂) (hz : z ∈ D) : (I.symm z).val = z := I.right_inv hz.2
  have htgt : D ⊆ h₁.ambient.target := by
    intro z hz
    have he := hy₁ z hz
    rw [h₁.target_eq] at he
    change (I.symm z).val ∈ h₁.ambient.target at he
    rwa [hy₀ z hz] at he
  have hmaps : MapsTo h₁.ambient.symm D h₂.ambient.source := by
    intro z hz
    have he := hy₂ z hz
    rw [h₂.source_eq] at he
    change (c₁.symm (I.symm z)).val ∈ h₂.ambient.source at he
    rwa [h₁.inverse _ (hy₁ z hz), hy₀ z hz] at he
  refine (h₂.smoothForward.comp (h₁.smoothInverse.mono htgt) hmaps).contDiffOn.congr ?_
  intro z hz
  change (c₂ (c₁.symm (I.symm z))).val = h₂.ambient (h₁.ambient.symm z)
  rw [h₂.forward _ (hy₂ z hz), h₁.inverse _ (hy₁ z hz), hy₀ z hz]

/-- At a regular point of a scalar function on a smooth surface, take the
function as the first coordinate of a smooth ambient product chart. -/
public theorem exists_manifold_regular_product_chart {n : WithTop ℕ∞} (hn : n ≠ 0)
    {X : Type*} [TopologicalSpace X] [ChartedSpace Plane X] [IsManifold 𝓘(ℝ, Plane) n X]
    {u : Set X} (hu : IsOpen u) {f : X → ℝ}
    (hf : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) n f u)
    {x : X} (hxu : x ∈ u) (hxreg : mvfderiv 𝓘(ℝ, Plane) f x ≠ 0) :
    ∃ e : OpenPartialHomeomorph X Plane, x ∈ e.source ∧ e.source ⊆ u ∧
      ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) n e e.source ∧
      ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) n e.symm e.target ∧
      ∀ p ∈ e.source, (e p).1 = f p := by
  let e₀ := chartAt Plane x
  let U := e₀.target ∩ e₀.symm ⁻¹' u
  have hU : IsOpen U := e₀.isOpen_inter_preimage_symm hu
  have hx₀ : x ∈ e₀.source := mem_chart_source Plane x
  have hxU : e₀ x ∈ U := by
    refine ⟨e₀.map_source hx₀, ?_⟩
    change e₀.symm (e₀ x) ∈ u
    rwa [e₀.left_inv hx₀]
  have h₀ : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) n e₀ e₀.source := contMDiffOn_chart
  have h₀i : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) n e₀.symm e₀.target := contMDiffOn_chart_symm
  let g := f ∘ e₀.symm
  have hg : ContDiffOn ℝ n g U :=
    (hf.comp (h₀i.mono inter_subset_left) (fun _ hp ↦ hp.2)).contDiffOn
  have hfd := ((hf x hxu).contMDiffAt (hu.mem_nhds hxu)).mdifferentiableAt hn
  have hreg : fderiv ℝ g (e₀ x) ≠ 0 := by
    intro h
    apply hxreg
    rw [hfd.mvfderiv, (𝓘(ℝ, Plane)).range_eq_univ, fderivWithin_univ]
    exact h
  obtain ⟨e₁, hx₁, he₁U, h₁, h₁i, he₁⟩ := exists_regular_product_chart hn hU hg hxU hreg
  let e := e₀.trans e₁
  have hu' : e.source ⊆ u := by
    intro p hp
    have h := (he₁U hp.2).1.2
    change e₀.symm (e₀ p) ∈ u at h
    rwa [e₀.left_inv hp.1] at h
  refine ⟨e, ⟨hx₀, hx₁⟩, hu', ?_, ?_, ?_⟩
  · exact h₁.contMDiffOn.comp (h₀.mono inter_subset_left) (fun _ hp ↦ hp.2)
  · exact h₀i.comp (h₁i.contMDiffOn.mono inter_subset_left) (fun _ hp ↦ hp.2)
  · intro p hp
    have hp' := he₁ (e₀ p) hp.2
    change (e p).1 = f (e₀.symm (e₀ p)) at hp'
    rwa [e₀.left_inv hp.1] at hp'

/-- A regular sublevel in a smooth surface carries a half-space atlas of the
same differentiability order. The inclusion is smooth and the manifold
boundary is exactly the cutting level. -/
public theorem exists_isManifold_regular_sublevel {n : WithTop ℕ∞} (hn : n ≠ 0)
    {X : Type*} [TopologicalSpace X] [ChartedSpace Plane X] [IsManifold 𝓘(ℝ, Plane) n X]
    {u : Set X} (hu : IsOpen u) {f : X → ℝ}
    (hf : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) n f u) {r : ℝ}
    (hreg : ∀ x ∈ u, f x = r → mvfderiv 𝓘(ℝ, Plane) f x ≠ 0) :
    ∃ A : ChartedSpace (EuclideanHalfSpace 2) {p ∈ u | f p ≤ r},
      letI := A
      IsManifold (𝓡∂ 2) n {p ∈ u | f p ≤ r} ∧
        ContMDiff (𝓡∂ 2) 𝓘(ℝ, Plane) n (Subtype.val : {p ∈ u | f p ≤ r} → X) ∧
        ∀ p : {p ∈ u | f p ≤ r}, p ∈ (𝓡∂ 2).boundary {p ∈ u | f p ≤ r} ↔ f p.val = r := by
  classical
  let P := {p ∈ u | f p ≤ r}
  have hexists (x : P) : ∃ c : OpenPartialHomeomorph P (EuclideanHalfSpace 2),
      Nonempty (SmoothCutChart (n := n) c) ∧ x ∈ c.source ∧
      ∀ p ∈ c.source, (c p).val 0 = 0 ↔ f p.val = r := by
    rcases x.property.2.lt_or_eq with hlt | heq
    · let e₀ := chartAt Plane x.val
      let a := (e₀ x.val).1 + 1
      let W := (u ∩ f ⁻¹' Iio r) ∩ (e₀.source ∩ e₀ ⁻¹' Prod.fst ⁻¹' Iio a)
      have hW : IsOpen W := (hf.continuousOn.isOpen_inter_preimage hu isOpen_Iio).inter
        (e₀.isOpen_inter_preimage (isOpen_Iio.preimage continuous_fst))
      let e := e₀.restrOpen W hW
      have hx₀ : x.val ∈ e₀.source := mem_chart_source _ _
      have hxe : x.val ∈ e.source := ⟨hx₀, ⟨x.property.1, hlt⟩, hx₀, lt_add_one _⟩
      have hP (p : X) (hp : p ∈ e.source) : p ∈ P ↔ (e p).1 ≤ a :=
        iff_of_true ⟨hp.2.1.1, (mem_Iio.mp hp.2.1.2).le⟩ (mem_Iio.mp hp.2.2.2).le
      have hdf : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) n e e.source :=
        (contMDiffOn_chart (I := 𝓘(ℝ, Plane)) (n := n) (x := x.val)).mono inter_subset_left
      have hdi : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) n e.symm e.target :=
        (contMDiffOn_chart_symm (I := 𝓘(ℝ, Plane)) (n := n) (x := x.val)).mono inter_subset_left
      obtain ⟨c, hsmooth, hxc, hcs, hc⟩ := exists_smooth_normalized_cut_chart hP hdf hdi x hxe
      refine ⟨c, hsmooth, hxc, fun p hp ↦ ?_⟩
      have hpe : p.val ∈ e.source := by
        change p ∈ Subtype.val ⁻¹' e.source
        exact hcs ▸ hp
      rw [hc p hp]
      exact iff_of_false (sub_pos.mpr (mem_Iio.mp hpe.2.2.2)).ne' (mem_Iio.mp hpe.2.1.2).ne
    · obtain ⟨e, hxe, heu, hdf, hdi, he⟩ :=
        exists_manifold_regular_product_chart hn hu hf x.property.1 (hreg x.val x.property.1 heq)
      have hP (p : X) (hp : p ∈ e.source) : p ∈ P ↔ (e p).1 ≤ r := by
        change p ∈ u ∧ f p ≤ r ↔ (e p).1 ≤ r
        rw [he p hp, and_iff_right (heu hp)]
      obtain ⟨c, hsmooth, hxc, hcs, hc⟩ := exists_smooth_normalized_cut_chart hP hdf hdi x hxe
      refine ⟨c, hsmooth, hxc, fun p hp ↦ ?_⟩
      have hpe : p.val ∈ e.source := by
        change p ∈ Subtype.val ⁻¹' e.source
        exact hcs ▸ hp
      rw [hc p hp, he _ hpe, sub_eq_zero, eq_comm]
  choose c hc₁ hc₂ hc₃ using hexists
  let A : ChartedSpace (EuclideanHalfSpace 2) P :=
    { atlas := range c
      chartAt := c
      mem_chart_source := hc₂
      chart_mem_atlas := fun x ↦ mem_range_self x }
  let _ := A
  refine ⟨A, ?_, ?_, ?_⟩
  · apply isManifold_of_contDiffOn
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    obtain ⟨hx⟩ := hc₁ x
    obtain ⟨hy⟩ := hc₁ y
    exact hx.contDiffOn_transition hy
  · intro p
    obtain ⟨h⟩ := hc₁ p
    have hx := hc₂ p
    let z := extChartAt (𝓡∂ 2) p p
    have hz : z ∈ h.ambient.target := by
      have htarget : c p p ∈ (c p).target := (c p).map_source hx
      rw [h.target_eq] at htarget
      exact htarget
    have heq : (Subtype.val : P → X) =ᶠ[nhds p] (h.ambient.symm ∘ extChartAt (𝓡∂ 2) p) := by
      filter_upwards [(c p).open_source.mem_nhds hx] with q hq
      change q.val = h.ambient.symm (c p q).val
      rw [← h.inverse _ ((c p).map_source hq), (c p).left_inv hq]
    have hchart : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E₂) n (extChartAt (𝓡∂ 2) p) p :=
      contMDiffAt_extChartAt
    have hinv := (h.smoothInverse _ hz).contMDiffAt (h.ambient.open_target.mem_nhds hz)
    exact (hinv.comp p hchart).congr_of_eventuallyEq heq
  · intro p
    exact mem_boundary_halfSpace_iff.trans (hc₃ p p (hc₂ p))

/-- A cut of an open planar domain at a regular value is a half-space manifold
of the same differentiability order, with smooth inclusion. Its manifold
boundary is exactly the cutting level. -/
public theorem exists_isManifold_planar_regular_sublevel {n : WithTop ℕ∞} (hn : n ≠ 0)
    {u : Set Plane} (hu : IsOpen u) {f : Plane → ℝ} (hf : ContDiffOn ℝ n f u) {r : ℝ}
    (hreg : ∀ x ∈ u, f x = r → fderiv ℝ f x ≠ 0) :
    ∃ A : ChartedSpace (EuclideanHalfSpace 2) {p ∈ u | f p ≤ r},
      letI := A
      IsManifold (𝓡∂ 2) n {p ∈ u | f p ≤ r} ∧
        ContMDiff (𝓡∂ 2) 𝓘(ℝ, Plane) n (Subtype.val : {p ∈ u | f p ≤ r} → Plane) ∧
        ∀ p : {p ∈ u | f p ≤ r}, p ∈ (𝓡∂ 2).boundary {p ∈ u | f p ≤ r} ↔ f p.val = r := by
  refine exists_isManifold_regular_sublevel hn hu hf.contMDiffOn ?_
  intro x hxu hxe hzero
  apply hreg x hxu hxe
  rw [mvfderiv_eq_fderiv] at hzero
  apply ContinuousLinearMap.ext
  intro v
  have h := DFunLike.congr_fun hzero ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)
  change fderiv ℝ f x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x)
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)) = 0 at h
  rwa [ContinuousLinearEquiv.apply_symm_apply] at h

/-- Inside the domain of a proper map to an open ball, a strictly smaller
closed-ball cut at a positive regular radius is compact. Its smooth
half-space manifold structure has boundary precisely at that radius. The
regularity test is on squared distance, which is smooth at the center of a
Euclidean ball as well as away from it. -/
public theorem exists_isManifold_compact_regular_radius_cut {n : WithTop ℕ∞} (hn : n ≠ 0)
    {X E : Type*} [TopologicalSpace X] [ChartedSpace Plane X] [IsManifold 𝓘(ℝ, Plane) n X]
    [PseudoMetricSpace E] [ProperSpace E] {x : E} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {F : X → Metric.ball x R} (hF : IsProperMap F)
    (hρ : ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) n (fun p ↦ dist (F p : E) x ^ 2))
    (hreg : ∀ p : X, dist (F p : E) x = r →
      mvfderiv 𝓘(ℝ, Plane) (fun q ↦ dist (F q : E) x ^ 2) p ≠ 0) :
    let P : Set X := (fun p ↦ (F p : E)) ⁻¹' Metric.closedBall x r
    IsCompact P ∧ ∃ A : ChartedSpace (EuclideanHalfSpace 2) P,
      letI := A
      IsManifold (𝓡∂ 2) n P ∧
        ContMDiff (𝓡∂ 2) 𝓘(ℝ, Plane) n (Subtype.val : P → X) ∧
        ∀ p : P, p ∈ (𝓡∂ 2).boundary P ↔ dist (F p.val : E) x = r := by
  dsimp only
  constructor
  · change IsCompact (F ⁻¹' (((↑) : Metric.ball x R → E) ⁻¹' Metric.closedBall x r))
    apply hF.isCompact_preimage
    exact Topology.IsInducing.subtypeVal.isCompact_preimage' (isCompact_closedBall x r)
      ((Metric.closedBall_subset_ball hrR).trans_eq Subtype.range_coe.symm)
  · let ρ (p : X) := dist (F p : E) x ^ 2
    have hEq (p : X) : ρ p = r ^ 2 ↔ dist (F p : E) x = r := by
      change dist (F p : E) x ^ 2 = r ^ 2 ↔ _
      exact sq_eq_sq₀ dist_nonneg hr.le
    have hP : {p ∈ (univ : Set X) | ρ p ≤ r ^ 2} =
        (fun p ↦ (F p : E)) ⁻¹' Metric.closedBall x r := by
      ext p
      change (p ∈ univ ∧ dist (F p : E) x ^ 2 ≤ r ^ 2) ↔ dist (F p : E) x ≤ r
      rw [and_iff_right (mem_univ p), sq_le_sq₀ dist_nonneg hr.le]
    rw [← hP]
    obtain ⟨A, hA₁, hA₂, hA₃⟩ := exists_isManifold_regular_sublevel hn isOpen_univ
      (hρ.contMDiffOn (s := univ)) (fun p _ hp ↦ hreg p ((hEq p).mp hp))
    exact ⟨A, hA₁, hA₂, fun p ↦ (hA₃ p).trans (hEq p.val)⟩

end LeanGeometry.Ilmanen1995
