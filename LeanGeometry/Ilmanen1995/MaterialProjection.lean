module

public import LeanGeometry.Ilmanen1995.AtlasProjectionHomotopy
public import LeanGeometry.Ilmanen1995.CollaredMaterialDiskGluing
import Mathlib.Topology.MetricSpace.Thickening

/-! # The relative projection homotopy on the material preimage

Ilmanen (1995), p. 24. Choose a tolerance from the proper limit immersion
over a compact window before choosing the material map, its domain or the
replacement disks. The source can include the entire boundary of a cut.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function Metric Set TopologicalSpace Topology
open scoped ContDiff Manifold
local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace Plane M]

/-- Projection to a labelled sheet and the first deformation of p. 24.
The endpoint is the inverse of a diffeomorphism defined on a neighbourhood.
The disks are recorded on the atlas side. Their images under `g` are the
material replacement disks. -/
@[expose] public def IsMaterialProjectionOn (A : EmbeddedShrinkerChartAtlas E) (X : M → E)
  {V : Opens A.manifold} {U : Opens M} (g : Diffeomorph IP IP V U ∞)
  (B : Set M) (hB : B ⊆ U) {ι : Type} (t : Finset ι) (c : ι → E) (s : ι → ℝ)
  (D : ι → Opens A.manifold) (H : unitInterval × B → A.manifold) : Prop :=
  let f := fun x : B ↦ (g.symm ⟨x.val, hB x.property⟩).val
  Pairwise (Disjoint on fun i ↦ (D i : Set A.manifold)) ∧
  (∀ i, D i ≤ V ∧ Nonempty (Diffeomorph IP IP (D i) CollaredRegion.modelDisk ∞)) ∧
  (∀ i, ∀ y : V, y.val ∈ D i → i ∈ t ∧ X (g y).val ∈ ball (c i) (s i)) ∧
  Continuous H ∧ (∀ x, H (1, x) = f x) ∧
  (∀ x, (∀ i, f x ∉ D i) → ∀ u, H (u, x) = f x) ∧
  (∀ u x, dist (A.immersion (H (u, x))) (A.immersion (f x)) ≤
    2 * (1 - (u : ℝ)) * dist (X x.val) (A.immersion (f x))) ∧
  ∀ x, ∃ (W : Set A.manifold) (p : E → A.manifold),
    IsOpen W ∧ f x ∈ W ∧ ContMDiffAt 𝓘(ℝ, E) IP ∞ p (X x.val) ∧
    ∀ᶠ y in 𝓝 x, H (0, y) = p (X y.val) ∧ H (0, y) ∈ W ∧
      X y.val - A.immersion (H (0, y)) ∈ TauCeti.normalSubspace IP A.immersion (H (0, y)) ∧
      ∀ w ∈ W, w ≠ H (0, y) →
        dist (X y.val) (A.immersion (H (0, y))) < dist (X y.val) (A.immersion w)

/-- Existence of material disks and a projection slide on the specified cut. -/
@[expose] public def HasMaterialProjection (A : EmbeddedShrinkerChartAtlas E) (X : M → E)
  {V : Opens A.manifold} {U : Opens M} (g : Diffeomorph IP IP V U ∞)
  (B : Set M) (hB : B ⊆ U) {ι : Type} (t : Finset ι) (c : ι → E) (s : ι → ℝ) : Prop :=
  ∃ (D : ι → Opens A.manifold) (H : unitInterval × B → A.manifold),
    IsMaterialProjectionOn A X g B hB t c s D H

/-- A fixed tolerance works simultaneously on every subset of the material
preimage of `K`, including cuts chosen after the disks. -/
public theorem EmbeddedShrinkerChartAtlas.exists_material_projection_tolerance
    (A : EmbeddedShrinkerChartAtlas E) {K Q : Set E}
    (hK : IsCompact K) (hQ : IsClosed Q) (hKQ : K ⊆ Qᶜ)
    (hproper : ∀ L : Set E, IsCompact L → L ⊆ Qᶜ → IsCompact (A.immersion ⁻¹' L)) :
    ∃ ε > 0, ∀ (X : M → E), Continuous X →
      ∀ (V : Opens A.manifold) (U : Opens M) (g : Diffeomorph IP IP V U ∞),
        (∀ y : V, dist (X (g y).val) (A.immersion y.val) < ε) →
        ∀ {ι : Type} (t : Finset ι) (c : ι → E) (s : ι → ℝ) (D : ι → Opens A.manifold),
          Pairwise (Disjoint on fun i ↦ (D i : Set A.manifold)) →
          (∀ i, D i ≤ V ∧ Nonempty (Diffeomorph IP IP (D i) CollaredRegion.modelDisk ∞)) →
          (∀ i, ∀ y : V, y.val ∈ D i → i ∈ t ∧ X (g y).val ∈ ball (c i) (s i)) →
          (∀ y : V, (∀ i, y.val ∉ D i) → X (g y).val - A.immersion y.val ∈
            TauCeti.normalSubspace IP A.immersion y.val) →
          ∀ B ⊆ X ⁻¹' K, ∀ hB : B ⊆ U, HasMaterialProjection A X g B hB t c s := by
  obtain ⟨r, hr, hsafe⟩ := hK.exists_cthickening_subset_open hQ.isOpen_compl hKQ
  obtain ⟨δ, hδ, h⟩ := A.exists_uniform_projection_homotopy (hproper _ hK.cthickening hsafe)
  refine ⟨min r δ, lt_min hr hδ, ?_⟩
  intro X hX V U g hclose ι t c s D hdisj hD hball hnorm B hBK hB
  let i : B → U := fun x ↦ ⟨x.val, hB x.property⟩
  let f := fun x : B ↦ (g.symm (i x)).val
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  have hf : Continuous f := continuous_subtype_val.comp (g.symm.continuous.comp hi)
  have hd (x : B) : dist (X x.val) (A.immersion (f x)) < min r δ := by
    have h' := hclose (g.symm (i x))
    rw [g.apply_symm_apply] at h'
    exact h'
  have hmem (x : B) : f x ∈ A.immersion ⁻¹' cthickening r K := by
    apply thickening_subset_cthickening
    rw [mem_thickening_iff]
    exact ⟨X x.val, hBK x.property, (dist_comm _ _).trans_lt (lt_min_iff.mp (hd x)).1⟩
  obtain ⟨H, hc, he, hfix, hdist, hp⟩ := h f (fun x ↦ X x.val) hf
    (hX.comp continuous_subtype_val) hmem (fun x ↦ (lt_min_iff.mp (hd x)).2)
  refine ⟨D, H, hdisj, hD, hball, hc, he, ?_, hdist, hp⟩
  intro x hx
  apply hfix
  have hn := hnorm (g.symm (i x)) hx
  rw [g.apply_symm_apply] at hn
  exact hn

/-- On any protected part of the material cut, for instance its frontier,
the homotopy is stationary. The nearest-point formula holds throughout
the cut, including the replacement disks. -/
public theorem HasMaterialProjection.exists_relative_homotopy
    {A : EmbeddedShrinkerChartAtlas E} {X : M → E}
    {V : Opens A.manifold} {U : Opens M} {g : Diffeomorph IP IP V U ∞}
    {B : Set M} {hB : B ⊆ U} {ι : Type} {t : Finset ι} {c : ι → E} {s : ι → ℝ}
    (h : HasMaterialProjection A X g B hB t c s)
    (L : Set M) (hL : ∀ x ∈ L, ∀ i ∈ t, X x ∉ closedBall (c i) (s i)) :
    let f := fun x : B ↦ (g.symm ⟨x.val, hB x.property⟩).val
    ∃ H : unitInterval × B → A.manifold, Continuous H ∧
      (∀ x, H (1, x) = f x) ∧ (∀ x : B, x.val ∈ L → ∀ u, H (u, x) = f x) ∧
      (∀ u x, dist (A.immersion (H (u, x))) (A.immersion (f x)) ≤
        2 * (1 - (u : ℝ)) * dist (X x.val) (A.immersion (f x))) ∧
      ∀ x, ∃ (W : Set A.manifold) (p : E → A.manifold),
        IsOpen W ∧ f x ∈ W ∧ ContMDiffAt 𝓘(ℝ, E) IP ∞ p (X x.val) ∧
        ∀ᶠ y in 𝓝 x, H (0, y) = p (X y.val) ∧ H (0, y) ∈ W ∧
          X y.val - A.immersion (H (0, y)) ∈ TauCeti.normalSubspace IP A.immersion (H (0, y)) ∧
          ∀ w ∈ W, w ≠ H (0, y) →
            dist (X y.val) (A.immersion (H (0, y))) < dist (X y.val) (A.immersion w) := by
  obtain ⟨D, H, _, _, hball, hc, he, hfix, hd, hp⟩ := h
  refine ⟨H, hc, he, ?_, hd, hp⟩
  intro x hx
  apply hfix
  intro i hi
  obtain ⟨hit, hb⟩ := hball i (g.symm ⟨x.val, hB x.property⟩) hi
  rw [g.apply_symm_apply] at hb
  exact hL _ hx i hit (ball_subset_closedBall hb)

end LeanGeometry.Ilmanen1995
