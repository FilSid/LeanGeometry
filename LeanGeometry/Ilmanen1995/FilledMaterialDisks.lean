module

public import LeanGeometry.Ilmanen1995.MaterialCutFamily
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph

/-! # Material projection disks in the filled surface

Transport the first slide to the regular open part of the filling. The image
of each disk is computed using the prescribed inclusion at every time. The
diffeomorphism onto this image is the included first endpoint, before the
subsequent adjustment of the boundary levels.
-/

namespace LeanGeometry.Ilmanen1995

open Function Manifold Metric Set TopologicalSpace
open scoped ContDiff Manifold
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

variable {M T : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] {U : Opens M}
    [TopologicalSpace T] [ChartedSpace (ℝ × ℝ) T] [IsManifold IP ∞ T] {W : Opens T}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : EmbeddedShrinkerChartAtlas E} {V : Opens A.manifold}
    {X : M → E} {C O : Set E} {η : ℝ} {f : Diffeomorph IP IP U V ∞} {hB : X ⁻¹' C ⊆ U}
    {π : unitInterval × (X ⁻¹' C) → A.manifold}

/-- In the filling, both the image and preimage of every disk agree for all
times, on every cut between the open and closed ones. In particular the
target of the smooth replacement is literally the time-zero image. The
forward and inverse formulas use the given inclusion and comparison. -/
public theorem HasWholeMaterialDisks.filling
    (h : HasWholeMaterialDisks A X C O f hB π η) {G : T → E}
    (i : Diffeomorph IP IP A.manifold W ∞) (hi : ∀ z, G (i z).val = A.immersion z) :
    let I := fun z ↦ (i z).val
    let H := fun t x ↦ I (π (t, x))
    ∃ (β : Type) (_ : Fintype β) (D : β → Opens M) (P : β → Opens A.manifold)
        (Q : β → Opens T),
      Pairwise (Disjoint on fun j ↦ (D j : Set M)) ∧
      Pairwise (Disjoint on fun j ↦ (Q j : Set T)) ∧
      (∀ j, Bornology.IsBounded (X '' (D j : Set M)) ∧
        Bornology.IsBounded (G '' (Q j : Set T))) ∧
      (∑ j, Metric.diam (X '' (D j : Set M))) < η ∧
      (∑ j, Metric.diam (G '' (Q j : Set T))) < η ∧
      (∀ x : X ⁻¹' C, (∀ j, x.val ∉ D j) → ∀ t, H t x = H 1 x) ∧
      ∀ j, IsSmoothEmbedding IP 𝓘(ℝ, E) ∞ (fun y : Q j ↦ G y.val) ∧
        (D j : Set M) ⊆ X ⁻¹' O ∧
        Nonempty (Diffeomorph IP IP (D j) CollaredRegion.modelDisk ∞) ∧
        (Q j : Set T) = I '' (P j : Set A.manifold) ∧
        (∃ (hD : D j ≤ U) (hQ : Q j ≤ W) (e : Diffeomorph IP IP (D j) (Q j) ∞),
          (∀ x : D j, (e x).val = I (f ⟨x.val, hD x.property⟩).val) ∧
          ∀ y : Q j, ∃ hy : i.symm ⟨y.val, hQ y.property⟩ ∈ V,
            (e.symm y).val = (f.symm ⟨_, hy⟩).val) ∧
        ∀ {B : Set M}, X ⁻¹' O ⊆ B → ∀ hBC : B ⊆ X ⁻¹' C, ∀ t,
          let p := fun x : B ↦ H t ⟨x.val, hBC x.property⟩
          p ⁻¹' (Q j : Set T) = Subtype.val ⁻¹' (D j : Set M) ∧
          p '' (Subtype.val ⁻¹' (D j : Set M)) = Q j := by
  intro I H
  obtain ⟨_, β, hβ, D, P, hd, hp, hb, hX, hA, hoff, hdisk⟩ := h
  let k : Diffeomorph IP IP (⊤ : Opens A.manifold) W ∞ :=
    (Diffeomorph.ofTop _ rfl).trans i
  have hks (y : W) : (k.symm y).val = i.symm y :=
    Diffeomorph.coe_ofTop_symm_apply (I := IP) (n := ∞) (hU := rfl) (i.symm y)
  have hk (x : (⊤ : Opens A.manifold)) : (k x).val = I x.val :=
    congrArg I (Diffeomorph.ofTop_apply (I := IP) (n := ∞) (hU := rfl) x)
  let Q := fun j ↦ materialDiskOpen k (P j)
  have hI : Injective I := fun _ _ he ↦ i.injective (Subtype.ext he)
  have hQ (j : β) : (Q j : Set T) = I '' (P j : Set A.manifold) := by
    apply Subset.antisymm
    · rintro _ ⟨y, hy, rfl⟩
      change (k.symm y).val ∈ P j at hy
      rw [hks] at hy
      exact ⟨i.symm y, hy, congrArg Subtype.val (i.apply_symm_apply y)⟩
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨i z, ?_, rfl⟩
      change (k.symm (i z)).val ∈ P j
      rwa [hks, i.symm_apply_apply]
  have him (j : β) : G '' (Q j : Set T) = A.immersion '' (P j : Set A.manifold) := by
    rw [hQ, image_image]
    exact congrArg (fun a ↦ a '' (P j : Set A.manifold)) (funext hi)
  refine ⟨β, hβ, D, P, Q, hd, ?_, fun j ↦ ⟨(hb j).1, ?_⟩, hX, ?_,
    fun x hx t ↦ congrArg I (hoff x hx t), ?_⟩
  · intro j l hjl
    change Disjoint (Q j : Set T) (Q l : Set T)
    rw [hQ, hQ]
    exact (disjoint_image_iff hI).mpr (hp hjl)
  · rw [him]
    exact (hb j).2
  · simp only [him]
    exact hA
  intro j
  obtain ⟨hemb, hs, hm, ⟨hD, hP, e, he, he'⟩, hraw⟩ := hdisk j
  let d : Diffeomorph IP IP (Q j) (P j) ∞ := materialDiskDiffeomorph k _ le_top
  have hyd (y : Q j) : (d y).val = i.symm ⟨y.val, materialDiskOpen_le k _ y.property⟩ := hks _
  refine ⟨?_, hs, hm, hQ j, ?_, ?_⟩
  · have hG : (fun y : Q j ↦ G y.val) = (fun z : P j ↦ A.immersion z.val) ∘ d := by
      funext y
      rw [comp_apply, hyd, ← hi, i.apply_symm_apply]
    rw [hG]
    exact TauCeti.isSmoothEmbedding_comp_diffeomorph d hemb
  · refine ⟨hD, materialDiskOpen_le k _, e.trans d.symm, ?_, ?_⟩
    · exact fun x ↦ (hk ⟨(e x).val, trivial⟩).trans (congrArg I (he x))
    · intro y
      refine ⟨hyd y ▸ hP (d y).property, (he' (d y)).trans ?_⟩
      exact congrArg (fun z : V ↦ (f.symm z).val) (Subtype.ext (hyd y))
  intro B hOB hBC t p
  let q := fun x : B ↦ π (t, ⟨x.val, hBC x.property⟩)
  obtain ⟨hpre, hpost⟩ := hraw hOB hBC t
  change (I ∘ q) ⁻¹' (Q j : Set T) = _ ∧ (I ∘ q) '' _ = (Q j : Set T)
  rw [hQ, preimage_comp, preimage_image_eq _ hI, image_comp]
  exact ⟨hpre, congrArg (image I) hpost⟩

end LeanGeometry.Ilmanen1995
