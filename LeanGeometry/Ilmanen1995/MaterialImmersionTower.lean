module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-! # Immersions of the open material cuts

Ilmanen (1995), proof of Theorem 1, pp. 24–25, steps 3–4. Transport the
inclusions of nested open subsets of the parametrizing surface across the
comparison diffeomorphisms. The metrics are induced by the transported
immersions. This construction concerns the interiors of the cuts.
-/

namespace LeanGeometry.Ilmanen1995

open Function Set TopologicalSpace Topology
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M X E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [TopologicalSpace X] [ChartedSpace Plane X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : X → E} {U : ℕ → Opens M} {V : ℕ → Opens X}

/-- The comparison diffeomorphisms identify the material interiors with an increasing
family on which the limit map is immersive. The resulting open embeddings compose,
preserve the induced inner products and identify all preimages already covered
by the smaller cut. -/
public theorem exists_material_immersion_tower
    (hf : ContMDiff IP 𝓘(ℝ, E) ∞ f) (e : ∀ n, Diffeomorph IP IP (U n) (V n) ∞)
    (hV : Monotone V) (hImm : ∀ n, ∀ x ∈ V n, Injective (mfderiv IP 𝓘(ℝ, E) f x)) :
    let ι := fun n (p : U n) ↦ f (e n p).val
    ∃ i : ∀ n m, n ≤ m → U n → U m,
      (∀ n m h, IsOpenEmbedding (i n m h) ∧ ContMDiff IP IP ∞ (i n m h)) ∧
      (∀ n m h p, (e m (i n m h p)).val = (e n p).val) ∧
      (∀ n, i n n le_rfl = id) ∧
      (∀ n m k h h', i m k h' ∘ i n m h = i n k (le_trans h h')) ∧
      (∀ n, ContMDiff IP 𝓘(ℝ, E) ∞ (ι n) ∧ ∀ p, Injective (mfderiv IP 𝓘(ℝ, E) (ι n) p)) ∧
      (∀ n m h, ι m ∘ i n m h = ι n) ∧
      (∀ n m h (p : U n) (v w : TangentSpace IP p),
        let j := i n m h
        let d := mfderiv IP IP j p
        let D := mfderiv IP 𝓘(ℝ, E) (ι m) (j p)
        let D' := mfderiv IP 𝓘(ℝ, E) (ι n) p
        inner (E := E) ℝ (D (d v)) (D (d w)) = inner (E := E) ℝ (D' v) (D' w)) ∧
      ∀ n m h (B : Set E), f ⁻¹' B ⊆ (V n : Set X) →
        BijOn (i n m h) (ι n ⁻¹' B) (ι m ⁻¹' B) := by
  intro ι
  let i := fun n m (h : n ≤ m) ↦ (e m).symm ∘ Opens.inclusion (hV h) ∘ e n
  have hi (n m : ℕ) (h : n ≤ m) :
      IsOpenEmbedding (i n m h) ∧ ContMDiff IP IP ∞ (i n m h) :=
    ⟨(e m).symm.toHomeomorph.isOpenEmbedding.comp
      ((Opens.isOpenEmbedding_of_le (hV h)).comp (e n).toHomeomorph.isOpenEmbedding),
      (e m).symm.contMDiff.comp ((contMDiff_inclusion (hV h)).comp (e n).contMDiff)⟩
  have he (n m : ℕ) (h : n ≤ m) (p : U n) : (e m (i n m h p)).val = (e n p).val := by
    simp only [i, comp_apply, Diffeomorph.apply_symm_apply]
  have hc (n m : ℕ) (h : n ≤ m) : ι m ∘ i n m h = ι n :=
    funext fun p ↦ congrArg f (he n m h p)
  have hs (n : ℕ) : ContMDiff IP 𝓘(ℝ, E) ∞ (ι n) :=
    (hf.comp (contMDiff_subtype_val (U := V n))).comp (e n).contMDiff
  refine ⟨i, hi, he, ?_, ?_, fun n ↦ ⟨hs n, ?_⟩, hc, ?_, ?_⟩
  · intro n
    funext p
    exact (e n).injective (Subtype.ext (he n n le_rfl p))
  · intro n m k h h'
    funext p
    apply (e k).injective
    apply Subtype.ext
    exact ((he m k h' (i n m h p)).trans (he n m h p)).trans (he n k (le_trans h h') p).symm
  · intro p
    let g := fun q : V n ↦ f q.val
    have hg : ContMDiff IP 𝓘(ℝ, E) ∞ g := hf.comp contMDiff_subtype_val
    have hg' : Injective (mfderiv IP 𝓘(ℝ, E) g (e n p)) := by
      change Injective (mfderiv IP 𝓘(ℝ, E) (f ∘ (Subtype.val : V n → X)) (e n p))
      rw [mfderiv_comp _ (hf.mdifferentiable (by decide) _)
        ((contMDiff_subtype_val (I := IP) (U := V n) (n := ∞)).mdifferentiable (by decide) _)]
      exact (hImm n _ (e n p).property).comp
        (TauCeti.Manifold.mfderiv_subtype_val_injective (I := IP) (e n p))
    change Injective (mfderiv IP 𝓘(ℝ, E) (g ∘ e n) p)
    rw [mfderiv_comp p (hg.mdifferentiable (by decide) _) ((e n).mdifferentiable (by decide) p)]
    exact hg'.comp ((e n).isInvertible_mfderiv (x := p) (by decide)).injective
  · intro n m h p v w j d D D'
    have hd : D' = D.comp d := by
      change mfderiv IP 𝓘(ℝ, E) (ι n) p = _
      rw [← hc n m h]
      exact mfderiv_comp p ((hs m).mdifferentiable (by decide) _)
        ((hi n m h).2.mdifferentiable (by decide) p)
    rw [hd]
    rfl
  · intro n m h B hB
    refine ⟨?_, (hi n m h).1.injective.injOn, ?_⟩
    · intro p hp
      change (ι m ∘ i n m h) p ∈ B
      rwa [hc]
    · intro q hq
      let x : V n := ⟨(e m q).val, hB hq⟩
      have hp : i n m h ((e n).symm x) = q := by
        apply (e m).injective
        apply Subtype.ext
        exact (he n m h _).trans (congrArg Subtype.val ((e n).apply_symm_apply x))
      refine ⟨(e n).symm x, ?_, hp⟩
      rwa [mem_preimage, ← hc n m h, comp_apply, hp]

end LeanGeometry.Ilmanen1995
