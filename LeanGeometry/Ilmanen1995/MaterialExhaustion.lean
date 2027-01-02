module

public import LeanGeometry.Ilmanen1995.Theorem1Boundary
public import LeanGeometry.Ilmanen1995.MaterialImmersionTower
public import LeanGeometry.Ilmanen1995.ExcisedWindowExhaustion

/-! # The comparison immersions in the proof of Theorem 1

Ilmanen (1995), pp. 24–25. Pull back the immersion on the filled surface to
each material interior by the comparison *before* stretching the punctures.
In the resulting metrics the inclusions preserve inner products. These are the
metrics induced by the comparison immersions, with no metric convergence
assertion for the physical slice maps.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M X E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [TopologicalSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- The identifications of the material cuts with the increasing domains of the
limit immersion. The map to the ambient space on the nth cut is `f ∘ e n` with
the inclusion of the open subset understood. -/
public structure IsMaterialImmersionExhaustion [ChartedSpace Plane X]
    (ν : ℝ → Measure E) (Q : Set E) (θ : E → ℝ)
    (H : ℕ → M → E) (f : X → E) (R : ℕ → ℝ) (r : ℕ → E → ℝ)
    (K : ℕ → CompactSmoothSubsurface M ∞)
    (Y : ℕ → Opens M) (V : ℕ → Opens X)
    (e : ∀ n, Diffeomorph IP IP (Y n) (V n) ∞) (i : ∀ n m, n ≤ m → Y n → Y m) : Prop where
  domains : ∀ n, let W := ball (0 : E) (R n) \ ⋃ q ∈ Q, closedBall q (r n q)
    (Y n : Set M) = H n ⁻¹' W ∧ (V n : Set X) = f ⁻¹' W ∧
    closure (Y n : Set M) = (K n).carrier ∧ frontier (Y n : Set M) = (K n).ambientBoundary ∧
    OpenPartsDiffeomorphic (f ⁻¹' (ball 0 (R n) \ Q)) (Y n : Set M) ∧
    range (fun p : Y n ↦ f (e n p).val) = (ν (-1)).support ∩ W
  nested : ∀ n m, n < m → IsCompact (closure (V n : Set X)) ∧ closure (V n : Set X) ⊆ V m
  cover : (⋃ n, (V n : Set X)) = f ⁻¹' Qᶜ
  embedding : ∀ n m h, IsOpenEmbedding (i n m h) ∧ ContMDiff IP IP ∞ (i n m h)
  compatible : ∀ n m h p, (e m (i n m h p)).val = (e n p).val
  refl : ∀ n, i n n le_rfl = id
  trans : ∀ n m k h h', i m k h' ∘ i n m h = i n k (le_trans h h')
  immersion : ∀ n, let u := fun p : Y n ↦ f (e n p).val
    ContMDiff IP 𝓘(ℝ, E) ∞ u ∧ ∀ p, Injective (mfderiv IP 𝓘(ℝ, E) u p)
  isometric : ∀ n m h (p : Y n) (v w : TangentSpace IP p),
    let j := i n m h
    let d := mfderiv IP IP j p
    let D := mfderiv IP 𝓘(ℝ, E) (fun q : Y m ↦ f (e m q).val) (j p)
    let D' := mfderiv IP 𝓘(ℝ, E) (fun q : Y n ↦ f (e n q).val) p
    inner (E := E) ℝ (D (d v)) (D (d w)) = inner (E := E) ℝ (D' v) (D' w)
  stable : ∀ B : Set E, IsCompact B → B ⊆ Qᶜ → ∀ᶠ n in atTop, ∀ m h,
    BijOn (i n m h) ((fun p : Y n ↦ f (e n p).val) ⁻¹' B) ((fun p : Y m ↦ f (e m p).val) ⁻¹' B)
  fibers : ∀ z ∈ (ν (-1)).support \ Q, ∀ᶠ n in atTop,
    let A := (fun p : Y n ↦ f (e n p).val) ⁻¹' {z}
    A.Finite ∧ (Nat.card A : ℝ) = θ z

variable [ChartedSpace ℂ X] [T2Space M] [FiniteDimensional ℝ E]
    {ν : ℝ → Measure E} {Q : Set E} {θ : E → ℝ} {G : ℕ} {H : ℕ → M → E} {f : X → E}

attribute [local instance low] chartedSpacePlaneOfComplex in
/-- Use the prescribed diffeomorphisms to build the isometric inclusions.
This allows the projections on the closed cuts to specify the interior maps. -/
public theorem IsExcisedMaterialSequence.exists_inclusions_of_diffeomorphisms
    {cap : E → ℝ} {R : ℕ → ℝ} {r : ℕ → E → ℝ} {K : ℕ → CompactSmoothSubsurface M ∞}
    (hseq : IsExcisedMaterialSequence Q cap H f R r K)
    (hc : HasBranchedShrinkerCuts ν Q θ G H f)
    {Y : ℕ → Opens M} {V : ℕ → Opens X} (e : ∀ n, Diffeomorph IP IP (Y n) (V n) ∞)
    (hy : ∀ n, (Y n : Set M) = (K n).carrier \ (K n).ambientBoundary)
    (hz : ∀ n, (V n : Set X) = f ⁻¹' (ball 0 (R n) \ ⋃ q ∈ Q, closedBall q (r n q)))
    (hpunct : ∀ n, OpenPartsDiffeomorphic (f ⁻¹' (ball 0 (R n) \ Q)) (Y n : Set M)) :
    ∃ i : ∀ n m, n ≤ m → Y n → Y m,
      IsMaterialImmersionExhaustion ν Q θ H f R r K Y V e i := by
  let W (n : ℕ) := ball (0 : E) (R n) \ ⋃ q ∈ Q, closedBall q (r n q)
  obtain ⟨_, _, havoid, _, _, _, hk, hn, hm, hu, _⟩ :=
    hseq.window_exhaustion hc.parametrization.proper
  have hmono : Monotone V := by
    intro n m hnm
    change (V n : Set X) ⊆ V m
    rw [hz, hz]
    exact hm hnm
  have himm (n : ℕ) (x : X) (hx : x ∈ V n) : Injective (mfderiv IP 𝓘(ℝ, E) f x) :=
    (hc.parametrization.immersion x ⟨mem_univ _, havoid n (show x ∈ f ⁻¹' W n by rw [← hz]; exact hx)⟩).1
  obtain ⟨i, hi, heq, hid, hcomp, hsm, _, hmetric, hbij⟩ :=
    exists_material_immersion_tower hc.parametrization.smooth_plane e hmono himm
  refine ⟨i, ?_, ?_, ?_, hi, heq, hid, hcomp, hsm, hmetric, ?_, ?_⟩
  · intro n
    have hopen : IsOpen ((K n).carrier \ (K n).ambientBoundary) := hy n ▸ (Y n).isOpen
    refine ⟨(hy n).trans (hseq.open_part n), hz n, ?_, ?_, hpunct n, ?_⟩
    · rw [hy, (K n).closure_sdiff_ambientBoundary]
    · rw [hy, (K n).frontier_sdiff_ambientBoundary hopen]
    rw [← hc.parametrization.range_eq]
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨mem_range_self _, (show (e n p).val ∈ f ⁻¹' W n by
        rw [← hz]; exact (e n p).property)⟩
    · rintro ⟨⟨x, rfl⟩, hx⟩
      let v : V n := ⟨x, by rw [← SetLike.mem_coe, hz]; exact hx⟩
      exact ⟨(e n).symm v, congrArg (fun q : V n ↦ f q.val) ((e n).apply_symm_apply v)⟩
  · intro n m hnm
    rw [hz, hz]
    exact ⟨hk n, hn n m hnm⟩
  · simp only [hz]
    exact hu
  · intro B hB ha
    filter_upwards [hseq.exhausts B hB ha] with n hn'
    exact fun m hnm ↦ hbij n m hnm B (by rw [hz]; exact preimage_mono hn')
  · intro z hsupport
    filter_upwards [hseq.exhausts {z} isCompact_singleton (singleton_subset_iff.mpr hsupport.2)]
      with n hzn
    let g : Y n → X := fun p ↦ (e n p).val
    have hg : BijOn g ((fun p ↦ f (g p)) ⁻¹' {z}) (f ⁻¹' {z}) := by
      refine ⟨fun _ hp ↦ hp, (Subtype.val_injective.comp (e n).injective).injOn, ?_⟩
      intro x hx
      let v : V n := ⟨x, by rw [← SetLike.mem_coe, hz]; exact hzn hx⟩
      have hval : g ((e n).symm v) = x := congrArg Subtype.val ((e n).apply_symm_apply v)
      exact ⟨(e n).symm v, (congrArg f hval).trans (show f x = z from hx), hval⟩
    exact ⟨hg.finite_iff_finite.mpr (hc.parametrization.regular_fiber z hsupport).1,
      (congrArg Nat.cast (Nat.card_congr (hg.equiv g))).trans (hc.multiplicity z hsupport)⟩

attribute [local instance low] chartedSpacePlaneOfComplex in
/-- Construct the comparison immersions for the prescribed material cuts,
retaining all their radii and both identifications of their open parts. -/
public theorem IsExcisedMaterialSequence.exists_material_immersion_exhaustion
    {cap : E → ℝ} {R : ℕ → ℝ} {r : ℕ → E → ℝ} {K : ℕ → CompactSmoothSubsurface M ∞}
    (hseq : IsExcisedMaterialSequence Q cap H f R r K)
    (hc : HasBranchedShrinkerCuts ν Q θ G H f)
    (hcmp : ∀ n, let U := ball (0 : E) (R n) \ ⋃ q ∈ Q, closedBall q (r n q)
      OpenPartsDiffeomorphic ((K n).carrier \ (K n).ambientBoundary) (f ⁻¹' U) ∧
      OpenPartsDiffeomorphic (f ⁻¹' U) (f ⁻¹' (ball 0 (R n) \ Q))) :
    ∃ (Y : ℕ → Opens M) (V : ℕ → Opens X)
      (e : ∀ n, Diffeomorph IP IP (Y n) (V n) ∞) (i : ∀ n m, n ≤ m → Y n → Y m),
      IsMaterialImmersionExhaustion ν Q θ H f R r K Y V e i := by
  let W (n : ℕ) := ball (0 : E) (R n) \ ⋃ q ∈ Q, closedBall q (r n q)
  obtain ⟨_, _, _, _, _, hv, _⟩ :=
    hseq.window_exhaustion hc.parametrization.proper
  let Y (n : ℕ) : Opens M := ⟨(K n).carrier \ (K n).ambientBoundary, (hcmp n).1.choose⟩
  let V (n : ℕ) : Opens X := ⟨f ⁻¹' W n, hv n⟩
  have he (n : ℕ) : Nonempty (Diffeomorph IP IP (Y n) (V n) ∞) := by
    obtain ⟨_, _, h'⟩ := (hcmp n).1
    exact h'
  let e (n : ℕ) := Classical.choice (he n)
  obtain ⟨i, hi⟩ := hseq.exists_inclusions_of_diffeomorphisms hc e
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun n ↦ ((hcmp n).1.trans (hcmp n).2).symm)
  exact ⟨Y, V, e, i, hi⟩

/-- Use both comparisons from one subsequence. All later embeddings identify
the full preimages of a fixed compact set away from the exceptional values. -/
public theorem HasMatchedMaterialCuts.exists_material_immersion_exhaustion
    (h : HasMatchedMaterialCuts Q H f) (hc : HasBranchedShrinkerCuts ν Q θ G H f) :
    letI : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
    ∃ cap R r K, (∀ q ∈ Q, 0 < cap q) ∧ IsExcisedMaterialSequence Q cap H f R r K ∧
      ∃ (Y : ℕ → Opens M) (V : ℕ → Opens X)
        (e : ∀ n, Diffeomorph IP IP (Y n) (V n) ∞) (i : ∀ n m, n ≤ m → Y n → Y m),
        IsMaterialImmersionExhaustion ν Q θ H f R r K Y V e i := by
  let _ : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
  obtain ⟨cap, R, r, K, hcap, hseq, hcmp⟩ := h
  exact ⟨cap, R, r, K, hcap, hseq, hseq.exists_material_immersion_exhaustion hc hcmp⟩

end LeanGeometry.Ilmanen1995
