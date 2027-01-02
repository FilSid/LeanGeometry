module

public import LeanGeometry.Ilmanen1995.PunctureRemovalSubsurfacePush
import all LeanGeometry.Ilmanen1995.PunctureRemovalSubsurfacePush
import LeanGeometry.Ilmanen1995.RegularComplementaryCut
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! # The compact excised material slice and its open part

Ilmanen (1995), §4, Theorem 1(iii), pp. 21 and 24. The compact surface includes the
outer and inner spherical levels. Removing its manifold boundary gives the preimage
of the open outer ball with the closed inner balls removed.
-/

namespace LeanGeometry.Ilmanen1995

open Metric Set
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One defining function records both the closed and the strict sublevel. -/
private def HasRegularSublevel (K U : Set M) : Prop :=
  ∃ f : M → ℝ, ContMDiff IP IR ∞ f ∧
    (∀ x, f x ≤ 0 ↔ x ∈ K) ∧ (∀ x, f x < 0 ↔ x ∈ U) ∧
    ∀ x, f x = 0 → mvfderiv IP f x ≠ 0

/-- If the second closed sublevel lies in the first strict one, the product changes
sign exactly across the two disjoint levels, and has a nonzero derivative on each. -/
private theorem HasRegularSublevel.sdiff {K U L V : Set M}
    (h : HasRegularSublevel K U) (h' : HasRegularSublevel L V) (hL : L ⊆ U) :
    HasRegularSublevel (K \ V) (U \ L) := by
  obtain ⟨f, hf, hK, hU, hdf⟩ := h
  obtain ⟨g, hg, hgL, hV, hdg⟩ := h'
  have hsep (x : M) (hx : g x ≤ 0) : f x < 0 :=
    (hU x).mpr (hL ((hgL x).mp hx))
  refine ⟨f * g, hf.mul hg, ?_, ?_, ?_⟩
  · intro x
    rw [Pi.mul_apply, mul_nonpos_iff, mem_sdiff, ← hK, ← hV, not_lt]
    exact or_iff_right fun ⟨h₁, h₂⟩ ↦ (hsep x h₂).not_ge h₁
  · intro x
    rw [Pi.mul_apply, mul_neg_iff, mem_sdiff, ← hU, ← hgL, not_le]
    exact or_iff_right fun ⟨h₁, h₂⟩ ↦ (hsep x h₂.le).not_ge h₁.le
  · intro x hx
    rw [mvfderiv_mul (hf.mdifferentiable (by simp) x) (hg.mdifferentiable (by simp) x)]
    rcases mul_eq_zero.mp hx with h₁ | h₂
    · rw [h₁, zero_smul, zero_add]
      exact smul_ne_zero (fun he ↦ (hsep x he.le).ne h₁) (hdf x h₁)
    · rw [h₂, zero_smul, add_zero]
      exact smul_ne_zero (hsep x h₂.le).ne (hdg x h₂)

private theorem hasRegularSublevel_ball {F : M → E} (hF : ContMDiff IP 𝓘(ℝ, E) ∞ F)
    {q : E} {r : ℝ} (hr : 0 < r)
    (hreg : ∀ x, dist (F x) q ^ 2 = r ^ 2 →
      mvfderiv IP (fun w ↦ dist (F w) q ^ 2) x ≠ 0) :
    HasRegularSublevel (F ⁻¹' Metric.closedBall q r) (F ⁻¹' Metric.ball q r) := by
  have hρ : ContMDiff IP IR ∞ (fun x ↦ dist (F x) q ^ 2) := by
    simp only [dist_eq_norm]
    exact ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contMDiff.comp hF
  refine ⟨(fun x ↦ dist (F x) q ^ 2) - (fun _ ↦ r ^ 2), hρ.sub contMDiff_const,
    ?_, ?_, ?_⟩
  · intro x
    rw [Pi.sub_apply, sub_nonpos, sq_le_sq₀ dist_nonneg hr.le]
    rfl
  · intro x
    rw [Pi.sub_apply, sub_neg, sq_lt_sq₀ dist_nonneg hr.le]
    rfl
  · intro x hx
    rw [mvfderiv_sub (hρ.mdifferentiable (by simp) x) mdifferentiableAt_const,
      mvfderiv_const, sub_zero]
    exact hreg x (sub_eq_zero.mp hx)

private theorem HasRegularSublevel.exists_compactSmoothSubsurface [IsManifold IP ∞ M]
    {K U : Set M} (h : HasRegularSublevel K U) (hK : IsCompact K) :
    ∃ P : CompactSmoothSubsurface M ∞, P.carrier = K ∧ P.carrier \ P.ambientBoundary = U := by
  obtain ⟨f, hf, hclosed, hopen, hreg⟩ := h
  have hset : {x | f x ≤ 0} = K := Set.ext hclosed
  obtain ⟨P, hP, hB⟩ := exists_compactSmoothSubsurface_of_isCompact_regular_sublevel
    (by simp) hf (hset.symm ▸ hK) hreg
  refine ⟨P, hP.trans hset, ?_⟩
  ext x
  rw [mem_sdiff, CompactSmoothSubsurface.ambientBoundary, ← hopen]
  constructor
  · rintro ⟨hx, hxB⟩
    have hle : f x ≤ 0 := by rw [hP] at hx; exact hx
    exact hle.lt_of_ne fun he ↦ hxB ⟨⟨x, hx⟩, (hB _).mpr he, rfl⟩
  · intro hx
    refine ⟨by rw [hP]; exact hx.le, ?_⟩
    rintro ⟨p, hp, rfl⟩
    exact hx.ne ((hB p).mp hp)

/-- A proper material slice cut by one regular outer sphere and finitely many disjoint
regular inner spheres. Its compact subsurface has exactly the prescribed open part. -/
public theorem exists_compactSmoothSubsurface_of_regular_excisedSlice
    [IsManifold IP ∞ M] [ProperSpace E] {F : M → E}
    (hF : ContMDiff IP 𝓘(ℝ, E) ∞ F) (hproper : IsProperMap F)
    (s : Finset E) {R : ℝ} {r : E → ℝ} (hR : 0 < R) (hr : ∀ q ∈ s, 0 < r q)
    (hinside : ∀ q ∈ s, closedBall q (r q) ⊆ ball 0 R)
    (hdisj : (s : Set E).PairwiseDisjoint (fun q ↦ closedBall q (r q)))
    (hout : ∀ x, dist (F x) 0 ^ 2 = R ^ 2 → mvfderiv IP (fun z ↦ dist (F z) 0 ^ 2) x ≠ 0)
    (hin : ∀ q ∈ s, ∀ x, dist (F x) q ^ 2 = r q ^ 2 →
      mvfderiv IP (fun z ↦ dist (F z) q ^ 2) x ≠ 0) :
    ∃ P : CompactSmoothSubsurface M ∞,
      P.carrier = F ⁻¹' (closedBall 0 R \ ⋃ q ∈ (s : Set E), ball q (r q)) ∧
      P.carrier \ P.ambientBoundary =
        F ⁻¹' (ball 0 R \ ⋃ q ∈ (s : Set E), closedBall q (r q)) := by
  apply HasRegularSublevel.exists_compactSmoothSubsurface
  · classical
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.coe_empty, biUnion_empty, biUnion_empty, sdiff_empty, sdiff_empty]
      exact hasRegularSublevel_ball hF hR hout
    | @insert q s hq ih =>
      have hq' := Finset.mem_insert_self q s
      have hsub : (s : Set E) ⊆ (↑(insert q s) : Set E) := fun p hp ↦ Finset.mem_insert_of_mem hp
      have hold := ih (fun p hp ↦ hr p (hsub hp)) (fun p hp ↦ hinside p (hsub hp))
        (hdisj.subset hsub) (fun p hp ↦ hin p (hsub hp))
      have hnew := hasRegularSublevel_ball hF (hr q hq') (hin q hq')
      rw [Finset.coe_insert, biUnion_insert, biUnion_insert, union_comm (ball q _),
        union_comm (closedBall q _), ← sdiff_sdiff, ← sdiff_sdiff,
        preimage_sdiff F (_ \ _) (ball q _), preimage_sdiff F (_ \ _) (closedBall q _)]
      apply hold.sdiff hnew
      intro x hx
      refine ⟨hinside q hq' hx, ?_⟩
      intro h
      obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp h
      have hne : q ≠ p := fun he ↦ hq (he.symm ▸ hp)
      exact disjoint_left.mp (hdisj hq' (hsub hp) hne) hx hxp
  · exact hproper.isCompact_preimage ((isCompact_closedBall _ _).diff
      (isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_ball))

end LeanGeometry.Ilmanen1995
