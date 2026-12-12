module

public import LeanGeometry.GMT.QValued.DLSEnergyDecayHolder
public import Mathlib.Topology.MetricSpace.Holder
import TauCeti.Topology.MetricSpace.Holder

/-! # From local estimates to one Hölder representative

Local estimates determine a single representative on the entire open set.
Compactness of the product controls both nearby and distant pairs, including
pairs in different components of the open set.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric Filter TopologicalSpace
open scoped Topology ENNReal NNReal
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {α : ℝ} {U : Opens (Source m)} {f : Source m → Sym (Source n) Q}

private theorem holder_on_compact {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {s : Set X} (hs : IsCompact s) {g : X → Y} {a : ℝ≥0} (ha : 0 < a)
    (hl : ∀ x ∈ s, ∃ r : ℝ, 0 < r ∧ ∃ C, HolderOnWith C a g (ball x r)) :
    ∃ C, HolderOnWith C a g s := by
  have hc (x : X) (hx : x ∈ s) : ContinuousAt g x := by
    obtain ⟨r,hr,C,h⟩ := hl x hx
    exact (h.continuousOn ha).continuousAt (ball_mem_nhds x hr)
  let B (C : ℝ≥0) := {p : X × X | dist (g p.1) (g p.2) ≤ (C:ℝ) * dist p.1 p.2 ^ (a:ℝ)}
  have hm : Monotone (fun C => interior (B C)) := by
    intro C D h
    apply interior_mono
    intro p hp
    exact hp.trans (mul_le_mul_of_nonneg_right (show (C:ℝ) ≤ D from h) (Real.rpow_nonneg dist_nonneg _))
  have huv : s ×ˢ s ⊆ ⋃ C, interior (B C) := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    apply mem_iUnion.mpr
    by_cases he : x = y
    · subst y
      obtain ⟨r,hr,C,h⟩ := hl x hx
      refine ⟨C,mem_interior_iff_mem_nhds.mpr ?_⟩
      filter_upwards [continuousAt_fst.preimage_mem_nhds (ball_mem_nhds x hr),
        continuousAt_snd.preimage_mem_nhds (ball_mem_nhds x hr)] with p hp hp'
      exact h.dist_le hp hp'
    have hp := Real.rpow_pos_of_pos (dist_pos.mpr he) (a:ℝ)
    let C : ℝ≥0 := ⟨(dist (g x) (g y) + 1) / dist x y ^ (a:ℝ),by positivity⟩
    have hlt : dist (g x) (g y) < (C:ℝ) * dist x y ^ (a:ℝ) := by
      rw [show (C:ℝ) = (dist (g x) (g y) + 1) / dist x y ^ (a:ℝ) from rfl,
        div_mul_cancel₀ _ hp.ne']
      linarith
    have h₁ : ContinuousAt (fun p : X × X => dist (g p.1) (g p.2)) (x,y) :=
      ((hc x hx).comp continuousAt_fst).dist ((hc y hy).comp continuousAt_snd)
    have h₂ : ContinuousAt (fun p : X × X => (C:ℝ) * dist p.1 p.2 ^ (a:ℝ)) (x,y) :=
      continuousAt_const.mul ((continuousAt_fst.dist continuousAt_snd).rpow_const
        (Or.inr a.coe_nonneg))
    refine ⟨C,mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [h₁.tendsto.eventually_lt h₂.tendsto hlt] with p hp' using hp'.le
  obtain ⟨C,hC⟩ := (hs.prod hs).elim_directed_cover _ (fun _ => isOpen_interior)
    huv hm.directed_le
  exact ⟨C,HolderOnWith.of_dist_le fun x hx y hy =>
    @interior_subset _ _ (B C) (x,y) (hC (show (x,y) ∈ s ×ˢ s from ⟨hx,hy⟩))⟩

/-- The interior Hölder conclusion with the canonical essential representative. -/
@[expose] def DLSInteriorHolder (U : Opens (Source m))
    (f : Source m → Sym (Source n) Q) (a : ℝ≥0) : Prop :=
  f =ᵐ[volume.restrict (U : Set (Source m))] dlsEssentialRep f ∧
  ContinuousOn (dlsEssentialRep f) (U : Set (Source m)) ∧
  ∀ K : Set (Source m), IsCompact (closure K) → closure K ⊆ (U : Set (Source m)) →
    ∃ C, HolderOnWith C a (dlsEssentialRep f) K

/-- Patch the local estimates without any connectedness assumption. -/
theorem dls_interior_holder_of_local {a : ℝ≥0} (ha : 0 < a)
    (hl : ∀ x ∈ (U : Set (Source m)), ∃ r : ℝ, 0 < r ∧
      f =ᵐ[volume.restrict (ball x r)] dlsEssentialRep f ∧
      ∃ C, HolderOnWith C a (dlsEssentialRep f) (ball x r)) :
    DLSInteriorHolder U f a := by
  refine ⟨?_,?_,?_⟩
  · choose r hr he _ using fun x : U => hl x x.2
    let V (x : U) := ball (x:Source m) (r x)
    obtain ⟨T,hT,heq⟩ := isOpen_iUnion_countable V fun _ => isOpen_ball
    have hs : (U : Set (Source m)) ⊆ ⋃ x ∈ T, V x := by
      rw [heq]
      exact fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr ⟨x,hx⟩)⟩
    exact ae_restrict_of_ae_restrict_of_subset hs ((ae_restrict_biUnion_iff V hT _).mpr
      fun x _ => he x)
  · intro x hx
    obtain ⟨r,hr,_,_,h⟩ := hl x hx
    exact ((h.continuousOn ha).continuousAt (ball_mem_nhds x hr)).continuousWithinAt
  · intro K hK hKU
    obtain ⟨C,h⟩ := holder_on_compact (g:=dlsEssentialRep f) hK ha (by
      intro x hx
      obtain ⟨r,hr,_,h⟩ := hl x (hKU hx)
      exact ⟨r,hr,h⟩)
    exact ⟨C,h.mono subset_closure⟩

/-- DLS 0.9 reduced to the radial differential inequality on interior balls.
Neither a global finite-energy bound nor a regular boundary is needed. -/
theorem dls_interior_holder_of_radial_inequality [NeZero m] (hα : 0 < α)
    (h : ∀ x R, 0 < R → ball x R ⊆ (U : Set (Source m)) →
      MemMetricSobolev (ball x R) 2 f ∧ DLSRadialInequality ⟨ball x R,isOpen_ball⟩ f α) :
    DLSInteriorHolder U f ⟨α,hα.le⟩ := by
  apply dls_interior_holder_of_local hα
  intro x hx
  obtain ⟨R,hR,hsub⟩ := isOpen_iff.mp U.isOpen x hx
  obtain ⟨hf,hd⟩ := h x R hR hsub
  obtain ⟨C,hC,hh⟩ := dls_holder_of_radial_inequality m hα (half_lt_self hR)
  obtain ⟨he,hg⟩ := hh (c:=x) hf hd Subset.rfl
  exact ⟨R/2,half_pos hR,he,⟨C * Real.sqrt (dlsBallEnergy f x R),by positivity⟩,
    HolderOnWith.of_dist_le hg⟩

/-- DLS 0.9 on any open planar domain for locally minimizing functions. -/
theorem dls_theorem_0_9_planar_local [NeZero Q] [NeZero n] {V : Opens (Source 2)}
    {F : Source 2 → Sym (Source n) Q}
    (h : ∀ x R, 0 < R → ball x R ⊆ (V : Set (Source 2)) →
      IsDirMinimizing ⟨ball x R,isOpen_ball⟩ F) :
    DLSInteriorHolder V F (1 / (Q:ℝ≥0)) := by
  have hQ := NeZero.pos Q
  have ha : 0 < 1 / (Q:ℝ) := by positivity
  have he : (1 / (Q:ℝ≥0)) = ⟨1 / (Q:ℝ),ha.le⟩ := by
    apply NNReal.eq
    change ((1 / (Q:ℝ≥0) : ℝ≥0):ℝ) = 1 / (Q:ℝ)
    simp
  rw [he]
  apply dls_interior_holder_of_radial_inequality ha
  intro x R hR hx
  have hm := h x R hR hx
  exact ⟨hm.sobolev,hm.planar_radial_inequality isBounded_ball⟩

end LeanGeometry.QValued
