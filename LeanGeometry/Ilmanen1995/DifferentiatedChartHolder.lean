module

public import LeanGeometry.Ilmanen1995.ChartHolderAlgebra
public import LeanGeometry.Ilmanen1995.FrozenChartMetric
import all LeanGeometry.Ilmanen1995.ChartHolderAlgebra
import all LeanGeometry.Ilmanen1995.MixedSurfaceDifferences
import all LeanGeometry.Ilmanen1995.FrozenChartMetric
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Hölder estimates at arbitrary integer order -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set
open scoped ContDiff NNReal Topology

namespace SurfaceSchauder

open MeasureTheory
open scoped InnerProductSpace

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1,0), (0,1)] : Fin 2 → Plane)

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {a : ℝ} {f : Plane → F} {g : Plane → G} {n : ℕ} {V : Set Plane}

private noncomputable def partialAlong (v : Plane) (f : Plane → F) (x : Plane) :=
  fderiv ℝ f x v

/-- The top-order derivatives are locally Hölder on open subsets of
the chart. At positive order we retain classical differentiability. -/
private def HolderOrder (V : Set Plane) (a : ℝ) (f : Plane → F) : ℕ → Prop
  | 0 => ∀ p ∈ V, LocalHolder f p a
  | n+1 => ContDiffOn ℝ 1 f V ∧ ∀ v, HolderOrder V a (partialAlong v f) n

private theorem HolderOrder.congr (hf : HolderOrder V a f n)
    (ho : IsOpen V) {g : Plane → F} (he : EqOn g f V) :
    HolderOrder V a g n := by
  induction n generalizing f g with
  | zero =>
    rw [HolderOrder] at hf ⊢
    exact fun p hp ↦ (hf p hp).congr (he.eventuallyEq_of_mem (ho.mem_nhds hp))
  | succ n ih =>
    rw [HolderOrder] at hf ⊢
    refine ⟨hf.1.congr he,fun v ↦ ih (hf.2 v) ?_⟩
    intro x hx
    exact congrArg (fun l : Plane →L[ℝ] F ↦ l v)
      (he.eventuallyEq_of_mem (ho.mem_nhds hx)).fderiv_eq

private theorem HolderOrder.lower (hf : HolderOrder V a f (n+1))
    (ho : IsOpen V) (ha : 0 < a) (ha' : a ≤ 1) : HolderOrder V a f n := by
  induction n generalizing f with
  | zero =>
    rw [show (0:ℕ)+1 = 1 from rfl] at hf
    rw [HolderOrder.eq_def] at hf
    rw [HolderOrder]
    exact fun x hx ↦ localHolder_of_c1 (hf.1.contDiffAt (ho.mem_nhds hx)) ha ha'
  | succ n ih =>
    rw [HolderOrder] at hf ⊢
    exact ⟨hf.1,fun v ↦ ih (hf.2 v)⟩

private theorem HolderOrder.c1 (hf : HolderOrder V a f (n+1)) :
    ContDiffOn ℝ 1 f V := by rw [HolderOrder] at hf; exact hf.1

private theorem HolderOrder.direction (hf : HolderOrder V a f (n+1)) (v : Plane) :
    HolderOrder V a (partialAlong v f) n := by rw [HolderOrder] at hf; exact hf.2 v

private theorem HolderOrder.pair (hf : HolderOrder V a f n) (hg : HolderOrder V a g n)
    (ho : IsOpen V) (ha : 0 < a) :
    HolderOrder V a (fun x ↦ (f x,g x)) n := by
  induction n generalizing f g with
  | zero =>
    rw [HolderOrder] at hf hg ⊢
    exact fun p hp ↦ (hf p hp).pair (hg p hp) ha
  | succ n ih =>
    rw [HolderOrder]
    refine ⟨hf.c1.prodMk hg.c1,fun v ↦ ?_⟩
    refine (ih (hf.direction v) (hg.direction v)).congr ho ?_
    intro x hx
    have hd := ((hf.c1.contDiffAt (ho.mem_nhds hx)).differentiableAt_one.hasFDerivAt).prodMk
      (hg.c1.contDiffAt (ho.mem_nhds hx)).differentiableAt_one.hasFDerivAt
    change fderiv ℝ (fun z ↦ (f z,g z)) x v = _
    rw [hd.fderiv]
    rfl

private theorem HolderOrder.comp (hf : HolderOrder V a f n)
    (ho : IsOpen V) (ha : 0 < a) (ha' : a ≤ 1)
    {Φ : F → G} (hΦ : ∀ x ∈ V, ContDiffAt ℝ ∞ Φ (f x)) :
    HolderOrder V a (Φ ∘ f) n := by
  induction n generalizing F f Φ with
  | zero =>
    rw [HolderOrder] at hf ⊢
    exact fun p hp ↦ (hf p hp).comp ha ((hΦ p hp).of_le (by simp))
  | succ n ih =>
    rw [HolderOrder]
    constructor
    · intro x hx
      exact (((hΦ x hx).of_le (by simp : (1:ℕ∞ω) ≤ ∞)).comp x
        (hf.c1.contDiffAt (ho.mem_nhds hx))).contDiffWithinAt
    intro v
    let Ψ (y : F × F) := fderiv ℝ Φ y.1 y.2
    have hΨ (x : Plane) (hx : x ∈ V) : ContDiffAt ℝ ∞ Ψ (f x,partialAlong v f x) :=
      (((hΦ x hx).fderiv_right (m := ∞) (by simp)).comp (f x,partialAlong v f x) contDiffAt_fst).clm_apply contDiffAt_snd
    have h := (hf.lower ho ha ha').pair (hf.direction v) ho ha
    refine (ih h hΨ).congr ho ?_
    intro x hx
    change fderiv ℝ (Φ ∘ f) x v = _
    rw [fderiv_comp x ((hΦ x hx).differentiableAt (by simp))
      (hf.c1.contDiffAt (ho.mem_nhds hx)).differentiableAt_one]
    rfl

private theorem HolderOrder.fderiv_order (hf : HolderOrder V a f (n+1)) (ho : IsOpen V)
    (ha : 0 < a) (ha' : a ≤ 1) : HolderOrder V a (fderiv ℝ f) n := by
  let A := ContinuousLinearMap.smulRightL ℝ Plane F
  let Φ (y : F × F) := A (coord 0) y.1 + A (coord 1) y.2
  have hΦ : ContDiff ℝ ∞ Φ :=
    ((A (coord 0)).contDiff.comp contDiff_fst).add ((A (coord 1)).contDiff.comp contDiff_snd)
  have h := (hf.direction (frame 0)).pair (hf.direction (frame 1)) ho ha
  refine (h.comp (Φ := Φ) ho ha ha' (fun _ _ ↦ hΦ.contDiffAt)).congr ho ?_
  intro x _
  apply ContinuousLinearMap.ext
  intro v
  have he := congrArg (fderiv ℝ f x) (coord_sum v)
  rw [Fin.sum_univ_two,map_add,map_smul,map_smul] at he
  exact he.symm

private theorem HolderOrder.classical (hf : HolderOrder V a f n) (ho : IsOpen V)
    (ha : 0 < a) (ha' : a ≤ 1) : ContDiffOn ℝ n f V := by
  induction n generalizing F with
  | zero =>
    rw [HolderOrder] at hf
    simpa only [Nat.cast_zero,contDiffOn_zero] using LocalHolder.pointwise hf ha
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen ho]
    exact ⟨hf.c1.differentiableOn one_ne_zero, by simp,
      ih (hf.fderiv_order ho ha ha')⟩

private theorem HolderOrder.mk_succ (ho : IsOpen V) (ha : 0 < a) (ha' : a ≤ 1)
    (hf : ContDiffOn ℝ 1 f V) (hd : HolderOrder V a (fderiv ℝ f) n) :
    HolderOrder V a f (n+1) := by
  rw [HolderOrder]
  refine ⟨hf,fun v ↦ ?_⟩
  exact hd.comp (Φ := fun A : Plane →L[ℝ] F ↦ A v) ho ha ha'
    (fun _ _ ↦ contDiffAt_id.clm_apply contDiffAt_const)

private theorem HolderOrder.smooth (ho : IsOpen V) (ha : 0 < a) (ha' : a ≤ 1)
    (hf : ContDiff ℝ ∞ f) (n : ℕ) : HolderOrder V a f n := by
  induction n generalizing F with
  | zero =>
    rw [HolderOrder]
    exact fun _ _ ↦ localHolder_of_c1 (hf.of_le (by simp)).contDiffAt ha ha'
  | succ n ih =>
    exact HolderOrder.mk_succ ho ha ha' (hf.of_le (by simp)).contDiffOn
      (ih (hf.fderiv_right (by simp)))

private theorem HolderOrder.sub (hf : HolderOrder V a f n)
    {g : Plane → F} (hg : HolderOrder V a g n) (ho : IsOpen V)
    (ha : 0 < a) (ha' : a ≤ 1) : HolderOrder V a (fun x ↦ f x-g x) n :=
  (hf.pair hg ho ha).comp (Φ := fun z : F × F ↦ z.1 - z.2) ho ha ha'
    (fun _ _ ↦ contDiffAt_fst.sub contDiffAt_snd)

private theorem HolderOrder.mul {f g : Plane → ℝ} (hf : HolderOrder V a f n)
    (hg : HolderOrder V a g n) (ho : IsOpen V)
    (ha : 0 < a) (ha' : a ≤ 1) : HolderOrder V a (fun x ↦ f x*g x) n :=
  (hf.pair hg ho ha).comp (Φ := fun z : ℝ × ℝ ↦ z.1 * z.2) ho ha ha'
    (fun _ _ ↦ contDiffAt_fst.mul contDiffAt_snd)

private theorem HolderOrder.sum {ι : Type*} (s : Finset ι) (h : ι → Plane → F)
    (ho : IsOpen V) (ha : 0 < a) (ha' : a ≤ 1) (hh : ∀ i, HolderOrder V a (h i) n) :
    HolderOrder V a (fun x ↦ ∑ i ∈ s, h i x) n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact HolderOrder.smooth ho ha ha' contDiff_const n
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact ((hh i).pair ih ho ha).comp (Φ := fun z : F × F ↦ z.1 + z.2) ho ha ha'
      (fun _ _ ↦ contDiffAt_fst.add contDiffAt_snd)

end SurfaceSchauder

end LeanGeometry.Ilmanen1995
