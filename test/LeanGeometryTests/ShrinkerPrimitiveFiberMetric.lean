module

import LeanGeometry.Geometry.Kahler.PrimitiveFiberMetric
import Mathlib.Util.AssertNoSorry

/-! # Induced fiber metric and restricted soliton form -/

open KAWA Set Function IsManifold LeanGeometry.Kahler
open scoped ContDiff Manifold Topology
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
variable {n m d : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace V(n) X] [ChartedSpace V(m) Y] [IsManifold I(n) ω X]
  {f : X → Y} {y : Y} {P : V(n) ≃L[ℂ] (V(m) × V(d))}

example (z : OpenPartialHomeomorph X V(n))
    (u : OpenPartialHomeomorph {p // f p = y} V(d)) (h : IsFiberSlice f y P z u)
    (g : Chart n X) {v : V(d)} (hv : v ∈ u.target) (hg : (u.symm v).val ∈ g.val.source) :
    ContDiffAt ℂ ω (fun t ↦ g.val (u.symm t).val) v ∧
      Injective (fderiv ℂ (fun t ↦ g.val (u.symm t).val) v) :=
  fiber_inclusion_chart z u h g hv hg
assert_no_sorry KAWA.fiber_inclusion_chart

variable [ChartedSpace V(d) {p // f p = y}] [IsManifold I(d) ω {p // f p = y}]
  (A : Chart d {p // f p = y} → OpenPartialHomeomorph X V(n))
  (hA : ∀ e, IsFiberSlice f y P (A e) e.val)
  (φ : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯)

example : ∃ ψ : C^∞⟮𝓘(ℝ, V(d)), {p // f p = y}; ℝ⟯, ψ = fiberPotential A hA φ :=
  ⟨fiberPotential A hA φ, rfl⟩
assert_no_sorry KAWA.fiberPotential

example (x : {p // f p = y}) : fiberPotential A hA φ x = φ x.val :=
  fiberPotential_apply A hA φ x
assert_no_sorry KAWA.fiberPotential_apply

example (e : Chart d {p // f p = y}) (g : Chart n X) {v : V(d)} (hv : v ∈ e.val.target)
    (hg : (e.val.symm v).val ∈ g.val.source) (a b : V(d)) :
    (ddC d {p // f p = y} (fiberPotential A hA φ)).val e v ![a,b] =
      (ddC n X φ).val g (g.val (e.val.symm v).val)
        ![fderiv ℂ (fun t ↦ g.val (e.val.symm t).val) v a,
          fderiv ℂ (fun t ↦ g.val (e.val.symm t).val) v b] :=
  ddC_fiberPotential_apply A hA φ e g hv hg a b
assert_no_sorry KAWA.ddC_fiberPotential_apply

example (Ω : PositiveVolume n X) (a : ℝ) : ∃ q : ↥(closedForms d {p // f p = y}),
    q = fiberMetric Ω A hA φ a := ⟨_, rfl⟩
assert_no_sorry KAWA.fiberMetric

example (Ω : PositiveVolume n X) {a : ℝ} (ha : a ≠ 0)
    (w : ↥(closedForms n X)) (hw : ricciVolume Ω + ddC n X φ = a • w)
    (e : Chart d {p // f p = y}) (g : Chart n X) {v : V(d)}
    (hv : v ∈ e.val.target) (hg : (e.val.symm v).val ∈ g.val.source) (u t : V(d)) :
    (fiberMetric Ω A hA φ a).val e v ![u,t] =
      w.val g (g.val (e.val.symm v).val)
        ![fderiv ℂ (fun q ↦ g.val (e.val.symm q).val) v u,
          fderiv ℂ (fun q ↦ g.val (e.val.symm q).val) v t] :=
  fiberMetric_apply Ω A hA φ ha w hw e g hv hg u t
assert_no_sorry KAWA.fiberMetric_apply

example (Ω : PositiveVolume n X) {a : ℝ} (ha : a ≠ 0)
    (w : ↥(closedForms n X)) (hw : ricciVolume Ω + ddC n X φ = a • w)
    (hpos : IsPositiveForm w) : IsPositiveForm (fiberMetric Ω A hA φ a) :=
  fiberMetric_positive Ω A hA φ ha w hw hpos
assert_no_sorry KAWA.fiberMetric_positive

example [T3Space X] {w : ↥(closedForms n X)} {a : ℝ}
    (hs : IsKahlerRicciShrinker w φ a) :
    IsPositiveForm (fiberMetric hs.positive.volume A hA φ a) :=
  shrinker_fiberMetric_positive hs A hA
assert_no_sorry KAWA.shrinker_fiberMetric_positive

example [T3Space X] {w : ↥(closedForms n X)} {a : ℝ}
    (hs : IsKahlerRicciShrinker w φ a) (e : Chart d {p // f p = y})
    (g : Chart n X) {v : V(d)} (hv : v ∈ e.val.target)
    (hg : (e.val.symm v).val ∈ g.val.source) (u t : V(d)) :
    (fiberMetric hs.positive.volume A hA φ a).val e v ![u,t] =
      w.val g (g.val (e.val.symm v).val)
        ![fderiv ℂ (fun q ↦ g.val (e.val.symm q).val) v u,
          fderiv ℂ (fun q ↦ g.val (e.val.symm q).val) v t] :=
  shrinker_fiberMetric_apply hs A hA e g hv hg u t
assert_no_sorry KAWA.shrinker_fiberMetric_apply
