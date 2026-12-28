module

public import LeanGeometry.Geometry.Kahler.ConeGradient
public import LeanGeometry.Geometry.Kahler.RealMetric
public import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# Complete gradient Kähler–Ricci shrinkers

Use the form equation of Xu–Zhang Definition 2.1, with the positive scale
of their introduction. The real Riemannian length metric, the real gradient
and the Ricci form are all tied to the given closed form.
-/

public section

namespace LeanGeometry.Kahler

open KAWA Bundle
open scoped Manifold ContDiff

local notation "V(" n ")" => (Fin n → ℂ)
local notation "E(" n ")" => EuclideanSpace ℂ (Fin n)

attribute [local instance] realEuclideanModel_manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold 𝓘(ℂ, V(n)) ω X] [T3Space X]
  {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}

/-- Completeness for the Riemannian distance of ω(·,J·). A smooth metric
realizing the pairing is part of the geometric data, with no freedom to
change any of its values. -/
@[expose] def IsCompleteMetric (w : ↥(closedForms n X)) : Prop :=
  ∃ g : ContMDiffRiemannianMetric (realEuclideanModel n) ∞ E(n)
      (TangentSpace (realEuclideanModel n) : X → Type _),
    g.inner = realMetricAt w ∧
    letI : RiemannianBundle (TangentSpace (realEuclideanModel n) : X → Type _) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E(n)
        (TangentSpace (realEuclideanModel n) : X → Type _) :=
      ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
    letI : EMetricSpace X := EMetricSpace.ofRiemannianMetric (realEuclideanModel n) X
    CompleteSpace X

/-- Completeness is automatic for the compact factor. -/
theorem isCompleteMetric_of_compact [CompactSpace X] (hw : IsKahler w) :
    IsCompleteMetric w := by
  refine ⟨realMetric hw, ?_, ?_⟩
  · funext x
    exact ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦
      (realMetric_inner hw x u v).trans (realMetricAt_apply w x u v).symm
  infer_instance

/-- A complete Kähler–Ricci shrinker, in the Kähler form convention.
The potential has no chosen additive normalization. Connectedness is a
separate assumption on the ambient manifold when needed. -/
structure IsKahlerRicciShrinker (w : ↥(closedForms n X)) (f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯)
    (a : ℝ) : Prop where
  positive : IsPositiveForm w
  complete : IsCompleteMetric w
  scale_pos : 0 < a
  holomorphic : ∀ (e : Chart n X) z, z ∈ e.val.target →
    ContDiffAt ℂ ω (positive.chartGradient f e) z
  equation : positive.ricci + ddC n X f = a • w

/-- At zero potential the shrinker equation is exactly the positive
Einstein equation. This also checks that the holomorphic-gradient clause
accepts the zero field on every chart. -/
theorem isKahlerRicciShrinker_zero_iff (hw : IsPositiveForm w) (ha : 0 < a) :
    IsKahlerRicciShrinker w 0 a ↔ IsCompleteMetric w ∧ hw.ricci = a • w := by
  constructor
  · intro h
    exact ⟨h.complete, by simpa only [map_zero, add_zero] using h.equation⟩
  rintro ⟨h, he⟩
  refine ⟨hw, h, ha, ?_, by rw [map_zero, add_zero, he]⟩
  intro e z hz
  have hzero : hw.chartGradient 0 e = fun _ ↦ 0 := by
    funext y
    rw [IsPositiveForm.chartGradient, map_zero]
    change (2 : ℝ) • (w.val e y).curryLeft.inverse 0 = 0
    rw [map_zero, smul_zero]
  rw [hzero]
  exact contDiffAt_const

end LeanGeometry.Kahler
