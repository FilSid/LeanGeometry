module

public import LeanGeometry.Geometry.Kahler.HolomorphicProduct
import LeanGeometry.Geometry.Kahler.CompactFactor
import Mathlib.Topology.Algebra.Module.Equiv.Pi

/-! # A compact immersed fiber fills a slice of a Kähler product

The full product differential is invertible by positivity of the source
metric. Thus a compact connected holomorphically immersed manifold of
the complementary dimension projects onto the entire second factor.
This applies to the inclusion of a regular fiber.
-/

public section
namespace LeanGeometry.Kahler.IsHolomorphicProduct

open KAWA Matrix Function Set
open scoped Manifold ContDiff ComplexOrder

local notation "V(" n ")" => (Fin n → ℂ)
local notation "I(" n ")" => 𝓘(ℂ, V(n))
variable {n d m : ℕ} {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]
  [ChartedSpace V(n) X] [ChartedSpace V(m) N]
  {w : ↥(closedForms n X)} {b : ↥(closedForms m N)}
  {σ : Fin n ≃ Fin d ⊕ Fin m} {φ : X ≃ₜ V(d) × N}

private noncomputable def splitBlocks (σ : Fin n ≃ Fin d ⊕ Fin m) :
    V(n) ≃L[ℂ] (V(d) × V(m)) :=
  (ContinuousLinearEquiv.piCongrLeft ℂ (fun _ ↦ ℂ) σ.symm).symm.trans
    (ContinuousLinearEquiv.sumPiEquivProdPi ℂ (Fin d) (Fin m) (fun _ ↦ ℂ))

private theorem splitBlocks_comp (σ : Fin n ≃ Fin d ⊕ Fin m)
    (φ : X ≃ₜ V(d) × N) (e : Chart n X) (g : Chart m N) :
    (fun z ↦ ((φ (e.val.symm z)).1, g.val (φ (e.val.symm z)).2)) =
      splitBlocks σ ∘ productCoordinates σ φ e g := by
  funext z
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · change (φ (e.val.symm z)).1 i = productCoordinates σ φ e g z (σ.symm (.inl i))
    rw [productCoordinates, Equiv.apply_symm_apply, Sum.elim_inl]
  · change g.val (φ (e.val.symm z)).2 i = productCoordinates σ φ e g z (σ.symm (.inr i))
    rw [productCoordinates, Equiv.apply_symm_apply, Sum.elim_inr]

/-- The chart description of a product gives an analytic map in the manifold models. -/
theorem contMDiff (h : IsHolomorphicProduct w b σ φ) :
    ContMDiff I(n) (I(d).prod I(m)) ω φ := by
  intro x
  let e := achart V(n) x
  let g := achart V(m) (φ x).2
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hg : (φ (e.val.symm (e.val x))).2 ∈ g.val.source := by
    rw [e.val.left_inv hx]
    exact mem_chart_source _ _
  rw [contMDiffAt_iff, ModelWithCorners.range_eq_univ, contDiffWithinAt_univ]
  refine ⟨φ.continuous.continuousAt, ?_⟩
  change ContDiffAt ℂ ω (fun z ↦ ((φ (e.val.symm z)).1, g.val (φ (e.val.symm z)).2)) (e.val x)
  rw [splitBlocks_comp σ φ e g]
  exact (splitBlocks σ).contDiff.contDiffAt.comp _ (h e g _ (e.val.map_source hx) hg).1

/-- Positivity of the source metric makes the complex product differential
bijective at every point. -/
theorem bijective_mfderiv (h : IsHolomorphicProduct w b σ φ)
    (hw : IsPositiveForm w) (x : X) :
    Bijective (mfderiv I(n) (I(d).prod I(m)) φ x) := by
  let e := achart V(n) x
  let g := achart V(m) (φ x).2
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hg : (φ (e.val.symm (e.val x))).2 ∈ g.val.source := by
    rw [e.val.left_inv hx]
    exact mem_chart_source _ _
  let D := fderiv ℂ (productCoordinates σ φ e g) (e.val x)
  obtain ⟨hF, hm⟩ := h e g _ (e.val.map_source hx) hg
  have hj := (hw.posDef e (e.val.map_source hx)).det_pos.ne'
  rw [hm, det_mul] at hj
  have hu := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hj)))
  have hi : Injective D.toLinearMap := by
    intro u v huv
    exact hu (by rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]; exact huv)
  rw [mfderiv, ite_eq_left ((h.contMDiff x).mdifferentiableAt (by simp)),
    ModelWithCorners.range_eq_univ, fderivWithin_univ]
  change Bijective (fderiv ℂ (fun z ↦ ((φ (e.val.symm z)).1, g.val (φ (e.val.symm z)).2))
    (e.val x))
  rw [splitBlocks_comp σ φ e g, ((splitBlocks σ).hasFDerivAt.comp _
    (hF.differentiableAt (by simp)).hasFDerivAt).fderiv]
  exact (splitBlocks σ).bijective.comp (show Bijective D.toLinearMap from
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace V(m) F]
  [IsManifold I(m) ω F] [IsManifold I(m) ω N]
  [CompactSpace F] [ConnectedSpace F] [PreconnectedSpace X] [T2Space N] {ι : F → X}

/-- A compact connected holomorphic immersion into the total space of
complementary dimension fills an entire slice of the product. -/
theorem compact_factor_of_injective_mfderiv (h : IsHolomorphicProduct w b σ φ)
    (hw : IsPositiveForm w) (hι : ContMDiff I(m) I(n) ω ι)
    (hi : ∀ x, Injective (mfderiv I(m) I(n) ι x)) :
    (∃ z, range (φ ∘ ι) = {z} ×ˢ (univ : Set N)) ∧ CompactSpace N := by
  have : PreconnectedSpace N :=
    (Prod.snd_surjective.comp φ.surjective).denseRange.preconnectedSpace
      (continuous_snd.comp φ.continuous)
  have hφι := h.contMDiff.comp hι
  refine LeanGeometry.Kahler.compact_factor_of_immersion (hφι.fst.mdifferentiable (by simp))
    hφι.snd (fun x ↦ ?_)
  change Injective (mfderiv I(m) (I(d).prod I(m)) (φ ∘ ι) x)
  rw [mfderiv_comp x ((h.contMDiff (ι x)).mdifferentiableAt (by simp))
    ((hι x).mdifferentiableAt (by simp))]
  exact (h.bijective_mfderiv hw (ι x)).injective.comp (hi x)

/-- The chart form of the immersion criterion applies directly to the
inclusion of a regular fiber with its induced complex atlas. -/
theorem compact_factor_of_immersion (h : IsHolomorphicProduct w b σ φ)
    (hw : IsPositiveForm w) (hι : Continuous ι)
    (hi : ∀ (g : Chart m F) (e : Chart n X) z, z ∈ g.val.target →
      ι (g.val.symm z) ∈ e.val.source →
      let j := e.val ∘ ι ∘ g.val.symm
      ContDiffAt ℂ ω j z ∧ Injective (fderiv ℂ j z)) :
    (∃ z, range (φ ∘ ι) = {z} ×ˢ (univ : Set N)) ∧ CompactSpace N := by
  have hc (x : F) :
      let g := achart V(m) x
      let e := achart V(n) (ι x)
      let j := e.val ∘ ι ∘ g.val.symm
      ContDiffAt ℂ ω j (g.val x) ∧ Injective (fderiv ℂ j (g.val x)) := by
    intro g e j
    have hx : x ∈ g.val.source := mem_chart_source _ _
    apply hi g e _ (g.val.map_source hx)
    rw [g.val.left_inv hx]
    exact mem_chart_source _ _
  have hι' : ContMDiff I(m) I(n) ω ι := by
    intro x
    rw [contMDiffAt_iff, ModelWithCorners.range_eq_univ, contDiffWithinAt_univ]
    exact ⟨hι.continuousAt, (hc x).1⟩
  refine h.compact_factor_of_injective_mfderiv hw hι' fun x ↦ ?_
  rw [mfderiv, ite_eq_left ((hι' x).mdifferentiableAt (by simp)),
    ModelWithCorners.range_eq_univ, fderivWithin_univ]
  exact (hc x).2

end LeanGeometry.Kahler.IsHolomorphicProduct
