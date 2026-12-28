module

public import LeanGeometry.Geometry.Kahler.HolomorphicProduct
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Complex slices of a holomorphic Euclidean product

We recover holomorphicity of a constant Euclidean slice from the forward
isometry. In particular the compact factor needs no assumed Ricci sign.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter Matrix
open scoped Manifold ContDiff Topology ComplexOrder

local notation "V(" n ")" => (Fin n → ℂ)
variable {n m k : ℕ} {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]
  [ChartedSpace V(n) X] [ChartedSpace V(m) N]
  {w : ↥(closedForms n X)} {b : ↥(closedForms m N)}
  {σ : Fin n ≃ Fin k ⊕ Fin m} {φ : X ≃ₜ V(k) × N}

namespace IsHolomorphicProduct

/-- A slice of the product, expressed in the original manifold. -/
@[expose] noncomputable def slice (φ : X ≃ₜ V(k) × N) (a : V(k)) (y : N) : X :=
  φ.symm (a,y)

theorem continuous_slice (φ : X ≃ₜ V(k) × N) (a : V(k)) :
    Continuous (slice φ a) :=
  φ.symm.continuous.comp (continuous_const.prodMk continuous_id)

private theorem coord_comp_slice (φ : X ≃ₜ V(k) × N) (σ : Fin n ≃ Fin k ⊕ Fin m)
    (a : V(k)) (e : Chart n X) (g : Chart m N) {z : V(m)} (hz : z ∈ g.val.target)
    (he : slice φ a (g.val.symm z) ∈ e.val.source) :
    productCoordinates σ φ e g (e.val (slice φ a (g.val.symm z))) =
      fun i ↦ Sum.elim a z (σ i) := by
  funext i
  unfold productCoordinates
  rw [e.val.left_inv he, slice, φ.apply_symm_apply, g.val.right_inv hz]

private theorem slice_near (φ : X ≃ₜ V(k) × N) (a : V(k)) (e : Chart n X)
    (g : Chart m N) {z : V(m)} (hz : z ∈ g.val.target)
    (he : slice φ a (g.val.symm z) ∈ e.val.source) :
    ∀ᶠ y in 𝓝 z, slice φ a (g.val.symm y) ∈ e.val.source :=
  ((continuous_slice φ a).continuousAt.comp (g.val.continuousAt_symm hz)).eventually
    (e.val.open_source.eventually_mem he)

/-- Holomorphicity of the entire slice, with no inverse regularity premise. -/
theorem slice_contDiffAt (h : IsHolomorphicProduct w b σ φ) (hw : IsPositiveForm w)
    (a : V(k)) (e : Chart n X) (g : Chart m N) {z : V(m)} (hz : z ∈ g.val.target)
    (he : slice φ a (g.val.symm z) ∈ e.val.source) :
    ContDiffAt ℂ ω (e.val ∘ slice φ a ∘ g.val.symm) z := by
  let F := productCoordinates σ φ e g
  let S := e.val ∘ slice φ a ∘ g.val.symm
  let i := fun y : V(m) ↦ fun j ↦ Sum.elim a y (σ j)
  have hS : ContinuousAt S z := by
    have hc : ContinuousAt (slice φ a ∘ g.val.symm) z :=
      (continuous_slice φ a).continuousAt.comp (g.val.continuousAt_symm hz)
    exact (e.val.continuousAt he).comp (f := slice φ a ∘ g.val.symm) hc
  have hg : (φ (e.val.symm (S z))).2 ∈ g.val.source := by
    simp only [S, Function.comp_apply]
    rw [e.val.left_inv he, slice, φ.apply_symm_apply]
    exact g.val.map_target hz
  have hsz : S z ∈ e.val.target := e.val.map_source he
  obtain ⟨hF, hm⟩ := h e g (S z) hsz hg
  have hinj : Function.Injective (fderiv ℂ F (S z)).toLinearMap := by
    have hj := (hw.posDef e hsz).det_pos.ne'
    rw [hm, det_mul] at hj
    have hu := Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hj)))
    intro u v huv
    exact hu (by rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]; exact huv)
  let L := (LinearEquiv.ofBijective (fderiv ℂ F (S z)).toLinearMap
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv
  have hL : HasFDerivAt F (L : V(n) →L[ℂ] V(n)) (S z) :=
    (hF.differentiableAt (by simp)).hasFDerivAt
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hi : ContDiffAt ℂ ω i z := by
    refine contDiffAt_pi.mpr fun j ↦ ?_
    unfold i
    cases σ j with
    | inl l => exact contDiffAt_const
    | inr l => exact contDiffAt_pi.mp (contDiffAt_id (𝕜 := ℂ) (x := z)) l
  have hloc := hF.to_localInverse hL hn
  have hiz : F (S z) = i z := coord_comp_slice φ σ a e g hz he
  change ContDiffAt ℂ ω _ (F (S z)) at hloc
  rw [hiz] at hloc
  refine (hloc.comp z hi).congr_of_eventuallyEq ?_
  filter_upwards [g.val.open_target.eventually_mem hz, slice_near φ a e g hz he,
    hS.eventually (hF.hasStrictFDerivAt hL hn).eventually_left_inverse] with y hy hy' hy''
  have hiy : F (S y) = i y := coord_comp_slice φ σ a e g hy hy'
  change S y = hF.localInverse hL hn (i y)
  rw [← hiy]
  exact hy''.symm


private theorem slice_fderiv (h : IsHolomorphicProduct w b σ φ) (hw : IsPositiveForm w)
    (a : V(k)) (e : Chart n X) (g : Chart m N) {z : V(m)} (hz : z ∈ g.val.target)
    (he : slice φ a (g.val.symm z) ∈ e.val.source) (v : V(m)) :
    let S := e.val ∘ slice φ a ∘ g.val.symm
    let F := productCoordinates σ φ e g
    fderiv ℂ F (S z) (fderiv ℂ S z v) = fun i ↦ Sum.elim (0 : V(k)) v (σ i) := by
  intro S F
  have hg : (φ (e.val.symm (S z))).2 ∈ g.val.source := by
    simp only [S, Function.comp_apply]
    rw [e.val.left_inv he, slice, φ.apply_symm_apply]
    exact g.val.map_target hz
  have hF := (h e g (S z) (e.val.map_source he) hg).1
  have hS := h.slice_contDiffAt hw a e g hz he
  have hcomp : F ∘ S =ᶠ[𝓝 z] fun y i ↦ Sum.elim a y (σ i) := by
    filter_upwards [g.val.open_target.eventually_mem hz, slice_near φ a e g hz he] with y hy hy'
    exact coord_comp_slice φ σ a e g hy hy'
  have hd := (hF.differentiableAt (by simp)).hasFDerivAt.comp z
    (hS.differentiableAt (by simp)).hasFDerivAt
  have hd' := hd.congr_of_eventuallyEq hcomp.symm
  funext i
  let P : V(n) →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have hh := (P.hasFDerivAt.comp z hd').fderiv
  have hi : (P ∘ fun y : V(m) ↦ fun j ↦ Sum.elim a y (σ j)) =
      fun y : V(m) ↦ Sum.elim a y (σ i) := rfl
  rw [hi] at hh
  refine (congrArg (fun D : V(m) →L[ℂ] ℂ ↦ D v) hh.symm).trans ?_
  cases σ i with
  | inl u => simp only [Sum.elim_inl, fderiv_const_apply]; rfl
  | inr u =>
    let Q : V(m) →L[ℂ] ℂ := ContinuousLinearMap.proj u
    exact congrArg (fun D : V(m) →L[ℂ] ℂ ↦ D v) Q.fderiv

private theorem snd_fderiv (h : IsHolomorphicProduct w b σ φ)
    (e : Chart n X) (g : Chart m N) {x : V(n)} (hx : x ∈ e.val.target)
    (hg : (φ (e.val.symm x)).2 ∈ g.val.source) (u : V(n)) (i : Fin m) :
    let p := fun y ↦ g.val (φ (e.val.symm y)).2
    let F := productCoordinates σ φ e g
    fderiv ℂ p x u i = fderiv ℂ F x u (σ.symm (.inr i)) := by
  intro p F
  let P : V(n) →L[ℂ] V(m) := ContinuousLinearMap.pi fun j ↦
    ContinuousLinearMap.proj (σ.symm (.inr j))
  have hp : p = P ∘ F := by
    funext y j
    change p y j = F y (σ.symm (.inr j))
    simp only [F, productCoordinates, Equiv.apply_symm_apply, Sum.elim_inr, p]
  rw [hp, fderiv_comp x P.differentiableAt ((h e g x hx hg).1.differentiableAt (by simp)),
    P.fderiv]
  rfl

private theorem block_pairing (B : Matrix (Fin m) (Fin m) ℂ) (σ : Fin n ≃ Fin k ⊕ Fin m)
    (u : V(n)) (v : V(m)) :
    star u ⬝ᵥ (productMatrix σ B *ᵥ (fun i ↦ Sum.elim (0 : V(k)) v (σ i))) =
      star (fun i ↦ u (σ.symm (.inr i))) ⬝ᵥ (B *ᵥ v) := by
  rw [dot_mulVec_eq_sum_sum, dot_mulVec_eq_sum_sum, ← Equiv.sum_comp σ.symm]
  conv_lhs => arg 2; ext j; rw [← Equiv.sum_comp σ.symm]
  simp only [Fintype.sum_sum_type, productMatrix, submatrix_apply, Equiv.apply_symm_apply,
    Sum.elim_inl, Pi.zero_apply, Sum.elim_inr, mul_zero, fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul,
    Finset.sum_const_zero, zero_add, fromBlocks_apply₂₂, Pi.star_apply]

/-- In a tangent pairing with a slice vector, only the component of the
other vector along the second factor contributes. -/
theorem slice_pairing (h : IsHolomorphicProduct w b σ φ) (hw : IsPositiveForm w)
    (a : V(k)) (e : Chart n X) (g : Chart m N) {z : V(m)} (hz : z ∈ g.val.target)
    (he : slice φ a (g.val.symm z) ∈ e.val.source) (u : V(n)) (v : V(m)) :
    let S := e.val ∘ slice φ a ∘ g.val.symm
    let p := fun y ↦ g.val (φ (e.val.symm y)).2
    w.val e (S z) ![u,fderiv ℂ S z v] =
      b.val g z ![fderiv ℂ p (S z) u,v] := by
  intro S p
  let F := productCoordinates σ φ e g
  let J := LinearMap.toMatrix' (fderiv ℂ F (S z)).toLinearMap
  have hs : S z ∈ e.val.target := e.val.map_source he
  have hg : (φ (e.val.symm (S z))).2 ∈ g.val.source := by
    simp only [S, Function.comp_apply]
    rw [e.val.left_inv he, slice, φ.apply_symm_apply]
    exact g.val.map_target hz
  have hp : g.val (φ (e.val.symm (S z))).2 = z := by
    simp only [S, Function.comp_apply]
    rw [e.val.left_inv he, slice, φ.apply_symm_apply, g.val.right_inv hz]
  have hJ (x : V(n)) : J *ᵥ x = fderiv ℂ F (S z) x := LinearMap.toMatrix'_mulVec _ _
  have hv : J *ᵥ fderiv ℂ S z v = fun i ↦ Sum.elim (0 : V(k)) v (σ i) :=
    (hJ _).trans (h.slice_fderiv hw a e g hz he v)
  have hu : fderiv ℂ p (S z) u = fun i ↦ (J *ᵥ u) (σ.symm (.inr i)) := by
    rw [hJ]
    exact funext (h.snd_fderiv e g hs hg u)
  rw [metricMatrix_eval w e hs, (h e g (S z) hs hg).2, hp, metricMatrix_eval b g hz]
  change 2 * (star u ⬝ᵥ ((Jᴴ * productMatrix σ (metricMatrix b g z) * J) *ᵥ _)).im = _
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (star u) Jᴴ,
    ← star_mulVec, hv, block_pairing, hu]

/-- Differentiating projection after inclusion gives the identity. -/
theorem snd_slice (h : IsHolomorphicProduct w b σ φ) (hw : IsPositiveForm w)
    (a : V(k)) (e : Chart n X) (g : Chart m N) {z : V(m)} (hz : z ∈ g.val.target)
    (he : slice φ a (g.val.symm z) ∈ e.val.source) (v : V(m)) :
    let S := e.val ∘ slice φ a ∘ g.val.symm
    let p := fun y ↦ g.val (φ (e.val.symm y)).2
    fderiv ℂ p (S z) (fderiv ℂ S z v) = v := by
  intro S p
  have hs : S z ∈ e.val.target := e.val.map_source he
  have hg : (φ (e.val.symm (S z))).2 ∈ g.val.source := by
    simp only [S, Function.comp_apply]
    rw [e.val.left_inv he, slice, φ.apply_symm_apply]
    exact g.val.map_target hz
  funext i
  refine (h.snd_fderiv e g hs hg (fderiv ℂ S z v) i).trans ?_
  have hh := congrFun (h.slice_fderiv hw a e g hz he v) (σ.symm (.inr i))
  rw [Equiv.apply_symm_apply, Sum.elim_inr] at hh
  exact hh

variable [IsManifold 𝓘(ℂ, V(n)) ω X] [IsManifold 𝓘(ℂ, V(m)) ω N]

/-- Pulling Ricci back to any fixed slice gives exactly the factor Ricci form. -/
theorem slice_ricci (h : IsHolomorphicProduct w b σ φ) (hw : IsPositiveForm w)
    (hb : IsPositiveForm b) (a : V(k)) (e : Chart n X) (g : Chart m N) {z : V(m)}
    (hz : z ∈ g.val.target) (he : slice φ a (g.val.symm z) ∈ e.val.source) (u v : V(m)) :
    let S := e.val ∘ slice φ a ∘ g.val.symm
    hw.ricci.val e (S z) ![fderiv ℂ S z u, fderiv ℂ S z v] = hb.ricci.val g z ![u,v] := by
  intro S
  have hs : S z ∈ e.val.target := e.val.map_source he
  have hg : (φ (e.val.symm (S z))).2 ∈ g.val.source := by
    simp only [S, Function.comp_apply]
    rw [e.val.left_inv he, slice, φ.apply_symm_apply]
    exact g.val.map_target hz
  have hp : g.val (φ (e.val.symm (S z))).2 = z := by
    simp only [S, Function.comp_apply]
    rw [e.val.left_inv he, slice, φ.apply_symm_apply, g.val.right_inv hz]
  rw [h.ricci_apply hw hb e g hs hg, h.snd_slice hw a e g hz he u,
    h.snd_slice hw a e g hz he v]
  dsimp only
  rw [hp]

/-- Nonnegative Ricci curvature passes to the second factor. -/
theorem ricci_nonneg (h : IsHolomorphicProduct w b σ φ) (hw : IsPositiveForm w)
    (hb : IsPositiveForm b)
    (hr : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : V(n),
      0 ≤ hw.ricci.val e z ![v,Complex.I • v])
    (g : Chart m N) {z : V(m)} (hz : z ∈ g.val.target) (v : V(m)) :
    0 ≤ hb.ricci.val g z ![v,Complex.I • v] := by
  let e := achart V(n) (slice φ 0 (g.val.symm z))
  have he : slice φ 0 (g.val.symm z) ∈ e.val.source := mem_chart_source _ _
  rw [← h.slice_ricci hw hb 0 e g hz he v (Complex.I • v), map_smul]
  exact hr e _ (e.val.map_source he) _

end IsHolomorphicProduct
end LeanGeometry.Kahler
