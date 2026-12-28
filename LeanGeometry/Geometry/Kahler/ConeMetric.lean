module

public import LeanGeometry.Geometry.Kahler.ConeRegular
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The warped metric of the radial chart

At radius r, the angular vectors are tangent to the level 2f = 1.
We evaluate the differential of the ambient map (r,p) ↦ Φ(log r,p)
on these directions and on an arbitrary radial component. This treats
the metric on the smooth locus and makes no extension claim at the vertex.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Complex Filter
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)

private theorem scale_add_left (A : V [⋀^Fin 2]→L[ℝ] ℝ) (x u v : V) (a : ℝ) :
    A ![a • x + u, I • v] = a * A ![x, I • v] + A ![u, I • v] := by
  change A.curryLeft (a • x + u) ![I • v] = _
  rw [map_add, map_smul, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rfl

private theorem pairing_symm (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (u v : V) :
    w.val e z ![u, I • v] = w.val e z ![v, I • u] := by
  obtain ⟨A,hA,ha⟩ := (w.property.2.1 e z hz).2.2
  rw [ha, ha, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, I_mul_im, I_mul_im, ← star_hermitian_pairing hA,
    Complex.star_def, conj_re]

private theorem radial_pairing (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (x u v : V)
    {r : ℝ} (hr : 0 < r) (a b : ℝ) (hxx : w.val e z ![x, I • x] = r ^ 2)
    (hu : w.val e z ![x, I • u] = 0) (hv : w.val e z ![x, I • v] = 0) :
    w.val e z ![(a / r) • x + u, I • ((b / r) • x + v)] =
      a * b + w.val e z ![u, I • v] := by
  rw [scale_add_left, pairing_symm e hz x, scale_add_left, hxx, pairing_symm e hz v x,
    hv, pairing_symm e hz u, scale_add_left, hu, pairing_symm e hz v u]
  field_simp
  ring

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}

/-- For a holomorphic map scaling a global potential, both the real differential
and the Kähler form scale by the very same factor under pullback. -/
theorem pullback_eq_smul_of_potential (hp : ddC n X f = w) (P : X → X) (hc : Continuous P)
    {c : ℝ} (he : ∀ x, f (P x) = c * f x)
    (e q : Chart n X) {z : V} (hz : z ∈ e.val.target) (hx : P (e.val.symm z) ∈ q.val.source)
    (hh : ContDiffAt ℂ 2 (q.val ∘ P ∘ e.val.symm) z) :
    let F := q.val ∘ P ∘ e.val.symm
    (∀ u, fderiv ℝ (f ∘ q.val.symm) (F z) (fderiv ℂ F z u) =
      c * fderiv ℝ (f ∘ e.val.symm) z u) ∧
    (∀ u v, w.val q (F z) ![fderiv ℂ F z u, fderiv ℂ F z v] = c * w.val e z ![u,v]) := by
  intro F
  have ht : F z ∈ q.val.target := q.val.map_source hx
  have hg : ContDiffAt ℝ 2 (f ∘ q.val.symm) (F z) :=
    (smooth_in_chart f q ht).of_le (by simp)
  have heq : (f ∘ q.val.symm) ∘ F =ᶠ[𝓝 z] c • (f ∘ e.val.symm) := by
    filter_upwards [(hc.continuousAt.comp (e.val.continuousAt_symm hz)).eventually
      (q.val.open_source.eventually_mem hx)] with y hy
    change P (e.val.symm y) ∈ q.val.source at hy
    simp only [F, Function.comp_apply, q.val.left_inv hy, he, Pi.smul_apply, smul_eq_mul]
  constructor
  · intro u
    have hF := (hh.differentiableAt two_ne_zero).hasFDerivAt.restrictScalars ℝ
    have h := heq.fderiv_eq (𝕜 := ℝ)
    rw [((hg.differentiableAt two_ne_zero).hasFDerivAt.comp z hF).fderiv,
      fderiv_const_smul_field] at h
    exact DFunLike.congr_fun h u
  · intro u v
    rw [← hp, ddC_apply _ q ht, ddC_apply _ e hz, ← extDeriv_dC_comp_complex hg hh u v]
    have h := localDDC_congr heq
    unfold localDDC at h
    rw [h, extDeriv_dC_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul]


open Real in
private theorem radial_derivative {r : ℝ} (hr : 0 < r) {z Z : V} {A : ℝ → V → V}
    (ht : HasDerivAt (fun t ↦ A t z) Z (Real.log r))
    (hz : DifferentiableAt ℂ (A (Real.log r)) z)
    (ha : DifferentiableAt ℝ (Function.uncurry A) (Real.log r,z))
    (a : ℝ) (u : V) :
    fderiv ℝ (fun p : ℝ × V ↦ A (Real.log p.1) p.2) (r,z) (a,u) =
      (a / r) • Z + fderiv ℂ (A (Real.log r)) z u := by
  let F (p : ℝ × V) := A (Real.log p.1) p.2
  have hd : DifferentiableAt ℝ F (r,z) := ha.comp (r,z)
    (f := fun p : ℝ × V ↦ (Real.log p.1,p.2))
    ((differentiableAt_fst.log hr.ne').prodMk differentiableAt_snd)
  let L := fderiv ℝ F (r,z)
  have h₁ : L (1,0) = r⁻¹ • Z := by
    have h := (hd.hasFDerivAt.comp r (hasFDerivAt_prodMk_left (𝕜 := ℝ) r z)).hasDerivAt
    exact h.unique (ht.scomp r (Real.hasDerivAt_log hr.ne'))
  have h₂ : L (0,u) = fderiv ℂ (A (Real.log r)) z u := by
    have h := hd.hasFDerivAt.comp z (hasFDerivAt_prodMk_right (𝕜 := ℝ) r z)
    exact DFunLike.congr_fun (h.unique (hz.hasFDerivAt.restrictScalars ℝ)) u
  change L (a,u) = _
  have h : (a,u) = a • ((1 : ℝ),(0 : V)) + (0,u) := by
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, smul_zero, Prod.mk_add_mk, add_zero, zero_add]
  rw [h, map_add, map_smul, h₁, h₂, smul_smul, div_eq_mul_inv]

/-- The metric in the radial coordinates of `IsPositiveForm.radial_homeomorph`
is dr² + r²gΣ. Here x = e⁻¹(z) has radius one and u,v belong to the kernel
of df there. The left side is the pullback by the differential of the
actual radial map, in the target chart q. -/
theorem IsPositiveForm.radial_metric (hw : IsPositiveForm w) (Φ : Flow ℝ X)
    (hp : ddC n X f = w) (hen : ∀ x, hw.gradientSq f x = 2 * f x)
    (hflow : ∀ x t (e : Chart n X), Φ t x ∈ e.val.source →
      HasDerivAt (fun s ↦ e.val (Φ s x)) (hw.chartGradient f e (e.val (Φ t x))) t)
    (e q : Chart n X) {z : V} (hz : z ∈ e.val.target) (hunit : 2 * f (e.val.symm z) = 1)
    {r : ℝ} (hr : 0 < r) (hx : Φ (Real.log r) (e.val.symm z) ∈ q.val.source)
    (hh : ContDiffAt ℂ 2 (q.val ∘ Φ (Real.log r) ∘ e.val.symm) z)
    (ha : DifferentiableAt ℝ (fun p : ℝ × V ↦ q.val (Φ p.1 (e.val.symm p.2))) (Real.log r,z))
    (a b : ℝ) (u v : V) (hu : fderiv ℝ (f ∘ e.val.symm) z u = 0)
    (hv : fderiv ℝ (f ∘ e.val.symm) z v = 0) :
    let F := fun p : ℝ × V ↦ q.val (Φ (Real.log p.1) (e.val.symm p.2))
    let L := fderiv ℝ F (r,z)
    w.val q (F (r,z)) ![L (a,u), I • L (b,v)] =
      a * b + r ^ 2 * w.val e z ![u, I • v] := by
  intro F L
  let A := fun t ↦ q.val ∘ Φ t ∘ e.val.symm
  let T := fderiv ℂ (A (Real.log r)) z
  let Z := hw.chartGradient f q (F (r,z))
  have hs (x : X) : f (Φ (Real.log r) x) = r ^ 2 * f x := by
    rw [(hw.potential_flow Φ hen hflow).2, two_mul, Real.exp_add, Real.exp_log hr, sq]
  have hc : Continuous (Φ (Real.log r)) := Φ.continuous continuous_const continuous_id
  obtain ⟨hdf,hw'⟩ := pullback_eq_smul_of_potential hp _ hc hs e q hz hx hh
  have hd (c : ℝ) (y : V) : L (c,y) = (c / r) • Z + T y :=
    radial_derivative (A := A) hr (hflow _ _ q hx) (hh.differentiableAt two_ne_zero) ha c y
  have ht : F (r,z) ∈ q.val.target := q.val.map_source hx
  have he : w.val q (F (r,z)) ![Z, I • Z] = r ^ 2 := by
    rw [← hw.gradientSq_apply f q ht, hen]
    change 2 * f (q.val.symm (q.val (Φ (Real.log r) (e.val.symm z)))) = _
    rw [q.val.left_inv hx, hs, mul_left_comm, hunit, mul_one]
  have horth (y : V) (hy : fderiv ℝ (f ∘ e.val.symm) z y = 0) :
      w.val q (F (r,z)) ![Z, I • T y] = 0 := by
    rw [hw.chartGradient_pairing f q ht]
    exact (hdf y).trans (by rw [hy, mul_zero])
  rw [hd, hd, radial_pairing q ht Z (T u) (T v) hr a b he (horth u hu) (horth v hv),
    ← map_smul T I v]
  exact congrArg (a * b + ·) (hw' u (I • v))

end LeanGeometry.Kahler
