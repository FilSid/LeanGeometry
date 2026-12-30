module

public import LeanGeometry.Geometry.Kahler.CircleReductionPotential
import TauCeti.Analysis.Calculus.ParametricFDeriv
import Mathlib.Tactic.Ring

/-! # Variation of the local potential in a circle reduction

In the flow coordinates of Sun–Zhang §3 the height of the section
depends on the level. The vertical derivative of the ambient potential
cancels the derivative of this height in the correction term. Commuting
the remaining level derivative with the spatial `ddC` gives the variation
of the reduced form.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Complex Filter
open scoped ContDiff Topology

variable {m : ℕ} {s : ℝ} {z : Fin m → ℂ}
local notation "V" => (Fin m → ℂ)
local notation "A" => (Fin (m + 1) → ℂ)
local notation "η" => (Pi.single 0 1 : A)

/-- A parameter derivative commutes with the local `ddC` of a jointly
`C³` family. The velocity is only prescribed at one parameter value. -/
theorem hasDerivAt_localDDC {Q : ℝ → V → ℝ} {U : V → ℝ}
    (hQ : ContDiffAt ℝ 3 (Function.uncurry Q) (s, z))
    (h : ∀ᶠ x in 𝓝 z, HasDerivAt (fun t ↦ Q t x) (U x) s) :
    HasDerivAt (fun t ↦ localDDC (Q t) z) (localDDC U z) s := by
  let α := fun p : ℝ × V ↦ dC (Fin m) (fderiv ℝ (Q p.1) p.2)
  have hD : ContDiffAt ℝ 2 (fun p : ℝ × V ↦ fderiv ℝ (Q p.1) p.2) (s, z) := by
    refine ContDiffAt.fderiv (f := fun p : ℝ × V ↦ Q p.1) (g := Prod.snd)
      (n := 3) ?_ contDiffAt_snd (by norm_num)
    exact hQ.comp (f := fun p : (ℝ × V) × V ↦ (p.1.1, p.2)) ((s, z), z)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have hα : ContDiffAt ℝ (minSmoothness ℝ 2) α (s, z) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact (dC (Fin m)).contDiff.contDiffAt.comp _ hD
  have hα' : ∀ᶠ x in 𝓝 z, HasDerivAt (fun t ↦ α (t, x)) (dC (Fin m) (fderiv ℝ U x)) s := by
    have hc : ContinuousAt (fun x : V ↦ (s, x)) z := continuousAt_const.prodMk continuousAt_id
    filter_upwards [hc.eventually (hQ.eventually (by simp)), h.eventually_nhds] with x hx hu
    have hx' : ContDiffAt ℝ (minSmoothness ℝ 2) (Function.uncurry Q) (s, x) :=
      hx.of_le (by rw [minSmoothness_of_isRCLikeNormedField]; norm_num)
    exact (dC (Fin m)).hasFDerivAt.comp_hasDerivAt s
      (hx'.hasDerivAt_fderiv_slice_of_eventually_hasDerivAt hu)
  let L := ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ V ℝ (n := 1)
  exact L.hasFDerivAt.comp_hasDerivAt s
    (hα.hasDerivAt_fderiv_slice_of_eventually_hasDerivAt
      (W := fun x ↦ dC (Fin m) (fderiv ℝ U x)) hα')

/-- The zero-angle section of level `s` with height `y (s,z)`. -/
@[expose] noncomputable def circleReductionFamily (y : ℝ × V → ℝ) (s : ℝ) : V → A :=
  circleReductionSection (fun x ↦ y (s, x))

/-- The potential in the flow chart, with the level-dependent correction. -/
@[expose] noncomputable def circleReductionPotential (a : ℝ) (P : A → ℝ)
    (y : ℝ × V → ℝ) (s : ℝ) : V → ℝ :=
  P ∘ circleReductionFamily y s + (2 * a * s) • (fun x ↦ y (s, x))

variable {y : ℝ × (Fin m → ℂ) → ℝ} {P : (Fin (m + 1) → ℂ) → ℝ}

private theorem family_eq (y : ℝ × V → ℝ) (s : ℝ) (z : V) :
    circleReductionFamily y s z =
      y (s, z) • (I • η) + circleReductionSection 0 z := by
  funext i
  unfold circleReductionFamily
  refine Fin.cases ?_ (fun k ↦ ?_) i
  · simp [real_smul, mul_comm]
  · simp

/-- Joint regularity of the sections in the level and transverse position. -/
theorem contDiffAt_circleReductionFamily {r : ℕ∞ω} (hy : ContDiffAt ℝ r y (s, z)) :
    ContDiffAt ℝ r (Function.uncurry (circleReductionFamily y)) (s, z) := by
  change ContDiffAt ℝ r (fun p : ℝ × V ↦ circleReductionFamily y p.1 p.2) (s, z)
  simp only [family_eq]
  exact (hy.smul (contDiffAt_const (c := I • η))).add
    ((contDiffAt_circleReductionSection (y := 0) contDiffAt_const).comp (s, z) contDiffAt_snd)

/-- The corrected potential has the joint regularity of the input data. -/
theorem contDiffAt_circleReductionPotential (a : ℝ) {r : ℕ∞ω} (hy : ContDiffAt ℝ r y (s, z))
    (hP : ContDiffAt ℝ r P (circleReductionFamily y s z)) :
    ContDiffAt ℝ r (Function.uncurry (circleReductionPotential a P y)) (s, z) :=
  (hP.comp (s, z) (contDiffAt_circleReductionFamily hy)).add
    ((contDiffAt_const (c := 2 * a) |>.mul contDiffAt_fst).mul hy)

/-- The level derivative of the section is purely vertical. -/
theorem hasDerivAt_circleReductionFamily (hy : DifferentiableAt ℝ y (s, z)) :
    HasDerivAt (fun t ↦ circleReductionFamily y t z)
      (deriv (fun t ↦ y (t, z)) s • (I • η)) s := by
  have h : DifferentiableAt ℝ (fun t ↦ y (t, z)) s :=
    hy.comp s (differentiableAt_id.prodMk (differentiableAt_const z))
  simp only [family_eq]
  exact (h.hasDerivAt.smul_const (I • η)).add_const _

/-- The height derivative cancels between the ambient potential and its
correction, leaving twice the scaled height. -/
theorem hasDerivAt_circleReductionPotential (a : ℝ)
    (hy : DifferentiableAt ℝ y (s, z))
    (hP : DifferentiableAt ℝ P (circleReductionFamily y s z))
    (hd : fderiv ℝ P (circleReductionFamily y s z) (I • η) = -(2 * a * s)) :
    HasDerivAt (fun t ↦ circleReductionPotential a P y t z) (2 * a * y (s, z)) s := by
  have h : DifferentiableAt ℝ (fun t ↦ y (t, z)) s :=
    hy.comp s (differentiableAt_id.prodMk (differentiableAt_const z))
  have hp := hP.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_circleReductionFamily hy)
  have he := hp.add (((hasDerivAt_id' s).const_mul (2 * a)).mul h.hasDerivAt)
  rw [map_smul, hd, smul_eq_mul] at he
  convert he using 1
  · rfl
  · ring


/-- Variation of the local complex Hessian of the corrected potential.
The vertical derivative is prescribed only along the given level. -/
theorem hasDerivAt_localDDC_circleReductionPotential (a : ℝ)
    (hy : ContDiffAt ℝ 3 y (s, z)) (hP : ContDiffAt ℝ 3 P (circleReductionFamily y s z))
    (hd : ∀ᶠ x in 𝓝 z, fderiv ℝ P (circleReductionFamily y s x) (I • η) = -(2 * a * s)) :
    HasDerivAt (fun t ↦ localDDC (circleReductionPotential a P y t) z)
      ((2 * a) • localDDC (fun x ↦ y (s, x)) z) s := by
  rw [show (2 * a) • localDDC (fun x ↦ y (s, x)) z =
      localDDC ((2 * a) • (fun x ↦ y (s, x))) z from
    (extDeriv_dC_smul (2 * a) (fun x ↦ y (s, x)) z).symm]
  apply hasDerivAt_localDDC (contDiffAt_circleReductionPotential a hy hP)
  have hc : ContinuousAt (fun x : V ↦ (s, x)) z := continuousAt_const.prodMk continuousAt_id
  have hs : ContinuousAt (circleReductionFamily y s) z :=
    (contDiffAt_circleReductionFamily hy).continuousAt.comp hc
  filter_upwards [hc.eventually (hy.eventually (by simp)), hs.eventually (hP.eventually
    (by simp)), hd] with x hx hpx hdx
  exact hasDerivAt_circleReductionPotential a (hx.differentiableAt (by simp))
    (hpx.differentiableAt (by simp)) hdx

/-- The normalized reduced form varies by twice the complex Hessian of
the height. The scale only needs to be nonzero. -/
theorem hasDerivAt_circleReductionForm {a : ℝ} (ha : a ≠ 0)
    (hy : ContDiffAt ℝ 3 y (s, z)) (hP : ContDiffAt ℝ 3 P (circleReductionFamily y s z))
    (hd : ∀ᶠ x in 𝓝 z, fderiv ℝ P (circleReductionFamily y s x) (I • η) = -(2 * a * s)) :
    HasDerivAt (fun t ↦ a⁻¹ • localDDC (circleReductionPotential a P y t) z)
      ((2 : ℝ) • localDDC (fun x ↦ y (s, x)) z) s := by
  have h := (hasDerivAt_localDDC_circleReductionPotential a hy hP hd).const_smul a⁻¹
  rw [smul_smul, mul_comm 2 a, inv_mul_cancel_left₀ ha] at h
  exact h

/-- In a flow chart where `ddC P = a • w`, the pullback of the ambient form
by the level sections has derivative `2 • ddC y`. The ambient identity
is needed only along the curve of evaluation points. -/
theorem hasDerivAt_circleReductionPullback {a : ℝ} (ha : a ≠ 0)
    (hy : ContDiffAt ℝ 3 y (s, z)) (hP : ContDiffAt ℝ 3 P (circleReductionFamily y s z))
    (hd : ∀ᶠ t in 𝓝 s, ∀ᶠ x in 𝓝 z,
      fderiv ℝ P (circleReductionFamily y t x) η = 0 ∧
      fderiv ℝ P (circleReductionFamily y t x) (I • η) = -(2 * a * t))
    (w : A → A [⋀^Fin 2]→L[ℝ] ℝ)
    (hw : ∀ᶠ t in 𝓝 s, localDDC P (circleReductionFamily y t z) =
      a • w (circleReductionFamily y t z)) :
    HasDerivAt (fun t ↦ (w (circleReductionFamily y t z)).compContinuousLinearMap
      (fderiv ℝ (circleReductionFamily y t) z))
      ((2 : ℝ) • localDDC (fun x ↦ y (s, x)) z) s := by
  apply (hasDerivAt_circleReductionForm ha hy hP
    (hd.self_of_nhds.mono fun _ hx ↦ hx.2)).congr_of_eventuallyEq
  have hc : ContinuousAt (fun t : ℝ ↦ (t, z)) s := continuousAt_id.prodMk continuousAt_const
  have hs : ContinuousAt (fun t ↦ circleReductionFamily y t z) s :=
    (contDiffAt_circleReductionFamily hy).continuousAt.comp (f := fun t ↦ (t, z)) hc
  filter_upwards [hc.eventually (hy.eventually (by simp)), hs.eventually (hP.eventually
    (by simp)), hd, hw] with t ht hpt hdt hwt
  have hyt : ContDiffAt ℝ 2 (fun x ↦ y (t, x)) z :=
    (ht.of_le (by norm_num)).comp (f := fun x ↦ (t, x)) z
      (contDiffAt_const.prodMk contDiffAt_id)
  have he : localDDC (circleReductionPotential a P y t) z =
      (localDDC P (circleReductionFamily y t z)).compContinuousLinearMap
        (fderiv ℝ (circleReductionFamily y t) z) :=
    localDDC_circleReductionSection (2 * a * t) hyt (hpt.of_le (by norm_num)) hdt
  rw [he, hwt]
  exact (inv_smul_smul₀ ha ((w (circleReductionFamily y t z)).compContinuousLinearMap
    (fderiv ℝ (circleReductionFamily y t) z))).symm

end LeanGeometry.Kahler
