module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleDensity
public import LeanGeometry.Bridges.Kahler.ShrinkerCircleVariation

/-! # Ricci curvature on the uniformizing charts of a circle reduction

This is the smooth part of Sun–Zhang Lemma 3.4, at any positive scale.
The pullback to a holomorphic slice has its own Hermitian volume density.
The level parameter contributes the variation of the reduced Kähler
form. The branch measure in the current equation on the coarse quotient
is a separate issue.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA Complex Filter Matrix
open scoped Manifold ContDiff Topology ComplexOrder

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 1) → ℂ) ω X] {w : ↥(closedForms (m + 1) X)}
    [MulAction Circle X] [ContinuousSMul Circle X] {hw : IsPositiveForm w}
    {u : C^∞⟮𝓘(ℝ, Fin (m + 1) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 1) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)
local notation "V" => (Fin m → ℂ)
local notation "W" => (Fin (m + 1) → ℂ)
local notation "σ₀" => circleReductionSection (fun b : V ↦ C.y (t,b))

variable {z : Fin m → ℂ}

/-- The local coefficient matrix represents the form being differentiated. -/
theorem reducedForm_apply (hz : z ∈ C.U) (v r : V) :
    C.reducedForm t z ![v,r] = 2 * (star v ⬝ᵥ (C.reducedMatrix z *ᵥ r)).im := by
  have h := (C.reducedMatrix_spec hz).2.1 v r
  let D := fderiv ℝ σ₀ z
  have hv : D ∘ ![v,r] = ![D v,D r] := by funext i; fin_cases i <;> rfl
  unfold reducedForm
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  exact (congrArg _ hv).trans h

/-- Ricci form computed on the smooth uniformizing cover. -/
@[expose] noncomputable def reducedRicci (z : V) : V [⋀^Fin 2]→L[ℝ] ℝ :=
  -localDDC (fun b ↦ Real.log (C.reducedMatrix b).det.re) z

variable [T3Space X] {f : C^∞⟮𝓘(ℝ, Fin (m + 1) → ℂ), X; ℝ⟯} {a : ℝ}
    (hs : IsKahlerRicciShrinker w f a)
    (hhol : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 1) → ℂ) 𝓘(ℂ, Fin (m + 1) → ℂ) ω
      (fun b : X ↦ g • b))
    (hf : ∀ (g : Circle) (b : X), f (g • b) = f b)
    (hm : ∀ b, hw.momentOperator f a u b = 0)

include hs hhol hf hm

/-- The restricted soliton potential, corrected by the graph height,
is a local potential for the scaled reduced form. -/
theorem localDDC_circleReductionPotential (hz : z ∈ C.U) :
    localDDC (circleReductionPotential a (pullbackReductionPotential w f C.q C.coordMap) C.y t) z =
      a • C.reducedForm t z := by
  have hp := C.section_mem_source hz
  have hP := hw.pullbackReductionPotential_smooth f C.q C.coordMap (C.coordMap_mem_target hp)
    (C.coordMap_holomorphic hp) (C.isInvertible_fderiv_coordMap hp)
  have hd : ∀ᶠ b in 𝓝 z,
      fderiv ℝ (pullbackReductionPotential w f C.q C.coordMap) (σ₀ b)
        (Pi.single 0 1 : W) = 0 ∧
      fderiv ℝ (pullbackReductionPotential w f C.q C.coordMap) (σ₀ b)
        (I • (Pi.single 0 1 : W)) = -(2 * a * t) := by
    filter_upwards [C.isOpen_U.eventually_mem hz] with b hb
    obtain ⟨h₁, h₂⟩ := C.fderiv_pullbackReductionPotential f hhol hf hm (C.section_mem_source hb)
    rw [C.level_coordMap_section hb, neg_mul, neg_mul] at h₂
    exact ⟨h₁, h₂⟩
  change localDDC ((pullbackReductionPotential w f C.q C.coordMap) ∘ σ₀ +
    (2 * a * t) • fun b : V ↦ C.y (t,b)) z = _
  rw [localDDC_circleReductionSection _ ((C.sectionHeight_smooth hz).of_le (by simp))
    (hP.of_le (by simp)) hd, hs.localDDC_pullbackReductionPotential_eq C.q C.coordMap
      (C.coordMap_mem_target hp) (C.coordMap_holomorphic hp) (C.isInvertible_fderiv_coordMap hp)]
  rfl

/-- The Ricci identity in terms of the curvature of the height metric.
It applies everywhere in the chart, even over a branch point. -/
theorem reducedRicci_eq_height (hz : z ∈ C.U) :
    C.reducedRicci z = a • C.reducedForm t z -
      (a * t) • ((2 : ℝ) • localDDC (fun b : V ↦ C.y (t,b)) z) +
        localDDC (C.ricciCorrection f) z := by
  let y := fun b : V ↦ C.y (t,b)
  have hh : ContDiffAt ℝ 2 y z := (C.sectionHeight_smooth hz).of_le (by simp)
  have hy : ContDiffAt ℝ 2 ((2 * a * t) • y) z := hh.const_smul (2 * a * t)
  have hr := (C.contDiffAt_ricciCorrection f hz).of_le (m := 2) (by simp)
  have hp := C.section_mem_source hz
  have hP := hw.pullbackReductionPotential_smooth f C.q C.coordMap (C.coordMap_mem_target hp)
    (C.coordMap_holomorphic hp) (C.isInvertible_fderiv_coordMap hp)
  have hQ : ContDiffAt ℝ 2
      (circleReductionPotential a (pullbackReductionPotential w f C.q C.coordMap) C.y t) z :=
    ((hP.of_le (by simp)).comp z (contDiffAt_circleReductionSection hh)).add hy
  have he : (fun b ↦ Real.log (C.reducedMatrix b).det.re) =ᶠ[𝓝 z]
      fun b ↦ Real.log 2 + ((2 * a * t) • y - C.ricciCorrection f -
        circleReductionPotential a (pullbackReductionPotential w f C.q C.coordMap) C.y t) b := by
    filter_upwards [C.isOpen_U.eventually_mem hz] with b hb
    rw [C.log_det_reducedMatrix f hb]
    change _ = Real.log 2 + (2 * a * t * y b - C.ricciCorrection f b -
      ((pullbackReductionPotential w f C.q C.coordMap) (σ₀ b) + 2 * a * t * y b))
    ring
  have hdiff : ContDiffAt ℝ 2 ((2 * a * t) • y - C.ricciCorrection f) z := hy.sub hr
  rw [reducedRicci, localDDC_congr he, localDDC_const_add, localDDC_sub hdiff hQ,
    localDDC_sub hy hr, C.localDDC_circleReductionPotential hs hhol hf hm hz,
    show localDDC ((2 * a * t) • y) z = (2 * a * t) • localDDC y z from extDeriv_dC_smul _ _ _,
    smul_smul, show a * t * 2 = 2 * a * t by ring]
  change -(_ - _ - _) = _ - (2 * a * t) • localDDC y z + _
  abel

/-- Sun–Zhang (3.4) on a uniformizing neighborhood. At a = 1 the two
coefficients are exactly 1 and −t. This asserts the derivative of the
actual family at the chosen level as well as the Ricci identity. -/
theorem eventually_reducedRicci_eq :
    ∀ᶠ z in 𝓝 (0 : V), z ∈ C.U ∧
      HasDerivAt (fun r ↦ C.reducedForm r z)
        ((2 : ℝ) • localDDC (fun b : V ↦ C.y (t,b)) z) t ∧
      C.reducedRicci z = a • C.reducedForm t z -
        (a * t) • deriv (fun r ↦ C.reducedForm r z) t + localDDC (C.ricciCorrection f) z := by
  have h := C.eventually_hasDerivAt_reducedForm hs hhol hf hm
  have he : Tendsto (fun z : V ↦ (t,z)) (𝓝 0) (𝓝 (t,(0 : V))) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [C.isOpen_U.eventually_mem C.zero_mem_U, he.eventually h] with z hz hd
  exact ⟨hz, hd, by rw [hd.deriv]; exact C.reducedRicci_eq_height hs hhol hf hm hz⟩

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
