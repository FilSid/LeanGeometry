module

public import LeanGeometry.GMT.QValued.DLSFrequencyData
import LeanGeometry.GMT.QValued.DLSScalarCalculus
import LeanGeometry.GMT.QValued.LipschitzSobolev
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Basic
import TauCeti.Analysis.Sobolev.W1p.LevelSet
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-! # Weak derivative of the squared norm

DLS §3.4.1. A single scalar probe gives a W¹,² function. Its square
has a weak derivative in L¹, identified here with the sheet pairing.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Set Metric Bornology
open scoped Topology ContDiff RealInnerProductSpace
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω : Opens (Source m)} {f : Source m → Sym (Source n) Q}
  {a : Source m → Fin Q → Source n} {L : Source m → Fin Q → Source m →L[ℝ] Source n}
  {x : Source m} {r R : ℝ}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))
local notation "X" => Source m
local notation "S" => sphere (0:X) 1
local notation "σ" => Measure.toSphere (volume : Measure X)
open TauCeti
open scoped ENNReal NNReal

private theorem strong_sq {b : Fin Q → Source n} {M : Fin Q → Source m →L[ℝ] Source n}
    (hf : HasQFDerivAt f b M x) (v : X) :
    lineDeriv ℝ (fun y => matchingDist (f y) (Sym.replicate Q 0) ^ 2) x v =
      2 * ∑ i, ⟪M i v, b i⟫ := by
  obtain ⟨_,c,hc,hx,h⟩ := hasQFDerivAt_iff_selection.mp hf
  have he (y : X) : matchingDist (f y) (Sym.replicate Q 0) ^ 2 =
      ∑ i, ‖c y i‖ ^ 2 := by rw [← hc,dls_matching_zero_sq]
  have hd := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => (h i).norm_sq)
  simp_rw [he]
  rw [(hd.hasLineDerivAt v).lineDeriv,sum_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [hx,real_inner_comm,two_mul]

private theorem lip_probe {g : Source m → Sym (Source n) Q} {K : ℝ≥0}
    (hb : IsBounded (Ω : Set X)) (hg : LipschitzWith K g)
    (T : Sym (Source n) Q) :
    ∃ z : W1p volume Ω 2, ∀ᵐ y ∂μΩ,
      W1p.value z y = matchingDist (g y) T ∧
      DifferentiableAt ℝ (fun t => matchingDist (g t) T) y ∧
      ∀ j, W1p.gradient z y j =
        lineDeriv ℝ (fun t => matchingDist (g t) T) y (EuclideanSpace.single j 1) := by
  let u := fun t => matchingDist (g t) T
  have hu : LipschitzWith K u := LipschitzWith.of_dist_le_mul fun x y =>
    (dist_dist_dist_le_left (g x) (g y) T).trans (hg.dist_le_mul x y)
  let : IsFiniteMeasure μΩ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hu' : MemLp u 2 μΩ :=
    (memMetricSobolev_of_lipschitz Ω Ω.isOpen hb hg.dist_le_mul 2 (by norm_num)).1.probe_memLp T
  have hl : LocallyLipschitzOn Ω u := fun _ _ => ⟨_,univ,univ_mem,hu.lipschitzOnWith⟩
  let D (j : Fin m) := fun t => lineDeriv ℝ u t (EuclideanSpace.single j 1)
  have hw (j : Fin m) : IsWeakPartial Ω u (D j) j := by
    apply dls_partial_of_line
    apply hl.hasWeakLineDerivOn
    filter_upwards [hu.ae_differentiableAt] with y hy _
    dsimp only [D]
    rw [hy.lineDeriv_eq_fderiv]
    exact hy.hasFDerivAt.hasLineDerivAt _
  obtain ⟨z,hz,hd⟩ := dls_w1p_of_weak_partials (Ω := Ω) hu'
    (fun j => (hu.memLp_lineDeriv _).mono_exponent le_top) hw
  rw [W1p.valueL_apply] at hz
  exact ⟨z,hz.and ((ae_restrict_of_ae hu.ae_differentiableAt).and (ae_all_iff.mpr hd))⟩

private theorem scalar_sq {u g : Source m → ℝ} {j : Fin m}
    (hu : MemLp u 2 μΩ) (hg : MemLp g 2 μΩ) (h : IsWeakPartial Ω u g j) :
    HasWeakLineDerivOn volume Ω (fun y => u y ^ 2) (fun y => 2 * (g y * u y))
      (EuclideanSpace.single j 1) := by
  let B := ContinuousLinearMap.mul ℝ ℝ
  have hB : B.flip = B := ContinuousLinearMap.ext fun a =>
    ContinuousLinearMap.ext fun b => mul_comm b a
  have hw := (h.line (by norm_num : (1 : ℝ≥0∞) ≤ 2) hu hg).clm_comp B
  simpa only [B, ContinuousLinearMap.mul_apply',sq] using
    HasWeakLineDerivOn.bilin_self hB hw hu (hg.continuousLinearMap_comp B)


/-- Squaring the distance to the zero configuration gives an L¹
weak partial described by any approximate labels. -/
theorem dls_weak_partial_norm_sq (hb : IsBounded (Ω : Set X))
    (hf : MemMetricSobolev Ω 2 f)
    (hd : ∀ᵐ y ∂μΩ, HasApproxQFDerivAt f (a y) (L y) y) (j : Fin m) :
    IsWeakPartial Ω (fun y => matchingDist (f y) (Sym.replicate Q 0) ^ 2)
      (fun y => 2 * ∑ i, ⟪L y i (EuclideanSpace.single j 1), a y i⟫) j := by
  let T : Sym (Source n) Q := Sym.replicate Q 0
  let v : X := EuclideanSpace.single j 1
  obtain ⟨_,hB⟩ := hf.2.2
  obtain ⟨hu,hpart⟩ := hB.2 T
  choose g hg hG _ using hpart
  obtain ⟨w,hw,hder⟩ := dls_w1p_of_weak_partials (Ω := Ω) hu hg hG
  rw [W1p.valueL_apply] at hw
  have hc : ∀ᵐ y ∂μΩ, ∃ b M, HasApproxQFDerivAt f b M y ∧
      2 * (g j y * matchingDist (f y) T) = 2 * ∑ i, ⟪M i v, b i⟫ := by
    apply hf.ae_of_differentiable_coincidences
    intro u K hK
    obtain ⟨z,hz⟩ := lip_probe hb hK T
    filter_upwards [hw,hder j,hz,W1p.gradient_ae_eq_on_eq (by norm_num) w z]
      with y hy hy' hz' he hfu b M hM
    have hgrad := he (by rw [hy,hz'.1,hfu])
    have heq := strong_sq hM v
    change lineDeriv ℝ (fun t => matchingDist (u t) T ^ 2) y v = _ at heq
    rw [← hy',hgrad,hz'.2.2,hfu,← heq]
    have h := hz'.2.1.hasFDerivAt
    rw [((h.pow 2).hasLineDerivAt v).lineDeriv, (h.hasLineDerivAt v).lineDeriv]
    simp [v]
    ring
  apply dls_partial_of_line
  apply (scalar_sq hu (hg j) (hG j)).congr_ae_deriv
  filter_upwards [hc,hd] with y hy hy'
  obtain ⟨b,M,hm,he⟩ := hy
  obtain ⟨τ,ha,hL⟩ := hm.unique hy'
  rw [he,← ha,← hL]
  exact congrArg (2 * ·) (Equiv.sum_comp τ (fun i => ⟪L y i v,a y i⟫))

end LeanGeometry.QValued
