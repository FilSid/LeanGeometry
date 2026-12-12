module

public import LeanGeometry.GMT.QValued.Sobolev
import LeanGeometry.GMT.QValued.WeakPartial
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.MetricSpace.Lipschitz

/-! # Gradients of Lipschitz distance probes

For a map that is Lipschitz only on the open domain, extend each scalar
probe individually. This keeps its Lipschitz constant, identifies its
classical partials with the prescribed weak partials, and bounds the
gradient norm by the intrinsic derivative size. No Lipschitz extension
of the Q-valued map is needed.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Bornology
open scoped NNReal ENNReal Topology
attribute [local instance] matchingMetric

variable {m Q : ℕ} {E : Type*} [NormedAddCommGroup E] {K : ℝ≥0} {p : ℝ≥0∞}
  {Ω : Set (Source m)} {f : Source m → Sym E Q} {b : Fin m → Source m → ℝ}

private theorem probe_extension (hl : LipschitzOnWith K f Ω) (T : Sym E Q) :
    ∃ u : Source m → ℝ, LipschitzWith K u ∧ EqOn (fun x => matchingDist (f x) T) u Ω := by
  have h : LipschitzOnWith K (fun x => matchingDist (f x) T) Ω := by
    have hT := (LipschitzWith.dist_left T).comp_lipschitzOnWith hl
    rw [one_mul] at hT
    exact hT
  exact h.extend_real

private theorem weakPartial_of_probe_extension {u : Source m → ℝ}
    (hu : LipschitzWith K u) {T : Sym E Q} (he : EqOn (fun x => matchingDist (f x) T) u Ω)
    (j : Fin m) :
    IsWeakPartial Ω (fun x => matchingDist (f x) T)
      (fun x => lineDeriv ℝ u x (EuclideanSpace.single j 1)) j := by
  intro φ hφ hc hs
  obtain ⟨_, hφl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hφ (by simp)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    simp [image_eq_zero_of_notMem_tsupport (fun hy => hx (hs hy))])]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    simp [fderiv_of_notMem_tsupport (𝕜 := ℝ) (fun hy => hx (hs hy))])]
  rw [LipschitzWith.integral_lineDeriv_mul_eq hu hφl hc,← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  rw [(hφ.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv,
    map_neg,neg_mul,mul_comm]
  by_cases hx : x ∈ Ω
  · rw [show matchingDist (f x) T = u x from he hx]
  · simp [fderiv_of_notMem_tsupport (𝕜 := ℝ) (fun hy => hx (hs hy))]

/-- A Lipschitz constant on the domain bounds each least partial derivative. -/
theorem IsLeastSobolevBound.le_lipschitzOn (hb : IsLeastSobolevBound Ω p f b)
    (hΩ : IsBounded Ω) (hl : LipschitzOnWith K f Ω) (j : Fin m) :
    ∀ᵐ x ∂volume.restrict Ω, b j x ≤ K := by
  let : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  apply hb.2 (fun _ _ => (K : ℝ)) _ j
  refine ⟨fun _ => ⟨memLp_const _,.of_forall fun _ => K.coe_nonneg⟩,fun T => ?_⟩
  obtain ⟨u,hu,he⟩ := probe_extension hl T
  refine ⟨(hb.1.2 T).1,fun i => ⟨_,(hu.memLp_lineDeriv (EuclideanSpace.single i 1)).mono_exponent le_top,
    weakPartial_of_probe_extension hu he i,.of_forall fun x => ?_⟩⟩
  simpa [Real.norm_eq_abs] using
    (norm_lineDeriv_le_of_lipschitz ℝ hu (x₀ := x) (v := EuclideanSpace.single i 1))

/-- Almost-everywhere local Lipschitz constants may be used in place of the global
constant to bound the least weak partials of a globally Lipschitz map. -/
theorem IsLeastSobolevBound.le_local_lipschitz (hb : IsLeastSobolevBound Ω p f b)
    (hΩ : IsBounded Ω) (hl : LipschitzWith K f) {w : Source m → ℝ}
    (hw : MemLp w p (volume.restrict Ω))
    (hlocal : ∀ᵐ x ∂volume.restrict Ω, ∃ L : ℝ≥0, (L : ℝ) ≤ w x ∧
      ∃ s ∈ 𝓝 x, LipschitzOnWith L f s) (j : Fin m) :
    ∀ᵐ x ∂volume.restrict Ω, b j x ≤ w x := by
  let : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  apply hb.2 (fun _ => w) _ j
  refine ⟨fun _ => ⟨hw,?_⟩,fun T => ?_⟩
  · filter_upwards [hlocal] with x hx
    obtain ⟨L,hL,_⟩ := hx
    exact L.coe_nonneg.trans hL
  have h : LipschitzWith K (fun x => matchingDist (f x) T) := by
    have hT := (LipschitzWith.dist_left T).comp hl
    rw [one_mul] at hT
    exact hT
  refine ⟨(hb.1.2 T).1,fun i => ⟨_,(h.memLp_lineDeriv (EuclideanSpace.single i 1)).mono_exponent le_top,
    weakPartial_of_probe_extension (f := f) (T := T) h (fun _ _ => rfl) i,?_⟩⟩
  filter_upwards [hlocal] with x hx
  obtain ⟨L,hL,s,hs,hs'⟩ := hx
  have ht : LipschitzOnWith L (fun x => matchingDist (f x) T) s := by
    have hT := (LipschitzWith.dist_left T).comp_lipschitzOnWith hs'
    rw [one_mul] at hT
    exact hT
  apply le_trans _ hL
  simpa [Real.norm_eq_abs] using
    (norm_lineDeriv_le_of_lipschitzOn ℝ hs ht (v := EuclideanSpace.single i 1))

private theorem opnorm_of_basis_bound (L : Source m →L[ℝ] ℝ) {a : Fin m → ℝ}
    (ha : ∀ j, |L (EuclideanSpace.single j 1)| ≤ a j) :
    ‖L‖ ≤ Real.sqrt (∑ j, (a j)^2) := by
  apply L.opNorm_le_bound (Real.sqrt_nonneg _)
  intro x
  have he : L x = ∑ j, x j * L (EuclideanSpace.single j 1) := by
    have h := congrArg L ((EuclideanSpace.basisFun (Fin m) ℝ).sum_repr x)
    simpa only [map_sum,map_smul,smul_eq_mul,EuclideanSpace.basisFun_apply,
      EuclideanSpace.basisFun_repr] using h.symm
  rw [he,EuclideanSpace.norm_eq]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ a (fun j => ‖x j‖))
  apply Finset.sum_le_sum
  intro j _
  rw [norm_mul,mul_comm,Real.norm_eq_abs (L _)]
  exact mul_le_mul_of_nonneg_right (ha j) (norm_nonneg _)

/-- A scalar Lipschitz representative of a probe has gradient controlled
by any intrinsic Sobolev majorant. -/
theorem IsSobolevBound.lipschitz_probe_gradient (hb : IsSobolevBound Ω p f b)
    (hp : 1 ≤ p) (ho : IsOpen Ω) (hΩ : IsBounded Ω) (hl : LipschitzOnWith K f Ω) (T : Sym E Q) :
    ∃ u : Source m → ℝ, LipschitzWith K u ∧ EqOn (fun x => matchingDist (f x) T) u Ω ∧
      ∀ᵐ x ∂volume.restrict Ω, ‖fderiv ℝ u x‖ ≤ Real.sqrt (∑ j, (b j x)^2) := by
  let : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  obtain ⟨u,hu,he⟩ := probe_extension hl T
  refine ⟨u,hu,he,?_⟩
  have hline (j : Fin m) : ∀ᵐ x ∂volume.restrict Ω,
      |lineDeriv ℝ u x (EuclideanSpace.single j 1)| ≤ b j x := by
    obtain ⟨g,hg,hg',hgb⟩ := (hb.2 T).2 j
    have heq := (weakPartial_of_probe_extension hu he j).ae_eq ho hg'
      ((hu.memLp_lineDeriv _).integrable le_top) (hg.integrable hp)
    filter_upwards [heq,hgb] with x hx hle
    exact hx.symm ▸ hle
  filter_upwards [ae_all_iff.mpr hline,ae_restrict_of_ae
    (hu.ae_differentiableAt (μ := volume))] with x hx hdiff
  apply opnorm_of_basis_bound (a := fun j => b j x)
  intro j
  rw [← hdiff.lineDeriv_eq_fderiv]
  exact hx j

end LeanGeometry.QValued
