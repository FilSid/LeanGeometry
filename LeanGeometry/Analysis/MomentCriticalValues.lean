module

public import Mathlib.Topology.Algebra.Module.Alternating.Basic
public import Mathlib.Topology.Maps.Proper.Basic
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.LocallyConstant.Basic

/-! # Local finiteness of critical values of a proper moment component

For the regular levels in Sun–Zhang, §3, the centered Hamiltonian has a
homogeneous quadratic expression near a critical point. Differentiation
on each ray shows that nearby critical points have the same value.
Compactness then controls the critical values in every bounded interval
without assuming that the critical points are isolated.
-/

public section

namespace LeanGeometry

open Set Filter Topology

variable {X : Type*} [TopologicalSpace X] {S : Set X}

/-- A proper map locally constant on a closed subset takes only finitely
many values on that subset in any compact part of the target. -/
theorem finite_image_inter_of_locally_constant {Y : Type*} [TopologicalSpace Y] {θ : X → Y}
    (hθ : IsProperMap θ) (hS : IsClosed S)
    (hloc : ∀ p ∈ S, ∀ᶠ q in 𝓝[S] p, θ q = θ p) {K : Set Y} (hK : IsCompact K) :
    (θ '' S ∩ K).Finite := by
  let A := S ∩ θ ⁻¹' K
  let : CompactSpace A := isCompact_iff_compactSpace.mp
    ((hθ.isCompact_preimage hK).inter_left hS)
  have h : IsLocallyConstant (A.domRestrict θ) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun p ↦ ?_
    have ht : Tendsto (Subtype.val : A → X) (𝓝 p) (𝓝[S] (p : X)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨continuous_subtype_val.continuousAt, Eventually.of_forall fun q ↦ q.2.1⟩
    exact ht.eventually (hloc p p.2.1)
  rw [← image_inter_preimage, ← range_domRestrict]
  exact h.range_finite

variable {θ : X → ℝ}

/-- An interval immediately to the right of any given value avoids the
image of the closed subset, even if that value itself lies in the image. -/
theorem exists_gt_disjoint_Ioo_image_of_locally_constant
    (hθ : IsProperMap θ) (hS : IsClosed S)
    (hloc : ∀ p ∈ S, ∀ᶠ q in 𝓝[S] p, θ q = θ p) (a : ℝ) :
    ∃ b > a, Disjoint (Ioo a b) (θ '' S) := by
  have hfin := finite_image_inter_of_locally_constant hθ hS hloc
    (isCompact_Icc (a := a) (b := a + 1))
  have hn : a ∉ (θ '' S ∩ Icc a (a + 1)) \ {a} := fun h ↦ h.2 rfl
  have hev : (θ '' S)ᶜ ∈ 𝓝[>] a := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hfin.sdiff.isClosed.compl_mem_nhds hn),
      Ioo_mem_nhdsGT (lt_add_one a)] with t ht ht'
    exact fun h ↦ ht ⟨⟨h, ht'.1.le, ht'.2.le⟩, ht'.1.ne'⟩
  obtain ⟨b, hb, hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  exact ⟨b, hb, disjoint_left.mpr fun _ h ↦ hd h⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem eq_of_quadratic_germ {f Q : E → ℝ} {v : E} {a : ℝ}
    (hQ : ∀ t : ℝ, ∀ z, Q (t • z) = t ^ 2 * Q z)
    (he : ∀ᶠ z in 𝓝 v, f z - a = Q z) (hd : HasFDerivAt f (0 : E →L[ℝ] ℝ) v) :
    f v = a := by
  have hline : HasDerivAt (fun t : ℝ ↦ t • v) v 1 := by
    simpa only [one_smul] using (hasDerivAt_id' (1 : ℝ)).smul_const v
  have hd' : HasFDerivAt f (0 : E →L[ℝ] ℝ) ((1 : ℝ) • v) := by rwa [one_smul]
  have hc : Tendsto (fun t : ℝ ↦ t • v) (𝓝 1) (𝓝 v) := by
    simpa only [one_smul] using hline.continuousAt.tendsto
  have h0 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * Q v) 0 1 := by
    apply ((hd'.comp_hasDerivAt 1 hline).sub_const a).congr_of_eventuallyEq
    filter_upwards [hc.eventually he] with t ht
    exact (hQ t v).symm.trans ht.symm
  have h := h0.unique (((hasDerivAt_id' (1 : ℝ)).pow 2).mul_const (Q v))
  have hz : Q v = 0 := by
    norm_num at h
    exact h
  exact sub_eq_zero.mp (he.self_of_nhds.trans hz)

/-- In centered coordinates with homogeneous quadratic potential, the
zero derivative on the distinguished set forces local constancy there.
Only a germ of the formula and of the derivative condition is used. -/
theorem eventuallyEq_of_homogeneous_quadratic (θ : X → ℝ) {S : Set X}
    (c : OpenPartialHomeomorph X E) {p : X} (hp : p ∈ c.source) (hc : c p = 0)
    (Q : E → ℝ) (hQ : ∀ t : ℝ, ∀ v, Q (t • v) = t ^ 2 * Q v)
    (he : ∀ᶠ v in 𝓝 0, θ (c.symm v) - θ p = Q v)
    (hd : ∀ᶠ v in 𝓝 0, c.symm v ∈ S → HasFDerivAt (θ ∘ c.symm) (0 : E →L[ℝ] ℝ) v) :
    ∀ᶠ q in 𝓝[S] p, θ q = θ p := by
  have ht : Tendsto c (𝓝 p) (𝓝 0) := hc ▸ (c.continuousAt hp).tendsto
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [c.open_source.eventually_mem hp, ht.eventually he.eventually_nhds,
    ht.eventually hd] with q hq heq hdq hqS
  have h := eq_of_quadratic_germ hQ heq (hdq ((c.left_inv hq).symm ▸ hqS))
  simpa only [Function.comp_apply, c.left_inv hq] using h

variable {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [ChartedSpace H X]

open TauCeti
open scoped ContDiff Manifold

/-- Darboux coordinates with homogeneous quadratic potential make the
potential locally constant on its critical set. The inverse chart pulls
critical points back to zeros of the Fréchet derivative. -/
theorem eventuallyEq_on_criticalPoints_of_homogeneous_quadratic
    (hθ : MDifferentiable I 𝓘(ℝ) θ) (c : PartialDiffeomorph I 𝓘(ℝ, E) X E ∞)
    {p : X} (hp : p ∈ c.source) (hc : c p = 0)
    (Q : E → ℝ) (hQ : ∀ t : ℝ, ∀ v, Q (t • v) = t ^ 2 * Q v)
    (he : ∀ᶠ v in 𝓝 0, θ (c.symm v) - θ p = Q v) :
    ∀ᶠ q in 𝓝[criticalPoints I θ] p, θ q = θ p := by
  refine eventuallyEq_of_homogeneous_quadratic θ c.toOpenPartialHomeomorph hp hc Q hQ he ?_
  have h0 : (0 : E) ∈ c.target := hc ▸ c.toPartialEquiv.map_source hp
  filter_upwards [c.open_target.eventually_mem h0] with v hv hcrit
  have hlocal := c.symm.isLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ hv
  have hd : DifferentiableAt ℝ (θ ∘ c.symm) v :=
    ((hθ _).comp v (hlocal.mdifferentiableAt (by simp))).differentiableAt
  have hz : fderiv ℝ (θ ∘ c.symm) v = 0 :=
    mem_criticalPoints_iff_fderiv_eq_zero.mp
      ((hlocal.mem_criticalPoints_comp_iff (by simp)).mpr hcrit)
  exact hz ▸ hd.hasFDerivAt

/-- The Darboux formula for a Hamiltonian of a linear infinitesimal
action implies local constancy on the critical set. The alternating
form and the infinitesimal action may have kernels. -/
theorem eventuallyEq_on_criticalPoints_of_darboux
    (hθ : MDifferentiable I 𝓘(ℝ) θ) (c : PartialDiffeomorph I 𝓘(ℝ, E) X E ∞)
    {p : X} (hp : p ∈ c.source) (hc : c p = 0)
    (A : E →L[ℝ] E) (B : E [⋀^Fin 2]→L[ℝ] ℝ)
    (he : ∀ᶠ v in 𝓝 0, θ (c.symm v) = θ p - B ![A v, v] / 2) :
    ∀ᶠ q in 𝓝[criticalPoints I θ] p, θ q = θ p := by
  refine eventuallyEq_on_criticalPoints_of_homogeneous_quadratic hθ c hp hc
    (fun v ↦ -(B ![A v, v] / 2)) ?_ ?_
  · intro t v
    have h : ![A (t • v), t • v] = fun i ↦ t • (![A v, v] : Fin 2 → E) i := by
      rw [map_smul]
      funext i
      fin_cases i <;> rfl
    rw [h, B.map_smul_univ (fun _ ↦ t), Fin.prod_univ_two, smul_eq_mul, sq,
      mul_neg, mul_div_assoc]
  · filter_upwards [he] with v hv
    rw [hv, sub_right_comm, sub_self, zero_sub]

/-- A proper C¹ function locally constant on its critical set has a
right interval of regular values at every real number. -/
theorem exists_gt_forall_isRegularValue_of_locally_constant [IsManifold I 1 X]
    (hθ : IsProperMap θ) (hd : ContMDiff I 𝓘(ℝ) 1 θ)
    (hloc : ∀ p ∈ criticalPoints I θ, ∀ᶠ q in 𝓝[criticalPoints I θ] p, θ q = θ p) (a : ℝ) :
    ∃ b > a, ∀ t ∈ Ioo a b, IsRegularValue I 𝓘(ℝ) θ t := by
  obtain ⟨b, hb, h⟩ := exists_gt_disjoint_Ioo_image_of_locally_constant hθ
    (isClosed_criticalPoints hd) hloc a
  exact ⟨b, hb, fun _ ht ↦ isRegularValue_iff_notMem_image_criticalPoints.mpr
    (disjoint_left.mp h ht)⟩

end LeanGeometry
