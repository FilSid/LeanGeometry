module

public import LeanGeometry.GMT.QValued.DLSHomogeneityRadial
import Mathlib.Analysis.Calculus.Deriv.Prod
import LeanGeometry.GMT.QValued.DLSLipschitzTest
import LeanGeometry.GMT.QValued.DLSScalarLocality
import LeanGeometry.GMT.QValued.LipschitzSobolev
import LeanGeometry.GMT.QValued.MatchingTopology
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-! # Weak radial equation for one-homogeneous Lipschitz coordinates -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TauCeti Asymptotics TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω : Opens (Source m)} {f g : Source m → Sym (Source n) Q}
  {a : Source m → Fin Q → Source n} {L : Source m → Fin Q → Source m →L[ℝ] Source n}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))

variable {x y : Source m} {r R α : ℝ}
local notation "X" => Source m
local notation "S" => sphere (0:X) 1
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "B" => ball x R
local notation "μB" => volume.restrict B

variable {φ : Sym (Source n) Q → ℝ}
local notation "e" => fun j : Fin m => EuclideanSpace.single j (1:ℝ)

/-- The first-order expansion of each labeled sheet along the dilation
direction agrees with the same infinitesimal dilation of its value.
Only Lipschitz continuity and positive homogeneity of the test are needed. -/
theorem HasQFDerivAt.euler_coordinate {b : Fin Q → Source n}
    {M : Fin Q → X →L[ℝ] Source n} {v : X} (hd : HasQFDerivAt f b M y)
    (he : ∀ i, M i v = α • b i)
    (hl : LipschitzWith 1 φ) (hc : ∀ t : ℝ, 0 ≤ t → ∀ P, φ (dilate t P) = t * φ P) :
    HasLineDerivAt ℝ (φ ∘ f) (α * φ (f y)) y v := by
  obtain ⟨_,c,hc',hy,h⟩ := hasQFDerivAt_iff_selection.mp hd
  let Z := PiLp 2 (fun _ : Fin Q => Source n)
  let p (t : ℝ) : Z := WithLp.toLp 2 (c (y + t • v))
  have h₁ : HasDerivAt p (α • p 0) 0 := by
    let q (t : ℝ) := c (y + t • v)
    have hq : HasDerivAt q (α • c y) 0 := by
      apply hasDerivAt_pi.mpr
      intro i
      rw [Pi.smul_apply,hy,← he]
      exact (h i).hasLineDerivAt v
    simpa only [p,zero_smul,add_zero,map_smul] using!
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin Q => Source n)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
        0 hq
  have ep (t : ℝ) : forgetLabels (p t) = f (y + t • v) := hc' _
  have ep₀ (t : ℝ) : forgetLabels (t • p 0) = dilate t (f y) := by
    rw [← hc' y]
    apply Subtype.ext
    change (List.ofFn (t • c (y + (0:ℝ) • v)) : Multiset (Source n)) =
      Multiset.map (t • ·) (List.ofFn (c y) : Multiset (Source n))
    simp [List.map_ofFn,Function.comp_def,Pi.smul_def]
  have h₂ := hl.comp forgetLabels_lipschitz
  apply HasDerivAt.of_isLittleO
  apply IsLittleO.of_bound
  intro ε hε
  have hp : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1 + t * α :=
    (show Continuous (fun t : ℝ => 1 + t * α) from by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by simp))
  filter_upwards [hp,h₁.isLittleO.bound hε] with t ht ht'
  have hh := h₂.dist_le_mul (p t) ((1 + t * α) • p 0)
  simp only [Function.comp_apply,ep,ep₀,hc _ ht.le,one_mul,NNReal.coe_one,
    dist_eq_norm] at hh
  rw [add_smul,one_smul,mul_smul] at hh
  simp only [sub_zero,sub_sub,smul_eq_mul,Function.comp_apply,zero_smul,add_zero] at ht' ⊢
  rw [show φ (f y) + t * (α * φ (f y)) = (1 + t * α) * φ (f y) from by ring]
  exact hh.trans ht'


/-- The Euler equation transfers to every real short one-homogeneous
coordinate. The negligible exceptional sets may depend on the coordinate. -/
theorem dls_weak_euler_coordinate (hb : IsBounded (Ω : Set X))
    (hf : MemMetricSobolev Ω 2 f)
    (he : ∀ᵐ y ∂μΩ, ∀ b M, HasApproxQFDerivAt f b M y → ∀ i, M i (y-x) = α • b i)
    (hl : LipschitzWith 1 φ) (hc : ∀ t : ℝ, 0 ≤ t → ∀ P, φ (dilate t P) = t * φ P) :
    MemLp (φ ∘ f) 2 μΩ ∧ ∃ G : Fin m → X → ℝ,
      (∀ j, MemLp (G j) 2 μΩ) ∧ (∀ j, IsWeakPartial Ω (φ ∘ f) (G j) j) ∧
      ∀ᵐ y ∂μΩ, (∑ j, (y-x) j * G j y) = α * φ (f y) := by
  obtain ⟨_,hu⟩ := hf.2.2
  have hφ := hu.lipschitz_test hf.1 hb hl
  choose G hG hdG _ using hφ.2
  refine ⟨hφ.1,G,hG,hdG,?_⟩
  let : IsFiniteMeasure μΩ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have aux : ∀ᵐ y ∂μΩ, ∃ b M, HasApproxQFDerivAt f b M y ∧
      ((∀ i, M i (y-x) = α • b i) → (∑ j, (y-x) j * G j y) = α * φ (f y)) := by
    apply hf.ae_of_differentiable_coincidences
    intro g K hg
    let u := φ ∘ g
    have hL : LipschitzWith (1*K) u := hl.comp hg
    have hloc : LocallyLipschitzOn Ω u := fun _ _ =>
      ⟨_,univ,univ_mem,hL.lipschitzOnWith⟩
    have hu' : MemLp u 2 μΩ := by
      obtain ⟨_,hu''⟩ := (memMetricSobolev_of_lipschitz Ω Ω.isOpen hb hg.dist_le_mul
        2 (by norm_num)).1.2.2
      exact (hu''.lipschitz_test hf.1 hb hl).1
    let H (j : Fin m) (y : X) := lineDeriv ℝ u y (e j)
    have hH (j : Fin m) : MemLp (H j) 2 μΩ := (hL.memLp_lineDeriv _).mono_exponent le_top
    have hdH (j : Fin m) : IsWeakPartial Ω u (H j) j := by
      apply dls_partial_of_line
      apply hloc.hasWeakLineDerivOn
      filter_upwards [hL.ae_differentiableAt] with y hy _
      dsimp only [H]
      rw [hy.lineDeriv_eq_fderiv]
      exact hy.hasFDerivAt.hasLineDerivAt _
    have h := dls_partial_eq_on hb hf.1 hφ.1 hu' hG hH hdG hdH
    filter_upwards [ae_all_iff.mpr h,ae_restrict_of_ae hL.ae_differentiableAt]
      with y hy hy' hfg b M hM hM'
    have eq (j : Fin m) : G j y = fderiv ℝ u y (e j) :=
      (hy j (congrArg φ hfg)).trans hy'.lineDeriv_eq_fderiv
    have euler : fderiv ℝ u y (y-x) = α * φ (g y) :=
      (hy'.hasFDerivAt.hasLineDerivAt (y-x)).unique (hM.euler_coordinate hM' hl hc)
    have hsum : (∑ j, (y-x) j • e j) = y-x :=
      by simpa using (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr (y-x)
    rw [hfg,← euler]
    simp_rw [eq,← smul_eq_mul,← map_smul,← map_sum,hsum]
  filter_upwards [aux,he] with y hy hy'
  obtain ⟨b,M,hM,h⟩ := hy
  exact h (hy' b M hM)

end LeanGeometry.QValued
