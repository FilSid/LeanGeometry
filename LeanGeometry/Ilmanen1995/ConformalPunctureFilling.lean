module

public import LeanGeometry.Ilmanen1995.ConformalAnnularEnds
public import LeanGeometry.Ilmanen1995.GulliverRemovablePuncture
public import LeanGeometry.Ilmanen1995.ConformalBranchedShrinker
public import LeanGeometry.Ilmanen1995.BranchedEndConstruction
public import LeanGeometry.Ilmanen1995.RegularBranchedLocus
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Global conformal puncture-filling branched self-shrinker
(Ilmanen 1995, Theorem 1, Step 5)

Combining:
- `exists_conformal_punctured_disc_ends` (`ConformalAnnularEnds.lean`), which produces
  pairwise-disjoint conformal punctured-disc embeddings `φ : ι → 𝔻* → D.atlas.manifold`
  with finite Dirichlet energy near `0` and solving denominator-free eq. (5) on `𝔻*`,
- `gulliver_removable_puncture` (`GulliverRemovablePuncture.lean`), which removes every
  puncture singularity at `PunctureFilling.center φ i`, and
- `exists_smooth_conformal_chart_at` (`HarmonicAnnularEnds.lean`) +
  `isConformalParamAt_of_isothermal_immersion` (`BlowupAtlasLemma12.lean`), which provide
  smooth conformal charts solving denominator-free eq. (5) at every regular point,

this module proves:
1. Public branch-point predicates faithful to Ilmanen (1995, p. 21):
   `IsBranchPoint`, `branchLocus`, `IsLocallySmoothImageAt`, `IsFalseBranchPoint`,
   `IsTrueBranchPoint`, plus the concrete non-vacuity lemma
   `isFalseBranchPoint_complexSq_zero`.
2. `exists_conformal_punctureFilling_branched_shrinker`:
   the complete global `C^∞` conformally immersed branched self-shrinker
   `θ_map : PunctureFilling φ → E` with global conformal chart coverage and denominator-free
   eq. (5) everywhere (including at every puncture), immersion off `θ_map ⁻¹' Q`, closed
   discrete branch locus contained in `θ_map ⁻¹' Q`, false/true branch point partition with
   images in `Q`, exact regular fiber count `θ z`, negative-time support scaling, and the
   open-subset `Diffeomorph IP IP` bridge back to `D.atlas.manifold`. -/

namespace LeanGeometry.Ilmanen1995

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti
open scoped ContDiff ENNReal InnerProductSpace Laplacian Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "𝔻*" => Set.Elem (Metric.ball (0 : ℂ) 1 \ {0})
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

/-! ## Section 1: Public branch-point predicates (Ilmanen 1995, p. 21) -/

section BranchPointPredicates

/-- A point `x : X` is a **branch point** of `f : X → E` (with respect to the `Plane` smooth
structure `IP`) if the differential `mfderiv IP 𝓘(ℝ, E) f x` fails to be injective. -/
@[expose] public def IsBranchPoint
    {X E : Type*} [TopologicalSpace X] [ChartedSpace Plane X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : X → E) (x : X) : Prop :=
  ¬ Injective (mfderiv IP 𝓘(ℝ, E) f x)

/-- The **branch locus** of `f : X → E`: the set of all branch points. -/
@[expose] public def branchLocus
    {X E : Type*} [TopologicalSpace X] [ChartedSpace Plane X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : X → E) : Set X :=
  {x : X | IsBranchPoint f x}

/-- The image of a neighborhood of `x : X` under `f : X → E` coincides with the image of a
smoothly embedded `2`-dimensional submanifold patch `g '' Ω` (`Ω ⊆ Plane` open, `g` a `C^∞`
embedding and immersion). -/
@[expose] public def IsLocallySmoothImageAt
    {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : X → E) (x : X) : Prop :=
  ∃ (U : Set X) (Ω : Set Plane) (g : Plane → E),
    IsOpen U ∧ x ∈ U ∧ IsOpen Ω ∧
    ContDiffOn ℝ ∞ g Ω ∧
    IsEmbedding (fun u : ↥Ω ↦ g u.val) ∧
    (∀ u ∈ Ω, Injective (fderiv ℝ g u)) ∧
    f '' U = g '' Ω

/-- A **false branch point** (Ilmanen 1995, p. 21): a branch point whose local image is
nevertheless a smoothly embedded surface patch. -/
@[expose] public def IsFalseBranchPoint
    {X E : Type*} [TopologicalSpace X] [ChartedSpace Plane X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : X → E) (x : X) : Prop :=
  IsBranchPoint f x ∧ IsLocallySmoothImageAt f x

/-- A **true branch point** (Ilmanen 1995, p. 21): a branch point whose local image is not a
smoothly embedded surface patch. -/
@[expose] public def IsTrueBranchPoint
    {X E : Type*} [TopologicalSpace X] [ChartedSpace Plane X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : X → E) (x : X) : Prop :=
  IsBranchPoint f x ∧ ¬ IsLocallySmoothImageAt f x

/-- Concrete non-vacuity check: the double cover `z ↦ (z², 0)` from `ℝ × ℝ` into `ℝ³` has a
**false branch point** at `(0, 0)`. -/
public theorem isFalseBranchPoint_complexSq_zero :
    let f : Plane → EuclideanSpace ℝ (Fin 3) :=
      fun p ↦ WithLp.toLp 2 ![p.1 ^ 2 - p.2 ^ 2, 2 * p.1 * p.2, 0]
    IsFalseBranchPoint f (0, 0) := by
  intro f
  refine ⟨?_, univ, univ, fun p ↦ WithLp.toLp 2 ![p.1, p.2, 0], isOpen_univ, mem_univ _,
    isOpen_univ, ?_, ?_, ?_, ?_⟩
  · -- Branch point: fderiv ℝ f (0, 0) = 0, not injective
    have hf_fd : HasFDerivAt f (0 : Plane →L[ℝ] EuclideanSpace ℝ (Fin 3)) (0, 0) := by
      let L0 : Plane →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
      let L1 : Plane →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
      have h0 : HasFDerivAt (fun p : Plane ↦ p.1 ^ 2 - p.2 ^ 2) (0 : Plane →L[ℝ] ℝ) (0, 0) := by
        have hp1 : HasFDerivAt (fun p : Plane ↦ p.1 ^ 2) (0 : Plane →L[ℝ] ℝ) (0, 0) :=
          ((L0.hasFDerivAt (x := (0, 0))).pow 2).congr_fderiv (by ext <;> simp [L0])
        have hp2 : HasFDerivAt (fun p : Plane ↦ p.2 ^ 2) (0 : Plane →L[ℝ] ℝ) (0, 0) :=
          ((L1.hasFDerivAt (x := (0, 0))).pow 2).congr_fderiv (by ext <;> simp [L1])
        exact (hp1.sub hp2).congr_fderiv (by ext <;> simp)
      have h1 : HasFDerivAt (fun p : Plane ↦ 2 * p.1 * p.2) (0 : Plane →L[ℝ] ℝ) (0, 0) := by
        have hm := ((L0.hasFDerivAt (x := (0, 0))).const_mul 2).mul (L1.hasFDerivAt (x := (0, 0)))
        exact hm.congr_fderiv (by ext <;> simp [L0, L1])
      have h2 : HasFDerivAt (fun _ : Plane ↦ (0 : ℝ)) (0 : Plane →L[ℝ] ℝ) (0, 0) := hasFDerivAt_const 0 (0, 0)
      have hpi_gen : ∀ i : Fin 3,
          HasFDerivAt (fun p : Plane ↦ (![p.1 ^ 2 - p.2 ^ 2, 2 * p.1 * p.2, 0] : Fin 3 → ℝ) i)
            (0 : Plane →L[ℝ] ℝ) (0, 0) := fun i ↦ by
        fin_cases i
        · exact h0
        · exact h1
        · exact h2
      have hpi : HasFDerivAt (fun p : Plane ↦ (![p.1 ^ 2 - p.2 ^ 2, 2 * p.1 * p.2, 0] : Fin 3 → ℝ))
          (0 : Plane →L[ℝ] Fin 3 → ℝ) (0, 0) :=
        (hasFDerivAt_pi.mpr hpi_gen).congr_fderiv (by ext <;> simp)
      exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp
        (0, 0) hpi |>.congr_fderiv (by ext <;> simp)
    have hmf : mfderiv IP 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f (0, 0) = 0 := by
      rw [mfderiv_eq_fderiv, hf_fd.fderiv]; ext; simp
    intro hinj
    have h01 : ((1, 0) : Plane) = ((0, 0) : Plane) := hinj (by
      change (mfderiv IP 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f (0, 0)) (1, 0) =
        (mfderiv IP 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f (0, 0)) (0, 0)
      rw [hmf]; rfl)
    norm_num at h01
  · -- ContDiffOn ℝ ∞ g univ
    let gL : Plane →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 3 ↦
          match i with
          | 0 => ContinuousLinearMap.fst ℝ ℝ ℝ
          | 1 => ContinuousLinearMap.snd ℝ ℝ ℝ
          | 2 => 0)
    have heq : (fun p : Plane ↦ WithLp.toLp 2 ![p.1, p.2, 0]) = gL := by
      ext p i; fin_cases i <;> simp [gL]
    rw [heq]; exact gL.contDiff.contDiffOn
  · -- IsEmbedding (fun u : ↥univ ↦ g u.val)
    let g : Plane → EuclideanSpace ℝ (Fin 3) := fun p ↦ WithLp.toLp 2 ![p.1, p.2, 0]
    let p_inv : EuclideanSpace ℝ (Fin 3) → Plane := fun v ↦ (v 0, v 1)
    have hg_c : Continuous g :=
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
        (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)
    have hp_c : Continuous p_inv :=
      (EuclideanSpace.proj (0 : Fin 3)).continuous.prodMk (EuclideanSpace.proj (1 : Fin 3)).continuous
    have hleft : LeftInverse p_inv g := fun p ↦ by ext <;> simp [p_inv, g]
    have hemb : IsEmbedding g := hleft.isClosedEmbedding hp_c hg_c |>.isEmbedding
    exact hemb.comp IsEmbedding.subtypeVal
  · -- Injective (fderiv ℝ g u)
    let gL : Plane →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 3 ↦
          match i with
          | 0 => ContinuousLinearMap.fst ℝ ℝ ℝ
          | 1 => ContinuousLinearMap.snd ℝ ℝ ℝ
          | 2 => 0)
    have heq : (fun p : Plane ↦ WithLp.toLp 2 ![p.1, p.2, 0]) = gL := by
      ext p i; fin_cases i <;> simp [gL]
    intro u _ v₁ v₂ hv
    rw [heq, gL.fderiv] at hv
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) hv
    have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 1) hv
    simp [gL] at h0 h1
    exact Prod.ext h0 h1
  · -- f '' univ = g '' univ (surjectivity of z ↦ z² on ℂ)
    ext v; constructor
    · rintro ⟨p, _, rfl⟩
      exact ⟨(p.1 ^ 2 - p.2 ^ 2, 2 * p.1 * p.2), mem_univ _, by ext i; fin_cases i <;> simp [f]⟩
    · rintro ⟨q, _, rfl⟩
      let w : ℂ := ⟨q.1, q.2⟩
      by_cases hw : w = 0
      · refine ⟨(0, 0), mem_univ _, ?_⟩
        have hq1 : q.1 = 0 := congrArg Complex.re hw
        have hq2 : q.2 = 0 := congrArg Complex.im hw
        ext i; fin_cases i <;> simp [f, hq1, hq2]
      · let z : ℂ := Complex.exp (Complex.log w / 2)
        have hz_sq : z ^ 2 = w := by
          dsimp only [z]; rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hw]
        refine ⟨(z.re, z.im), mem_univ _, ?_⟩
        have hre : z.re ^ 2 - z.im ^ 2 = q.1 := by
          have := congrArg Complex.re hz_sq
          simpa [sq, Complex.mul_re, w] using this
        have him : 2 * z.re * z.im = q.2 := by
          have := congrArg Complex.im hz_sq
          simp only [sq, Complex.mul_im, w] at this
          linarith
        ext i; fin_cases i <;> simp [f, hre, him]

end BranchPointPredicates

/-! ## Section 2: Global conformal puncture-filling branched self-shrinker -/

section MainTheorem

private lemma chartAt_planeOfComplex_apply {X : Type*} [TopologicalSpace X] [cX : ChartedSpace ℂ X]
    (x y : X) :
    letI : ChartedSpace Plane X := @chartedSpacePlaneOfComplex X _ cX
    chartAt Plane x y = Complex.equivRealProdCLM (chartAt ℂ x y) := rfl

private lemma chartAt_planeOfComplex_symm_apply {X : Type*} [TopologicalSpace X] [cX : ChartedSpace ℂ X]
    (x : X) (p : Plane) :
    letI : ChartedSpace Plane X := @chartedSpacePlaneOfComplex X _ cX
    (chartAt Plane x).symm p = (chartAt ℂ x).symm (Complex.equivRealProdCLM.symm p) := rfl

private lemma chartAt_planeOfComplex_source {X : Type*} [TopologicalSpace X] [cX : ChartedSpace ℂ X]
    (x : X) :
    letI : ChartedSpace Plane X := @chartedSpacePlaneOfComplex X _ cX
    (chartAt Plane x).source = (chartAt ℂ x).source := by
  let _ : ChartedSpace Plane X := @chartedSpacePlaneOfComplex X _ cX
  change ((chartAt ℂ x).trans complexToPlaneCLE.toHomeomorph.toOpenPartialHomeomorph).source = _
  simp [Homeomorph.toOpenPartialHomeomorph_source]

private lemma chartAt_planeOfComplex_target {X : Type*} [TopologicalSpace X] [cX : ChartedSpace ℂ X]
    (x : X) :
    letI : ChartedSpace Plane X := @chartedSpacePlaneOfComplex X _ cX
    (chartAt Plane x).target = Complex.equivRealProdCLM.symm ⁻¹' (chartAt ℂ x).target := by
  let _ : ChartedSpace Plane X := @chartedSpacePlaneOfComplex X _ cX
  change ((chartAt ℂ x).trans complexToPlaneCLE.toHomeomorph.toOpenPartialHomeomorph).target = _
  ext p
  simp [Homeomorph.toOpenPartialHomeomorph_target,
    Homeomorph.toOpenPartialHomeomorph_symm_apply, complexToPlaneCLE]

/-- Helper: every subset of a closed discrete set is closed. -/
private lemma isClosed_of_subset_closed_discrete {X : Type*} [TopologicalSpace X]
    {S T : Set X} (hST : S ⊆ T) (hT_cl : IsClosed T) (hT_disc : IsDiscrete T) :
    IsClosed S := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  have hxT : x ∈ T := hT_cl.closure_subset (closure_mono hST hx)
  have hnhd : 𝓝[T] x = pure x := isDiscrete_iff_nhdsWithin.mp hT_disc x hxT
  have hmem : ({x} : Set X) ∈ 𝓝[T] x := by rw [hnhd]; exact mem_pure.mpr rfl
  obtain ⟨U, hU, hUT⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hmem
  have hne : (U ∩ S).Nonempty := (mem_closure_iff_nhds.mp hx) U hU
  obtain ⟨y, hyU, hyS⟩ := hne
  have hyx : y = x := hUT ⟨hyU, hST hyS⟩
  rwa [← hyx]

/-- The derivatives in real and complex charts agree up to the linear equivalence `Complex.equivRealProdCLM`. -/
public lemma injective_mfderiv_IP_iff_IC
    {X E : Type*} [TopologicalSpace X] [cX : ChartedSpace ℂ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : X → E) (x : X) :
    letI : ChartedSpace Plane X := @chartedSpacePlaneOfComplex X _ cX
    Injective (mfderiv IP 𝓘(ℝ, E) f x) ↔ Injective (mfderiv IC 𝓘(ℝ, E) f x) := by
  let _ : ChartedSpace Plane X := @chartedSpacePlaneOfComplex X _ cX
  have hcast :
      (mfderiv IP 𝓘(ℝ, E) f x : Plane →L[ℝ] E) =
        (mfderiv IC 𝓘(ℝ, E) f x : ℂ →L[ℝ] E).comp
          Complex.equivRealProdCLM.symm.toContinuousLinearMap := by
    let gP : Plane → E := f ∘ (chartAt Plane x).symm
    let gC : ℂ → E := f ∘ (chartAt ℂ x).symm
    have hgP_eq : gP = gC ∘ Complex.equivRealProdCLM.symm := by
      ext p; simp [gP, gC, chartAt_planeOfComplex_symm_apply]
    have hx_eq : Complex.equivRealProdCLM.symm (chartAt Plane x x) = chartAt ℂ x x := by
      rw [chartAt_planeOfComplex_apply, Complex.equivRealProdCLM.symm_apply_apply]
    have hx_eq' : Complex.equivRealProdCLM (chartAt ℂ x x) = chartAt Plane x x := by
      rw [chartAt_planeOfComplex_apply]
    by_cases hmd : MDifferentiableAt IC 𝓘(ℝ, E) f x
    · have hmd' := hmd
      rw [mdifferentiableAt_iff] at hmd'
      have hdC : DifferentiableAt ℝ gC (chartAt ℂ x x) := by
        have h' : DifferentiableWithinAt ℝ gC univ (chartAt ℂ x x) := by
          simpa [extChartAt, range_id, gC] using hmd'.2
        exact h'.differentiableAt Filter.univ_mem
      have hdP : DifferentiableAt ℝ gP (chartAt Plane x x) := by
        rw [hgP_eq]
        have h1 : DifferentiableAt ℝ gC (Complex.equivRealProdCLM.symm (chartAt Plane x x)) := by
          rwa [hx_eq]
        exact h1.comp (chartAt Plane x x) Complex.equivRealProdCLM.symm.differentiableAt
      have hmdP : MDifferentiableAt IP 𝓘(ℝ, E) f x := by
        rw [mdifferentiableAt_iff]
        refine ⟨hmd'.1, ?_⟩
        simpa [extChartAt, range_id, gP] using hdP.differentiableWithinAt
      have hfdP : (mfderiv IP 𝓘(ℝ, E) f x : Plane →L[ℝ] E) = fderiv ℝ gP (chartAt Plane x x) := by
        ext v
        simp [mfderiv, ite_eq_left hmdP, writtenInExtChartAt, extChartAt, range_id, fderivWithin_univ, gP]
        rfl
      have hfdC : (mfderiv IC 𝓘(ℝ, E) f x : ℂ →L[ℝ] E) = fderiv ℝ gC (chartAt ℂ x x) := by
        ext v
        simp [mfderiv, ite_eq_left hmd, writtenInExtChartAt, extChartAt, range_id, fderivWithin_univ, gC]
        rfl
      rw [hfdP, hfdC, hgP_eq]
      have hd' : HasFDerivAt gC (fderiv ℝ gC (chartAt ℂ x x))
          (Complex.equivRealProdCLM.symm (chartAt Plane x x)) := by
        rw [hx_eq]; exact hdC.hasFDerivAt
      exact (hd'.comp (chartAt Plane x x) Complex.equivRealProdCLM.symm.hasFDerivAt).fderiv
    · have hmdP : ¬ MDifferentiableAt IP 𝓘(ℝ, E) f x := by
        intro h
        apply hmd
        rw [mdifferentiableAt_iff] at h ⊢
        refine ⟨h.1, ?_⟩
        have hdP : DifferentiableAt ℝ gP (chartAt Plane x x) := by
          have h' : DifferentiableWithinAt ℝ gP univ (chartAt Plane x x) := by
            simpa [extChartAt, range_id, gP] using h.2
          exact h'.differentiableAt Filter.univ_mem
        have hcomp : gC = gP ∘ Complex.equivRealProdCLM := by
          ext z; change gC z = gC (Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM z))
          rw [Complex.equivRealProdCLM.symm_apply_apply]
        have hdC : DifferentiableAt ℝ gC (chartAt ℂ x x) := by
          rw [hcomp]
          have h1 : DifferentiableAt ℝ gP (Complex.equivRealProdCLM (chartAt ℂ x x)) := by
            rwa [hx_eq']
          exact h1.comp (chartAt ℂ x x) Complex.equivRealProdCLM.differentiableAt
        simpa [extChartAt, range_id, gC] using hdC.differentiableWithinAt
      rw [mfderiv_zero_of_not_mdifferentiableAt hmdP, mfderiv_zero_of_not_mdifferentiableAt hmd]
      ext v; rfl
  constructor
  · intro hinj z₁ z₂ hz
    let c₁ : ℂ := z₁
    let c₂ : ℂ := z₂
    have h1 : Complex.equivRealProdCLM c₁ = Complex.equivRealProdCLM c₂ :=
      hinj (by
        have ha : (mfderiv IP 𝓘(ℝ, E) f x : Plane →L[ℝ] E) (Complex.equivRealProdCLM c₁) =
            (mfderiv IC 𝓘(ℝ, E) f x : ℂ →L[ℝ] E) c₁ := by
          rw [hcast]
          change (mfderiv IC 𝓘(ℝ, E) f x : ℂ →L[ℝ] E) (Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM c₁)) = _
          rw [Complex.equivRealProdCLM.symm_apply_apply]
        have hb : (mfderiv IP 𝓘(ℝ, E) f x : Plane →L[ℝ] E) (Complex.equivRealProdCLM c₂) =
            (mfderiv IC 𝓘(ℝ, E) f x : ℂ →L[ℝ] E) c₂ := by
          rw [hcast]
          change (mfderiv IC 𝓘(ℝ, E) f x : ℂ →L[ℝ] E) (Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM c₂)) = _
          rw [Complex.equivRealProdCLM.symm_apply_apply]
        exact ha.trans (hz.trans hb.symm))
    exact Complex.equivRealProdCLM.injective h1
  · intro hinj p₁ p₂ hp
    let q₁ : Plane := p₁
    let q₂ : Plane := p₂
    have h1 : Complex.equivRealProdCLM.symm q₁ = Complex.equivRealProdCLM.symm q₂ :=
      hinj (by
        have ha : (mfderiv IP 𝓘(ℝ, E) f x : Plane →L[ℝ] E) q₁ =
            (mfderiv IC 𝓘(ℝ, E) f x : ℂ →L[ℝ] E) (Complex.equivRealProdCLM.symm q₁) := by
          rw [hcast]; rfl
        have hb : (mfderiv IP 𝓘(ℝ, E) f x : Plane →L[ℝ] E) q₂ =
            (mfderiv IC 𝓘(ℝ, E) f x : ℂ →L[ℝ] E) (Complex.equivRealProdCLM.symm q₂) := by
          rw [hcast]; rfl
        exact ha.symm.trans (hp.trans hb))
    exact Complex.equivRealProdCLM.symm.injective h1

/-- Helper: `ContMDiff IC 𝓘(ℝ, E) ∞ f ↔ ContMDiff IP 𝓘(ℝ, E) ∞ f` under `chartedSpacePlaneOfComplex`. -/
private lemma contMDiff_IP_of_IC
    {X E : Type*} [TopologicalSpace X] [cX : ChartedSpace ℂ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} (hf : ContMDiff IC 𝓘(ℝ, E) ∞ f) :
    letI : ChartedSpace Plane X := @chartedSpacePlaneOfComplex X _ cX
    ContMDiff IP 𝓘(ℝ, E) ∞ f := by
  let _ : ChartedSpace Plane X := @chartedSpacePlaneOfComplex X _ cX
  intro x
  have hx := hf x
  rw [contMDiffAt_iff] at hx ⊢
  refine ⟨hx.1, ?_⟩
  have heq : (↑(extChartAt 𝓘(ℝ, E) (f x)) ∘ f ∘ ↑(extChartAt IP x).symm) =
      (↑(extChartAt 𝓘(ℝ, E) (f x)) ∘ f ∘ ↑(extChartAt IC x).symm) ∘ Complex.equivRealProdCLM.symm := by
    ext p; simp [extChartAt, chartAt_planeOfComplex_symm_apply]
  rw [heq]
  have hx_eq : Complex.equivRealProdCLM.symm (extChartAt IP x x) = extChartAt IC x x := by
    change Complex.equivRealProdCLM.symm (chartAt Plane x x) = chartAt ℂ x x
    rw [chartAt_planeOfComplex_apply, Complex.equivRealProdCLM.symm_apply_apply]
  have h1 : ContDiffWithinAt ℝ ∞ (↑(extChartAt 𝓘(ℝ, E) (f x)) ∘ f ∘ ↑(extChartAt IC x).symm) univ
      (Complex.equivRealProdCLM.symm (extChartAt IP x x)) := by
    rw [hx_eq]; simpa [range_id] using hx.2
  simpa [range_id] using h1.comp (extChartAt IP x x)
    Complex.equivRealProdCLM.symm.contDiff.contDiffWithinAt (fun _ _ ↦ mem_univ _)

private lemma pf_chartTransition_contDiffAt
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold IC ∞ X]
    {e₁ e₂ : OpenPartialHomeomorph X ℂ}
    (h₁ : e₁ ∈ IsManifold.maximalAtlas IC ∞ X) (h₂ : e₂ ∈ IsManifold.maximalAtlas IC ∞ X)
    {w : ℂ} (hw : w ∈ e₁.target) (hw₂ : e₁.symm w ∈ e₂.source) :
    ContDiffAt ℝ ∞ (e₂ ∘ e₁.symm) w :=
  ((contMDiffAt_of_mem_maximalAtlas h₂ hw₂).comp w
    (contMDiffAt_symm_of_mem_maximalAtlas h₁ hw)).contDiffAt

/-- Helper: given an open subset `V` of a complex manifold with a smooth `IC` immersion
`θ_map : X → E` whose local chart representations solve the shrinker PDE
`chartMeanCurvatureVector + (1/2) • chartNormalPosition = 0`, construct a smooth conformal
chart in `maximalAtlas IC ∞ X` around `x` solving denominator-free eq. (5). -/
private lemma exists_conformal_chart_eq5_at_regular
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : EmbeddedShrinkerChartAtlas E)
    {ι : Type*} {φ : ι → 𝔻* → A.manifold} {c : ι → E}
    (hφ_emb : ∀ i, IsOpenEmbedding (φ i))
    (hφ_atlas : ∀ i,
      letI : ChartedSpace ℂ A.manifold := atlasChartedSpaceComplex A
      PunctureFilling.puncturedDiscChart (hφ_emb i) ∈ IsManifold.maximalAtlas IC ∞ A.manifold)
    (y : A.manifold) :
    letI : ChartedSpace ℂ A.manifold := atlasChartedSpaceComplex A
    haveI : IsManifold IC ∞ A.manifold := atlasIsManifoldComplex A
    let X := PunctureFilling φ
    letI : ChartedSpace ℂ X := PunctureFilling.chartedSpace hφ_emb
    letI : IsManifold IC ∞ X := PunctureFilling.isManifold hφ_emb hφ_atlas
    let θ_map : X → E := PunctureFilling.extend A.immersion c
    ∃ e ∈ IsManifold.maximalAtlas IC ∞ X,
      PunctureFilling.incl φ y ∈ e.source ∧
      ContDiffOn ℝ ∞ (θ_map ∘ e.symm) e.target ∧
      (∀ w ∈ e.target,
        ‖fderiv ℝ (θ_map ∘ e.symm) w 1‖ = ‖fderiv ℝ (θ_map ∘ e.symm) w Complex.I‖ ∧
        ⟪fderiv ℝ (θ_map ∘ e.symm) w 1, fderiv ℝ (θ_map ∘ e.symm) w Complex.I⟫_ℝ = 0 ∧
        Δ (θ_map ∘ e.symm) w + (1 / 2 : ℝ) •
          (‖fderiv ℝ (θ_map ∘ e.symm) w 1‖ ^ 2 • (θ_map ∘ e.symm) w -
            ⟪(θ_map ∘ e.symm) w, fderiv ℝ (θ_map ∘ e.symm) w 1⟫_ℝ • fderiv ℝ (θ_map ∘ e.symm) w 1 -
            ⟪(θ_map ∘ e.symm) w, fderiv ℝ (θ_map ∘ e.symm) w Complex.I⟫_ℝ •
              fderiv ℝ (θ_map ∘ e.symm) w Complex.I) = 0) := by
  let _ : ChartedSpace ℂ A.manifold := atlasChartedSpaceComplex A
  have _ : IsManifold IC ∞ A.manifold := atlasIsManifoldComplex A
  let X := PunctureFilling φ
  let _ : ChartedSpace ℂ X := PunctureFilling.chartedSpace hφ_emb
  let _ : IsManifold IC ∞ X := PunctureFilling.isManifold hφ_emb hφ_atlas
  let θ_map : X → E := PunctureFilling.extend A.immersion c
  let e₀ : OpenPartialHomeomorph X ℂ := chartAt ℂ (PunctureFilling.incl φ y)
  have hy_e₀ : PunctureFilling.incl φ y ∈ e₀.source := mem_chart_source ℂ _
  have he₀_target : e₀.target = (chartAt ℂ y).target := PunctureFilling.chartAt_incl_target hφ_emb y
  have he₀_symm : ∀ w ∈ (chartAt ℂ y).target, e₀.symm w = PunctureFilling.incl φ ((chartAt ℂ y).symm w) :=
    fun w _ ↦ PunctureFilling.chartAt_incl_symm_apply hφ_emb y w
  have hθ_e₀_eq : ∀ w ∈ e₀.target, (θ_map ∘ e₀.symm) w = A.immersion ((chartAt ℂ y).symm w) := by
    intro w hw
    change PunctureFilling.extend A.immersion c (e₀.symm w) = _
    rw [he₀_symm w (he₀_target ▸ hw), PunctureFilling.extend_incl]
  have hchart_imm : ∀ (p : A.manifold) (w : ℂ), w ∈ (chartAt ℂ p).target →
      ∃ hwV : complexToPlaneCLE w ∈ A.V (A.chosenIdx p),
        (chartAt ℂ p).symm w = A.ιMap (A.chosenIdx p) ⟨complexToPlaneCLE w, hwV⟩ ∧
        A.immersion ((chartAt ℂ p).symm w) = A.G (A.chosenIdx p) (complexToPlaneCLE w) := by
    intro p w hw
    have hwV : complexToPlaneCLE w ∈ A.V (A.chosenIdx p) := by
      have h1 : complexToPlaneCLE w ∈ (A.sheetChart (A.chosenIdx p)).target := hw.2
      rwa [A.sheetChart_target] at h1
    refine ⟨hwV, A.sheetChart_symm_apply (A.chosenIdx p) (complexToPlaneCLE w) hwV, ?_⟩
    change A.immersion ((A.sheetChart (A.chosenIdx p)).symm (complexToPlaneCLE w)) = _
    rw [A.sheetChart_symm_apply (A.chosenIdx p) (complexToPlaneCLE w) hwV]; rfl
  have hθ_e₀_sm : ContDiffOn ℝ ∞ (θ_map ∘ e₀.symm) e₀.target := by
    intro w hw
    have hw_y : w ∈ (chartAt ℂ y).target := he₀_target ▸ hw
    obtain ⟨hwV, _, _⟩ := hchart_imm y w hw_y
    have hsm_k : ContDiffOn ℝ ∞ (A.G (A.chosenIdx y) ∘ complexToPlaneCLE)
        (complexToPlaneCLE ⁻¹' A.V (A.chosenIdx y)) :=
      (A.smooth (A.chosenIdx y)).comp complexToPlaneCLE.contDiff.contDiffOn (fun _ hz ↦ hz)
    have heq_ev : (θ_map ∘ e₀.symm) =ᶠ[𝓝 w] (A.G (A.chosenIdx y) ∘ complexToPlaneCLE) := by
      filter_upwards [e₀.open_target.mem_nhds hw] with ζ hζ
      rw [hθ_e₀_eq ζ hζ]
      exact (hchart_imm y ζ (he₀_target ▸ hζ)).choose_spec.2
    exact ((hsm_k.contDiffAt ((complexToPlaneCLE.continuous.isOpen_preimage _
      (A.isOpen_V (A.chosenIdx y))).mem_nhds hwV)).congr_of_eventuallyEq heq_ev).contDiffWithinAt
  have hθ_e₀_imm : ∀ w ∈ e₀.target, Injective (fderiv ℝ (θ_map ∘ e₀.symm) w) := by
    intro w hw
    have hw_y : w ∈ (chartAt ℂ y).target := he₀_target ▸ hw
    obtain ⟨hwV, _, _⟩ := hchart_imm y w hw_y
    have heq_ev : (θ_map ∘ e₀.symm) =ᶠ[𝓝 w] (A.G (A.chosenIdx y) ∘ complexToPlaneCLE) := by
      filter_upwards [e₀.open_target.mem_nhds hw] with ζ hζ
      rw [hθ_e₀_eq ζ hζ]
      exact (hchart_imm y ζ (he₀_target ▸ hζ)).choose_spec.2
    have hGk_imm : Injective (fderiv ℝ (A.G (A.chosenIdx y)) (complexToPlaneCLE w)) :=
      ((A.chart (A.chosenIdx y)).regular.2.2 (complexToPlaneCLE w) hwV).2.2.1
    rw [heq_ev.fderiv_eq]
    have hfd := (((A.smooth (A.chosenIdx y)).contDiffAt
      ((A.isOpen_V (A.chosenIdx y)).mem_nhds hwV)).differentiableAt (by simp)).hasFDerivAt.comp w
      complexToPlaneCLE.toContinuousLinearMap.hasFDerivAt
    rw [hfd.fderiv]
    exact hGk_imm.comp complexToPlaneCLE.injective
  -- Apply exists_smooth_conformal_chart_at on e₀.target
  obtain ⟨h, hw0_h, hh_sub, _, hh_sm, hh_ism, hh_conf⟩ :=
    exists_smooth_conformal_chart_at e₀.open_target hθ_e₀_sm hθ_e₀_imm (e₀.map_source hy_e₀)
  let e : OpenPartialHomeomorph X ℂ := e₀.trans h
  have hbij_h_inv : ∀ ζ ∈ h.target, Bijective (fderiv ℝ (⇑h.symm) ζ) := fun ζ hζ ↦ by
    have h1 := ((hh_sm.contDiffAt (h.open_source.mem_nhds (h.map_target hζ))).differentiableAt (by simp)).hasFDerivAt
    have h2 := ((hh_ism.contDiffAt (h.open_target.mem_nhds hζ)).differentiableAt (by simp)).hasFDerivAt
    have hcomp := (h1.comp ζ h2).congr_of_eventuallyEq
      (Filter.eventually_of_mem (h.open_target.mem_nhds hζ) fun ξ hξ ↦ (h.right_inv hξ).symm)
    have hlin := hcomp.unique (hasFDerivAt_id ζ)
    have hinj : Injective (fderiv ℝ (⇑h.symm) ζ) := fun u₁ u₂ hu ↦ by
      calc u₁ = fderiv ℝ (⇑h) (h.symm ζ) (fderiv ℝ (⇑h.symm) ζ u₁) := (DFunLike.congr_fun hlin u₁).symm
        _ = fderiv ℝ (⇑h) (h.symm ζ) (fderiv ℝ (⇑h.symm) ζ u₂) := by rw [hu]
        _ = u₂ := DFunLike.congr_fun hlin u₂
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hpos_all : ∀ ζ ∈ e.target, 0 < ‖fderiv ℝ (θ_map ∘ e.symm) ζ 1‖ := fun ζ hζ ↦ by
    rw [norm_pos_iff]
    intro h0
    have hfd := (((hθ_e₀_sm.contDiffAt (e₀.open_target.mem_nhds (hh_sub (h.map_target hζ.1)))).differentiableAt (by simp)).hasFDerivAt.comp
      ζ ((hh_ism.contDiffAt (h.open_target.mem_nhds hζ.1)).differentiableAt (by simp)).hasFDerivAt).fderiv
    have hinj := (hθ_e₀_imm (h.symm ζ) (hh_sub (h.map_target hζ.1))).comp (hbij_h_inv ζ hζ.1).1
    have h0' : fderiv ℝ ((θ_map ∘ e₀.symm) ∘ h.symm) ζ 1 = 0 := h0
    rw [hfd] at h0'
    exact one_ne_zero (hinj (by simpa using h0'))
  refine ⟨e, ?_, ⟨hy_e₀, hw0_h⟩, ?_, ?_⟩
  · -- e ∈ maximalAtlas IC ∞ X
    have he0_mem : e₀ ∈ IsManifold.maximalAtlas IC ∞ X :=
      IsManifold.chart_mem_maximalAtlas (PunctureFilling.incl φ y)
    have hh_mem : h ∈ contDiffGroupoid ∞ IC := by
      simp only [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid,
        modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id,
        preimage_id_eq, range_id, inter_univ]
      exact ⟨hh_sm, hh_ism⟩
    intro e' he'
    have hcomp := IsManifold.compatible_of_mem_maximalAtlas he0_mem
      (IsManifold.subset_maximalAtlas he')
    constructor
    · change (e₀ ≫ₕ h).symm ≫ₕ e' ∈ contDiffGroupoid ∞ IC
      rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc]
      exact (contDiffGroupoid ∞ IC).trans ((contDiffGroupoid ∞ IC).symm hh_mem) hcomp
    · change e'.symm ≫ₕ (e₀ ≫ₕ h) ∈ contDiffGroupoid ∞ IC
      rw [← OpenPartialHomeomorph.trans_assoc]
      exact (contDiffGroupoid ∞ IC).trans ((contDiffGroupoid ∞ IC).symm hcomp) hh_mem
  · -- ContDiffOn ℝ ∞ (θ_map ∘ e.symm) e.target
    exact hθ_e₀_sm.comp (hh_ism.mono fun w hw ↦ hw.1) (fun w hw ↦ hh_sub (h.map_target hw.1))
  · -- Conformality & denominator-free eq. (5) on e.target
    intro w hw
    have hw_ht : w ∈ h.target := hw.1
    have hconf_w := hh_conf w hw_ht
    have hpos_w : 0 < ‖fderiv ℝ (θ_map ∘ e.symm) w 1‖ := hpos_all w hw
    refine ⟨hconf_w.1, hconf_w.2, ?_⟩
    let fC : ℂ → E := θ_map ∘ e.symm
    let fP : Plane → E := fC ∘ complexToPlaneCLE.symm
    let zP : Plane := complexToPlaneCLE w
    let ψ : Plane → A.manifold := fun p ↦ (chartAt ℂ y).symm (h.symm (complexToPlaneCLE.symm p))
    let V₀ : Set Plane := complexToPlaneCLE '' e.target
    have hfC_sm : ContDiffOn ℝ ∞ fC e.target :=
      hθ_e₀_sm.comp (hh_ism.mono fun u hu ↦ hu.1) (fun u hu ↦ hh_sub (h.map_target hu.1))
    have hV₀_open : IsOpen V₀ := complexToPlaneCLE.toHomeomorph.isOpenMap _ e.open_target
    have hzP_mem : zP ∈ V₀ := ⟨w, hw, rfl⟩
    have hfP_eq : ∀ p ∈ V₀, A.immersion (ψ p) = fP p := fun p ⟨ζ, hζ, hζp⟩ ↦ by
      have h1 : complexToPlaneCLE.symm p = ζ := by rw [← hζp, complexToPlaneCLE.symm_apply_apply]
      change A.immersion ((chartAt ℂ y).symm (h.symm (complexToPlaneCLE.symm p))) =
        θ_map (e₀.symm (h.symm (complexToPlaneCLE.symm p)))
      rw [h1]
      exact (hθ_e₀_eq (h.symm ζ) (hh_sub (h.map_target hζ.1))).symm
    let φ_loc : Plane → Plane := fun p ↦ complexToPlaneCLE (h.symm (complexToPlaneCLE.symm p))
    have hφ_cd : ContDiffAt ℝ 2 φ_loc zP := by
      have hh_at : ContDiffAt ℝ ∞ (fun p : Plane ↦ h.symm (complexToPlaneCLE.symm p)) zP :=
        (hh_ism.contDiffAt (by
          rw [show complexToPlaneCLE.symm zP = w from complexToPlaneCLE.symm_apply_apply w]
          exact h.open_target.mem_nhds hw_ht)).comp
          zP complexToPlaneCLE.symm.toContinuousLinearMap.contDiff.contDiffAt
      exact (complexToPlaneCLE.toContinuousLinearMap.contDiff.contDiffAt.comp zP hh_at).of_le (by simp)
    have hφ_inj : Injective (fderiv ℝ φ_loc zP) := by
      have hh_at : HasFDerivAt (fun p : Plane ↦ h.symm (complexToPlaneCLE.symm p))
          ((fderiv ℝ (⇑h.symm) w).comp complexToPlaneCLE.symm.toContinuousLinearMap) zP := by
        have h0 : HasFDerivAt (⇑h.symm) (fderiv ℝ (⇑h.symm) w) (complexToPlaneCLE.symm zP) := by
          rw [show complexToPlaneCLE.symm zP = w from complexToPlaneCLE.symm_apply_apply w]
          exact ((hh_ism.contDiffAt (h.open_target.mem_nhds hw_ht)).differentiableAt (by simp)).hasFDerivAt
        exact h0.comp zP complexToPlaneCLE.symm.toContinuousLinearMap.hasFDerivAt
      have hfd : fderiv ℝ φ_loc zP = complexToPlaneCLE.toContinuousLinearMap.comp
          ((fderiv ℝ (⇑h.symm) w).comp complexToPlaneCLE.symm.toContinuousLinearMap) :=
        (complexToPlaneCLE.toContinuousLinearMap.hasFDerivAt.comp zP hh_at).fderiv
      rw [hfd]
      exact complexToPlaneCLE.injective.comp ((hbij_h_inv w hw_ht).1.comp complexToPlaneCLE.symm.injective)
    have hψ_ev : ∀ᶠ p in 𝓝 zP, ∃ hp : φ_loc p ∈ A.V (A.chosenIdx y), ψ p = A.ιMap (A.chosenIdx y) ⟨φ_loc p, hp⟩ := by
      filter_upwards [hV₀_open.mem_nhds hzP_mem] with p ⟨ζ, hζ, hζp⟩
      have h1 : complexToPlaneCLE.symm p = ζ := by rw [← hζp, complexToPlaneCLE.symm_apply_apply]
      have hζ_y : h.symm (complexToPlaneCLE.symm p) ∈ (chartAt ℂ y).target := by
        rw [h1]; exact he₀_target ▸ hh_sub (h.map_target hζ.1)
      obtain ⟨hpV, hsymm_ι, _⟩ := hchart_imm y (h.symm (complexToPlaneCLE.symm p)) hζ_y
      exact ⟨hpV, hsymm_ι⟩
    have hfd_fP_ev : ∀ ζ ∈ e.target,
        fderiv ℝ fP (complexToPlaneCLE ζ) =
          (fderiv ℝ fC ζ).comp complexToPlaneCLE.symm.toContinuousLinearMap := fun ζ hζ ↦ by
      have hd : HasFDerivAt fC (fderiv ℝ fC ζ) (complexToPlaneCLE.symm (complexToPlaneCLE ζ)) := by
        rw [complexToPlaneCLE.symm_apply_apply]
        exact ((hfC_sm.contDiffAt (e.open_target.mem_nhds hζ)).differentiableAt (by simp)).hasFDerivAt
      exact (hd.comp (complexToPlaneCLE ζ) complexToPlaneCLE.symm.toContinuousLinearMap.hasFDerivAt).fderiv
    have hcpl_1 : complexToPlaneCLE.symm (1, 0) = (1 : ℂ) := by
      apply complexToPlaneCLE.injective; simp [complexToPlaneCLE]
    have hcpl_I : complexToPlaneCLE.symm (0, 1) = Complex.I := by
      apply complexToPlaneCLE.injective; simp [complexToPlaneCLE]
    have hfev_eq : (A.immersion ∘ ψ) =ᶠ[𝓝 zP] fP :=
      Filter.eventually_of_mem (hV₀_open.mem_nhds hzP_mem) hfP_eq
    have hres := isConformalParamAt_of_isothermal_immersion A hV₀_open hzP_mem hφ_cd hφ_inj hψ_ev
      (fun p hp ↦ by
        obtain ⟨ζ, hζ, rfl⟩ := hp
        have heq_p : (A.immersion ∘ ψ) =ᶠ[𝓝 (complexToPlaneCLE ζ)] fP :=
          Filter.eventually_of_mem (hV₀_open.mem_nhds ⟨ζ, hζ, rfl⟩) hfP_eq
        rw [heq_p.fderiv_eq, hfd_fP_ev ζ hζ]
        change ‖fderiv ℝ fC ζ (complexToPlaneCLE.symm (1, 0))‖ = ‖fderiv ℝ fC ζ (complexToPlaneCLE.symm (0, 1))‖
        rw [hcpl_1, hcpl_I]; exact (hh_conf ζ hζ.1).1)
      (fun p hp ↦ by
        obtain ⟨ζ, hζ, rfl⟩ := hp
        have heq_p : (A.immersion ∘ ψ) =ᶠ[𝓝 (complexToPlaneCLE ζ)] fP :=
          Filter.eventually_of_mem (hV₀_open.mem_nhds ⟨ζ, hζ, rfl⟩) hfP_eq
        rw [heq_p.fderiv_eq, hfd_fP_ev ζ hζ]
        change 0 < ‖fderiv ℝ fC ζ (complexToPlaneCLE.symm (1, 0))‖
        rw [hcpl_1]; exact hpos_all ζ hζ)
      (fun p hp ↦ by
        obtain ⟨ζ, hζ, rfl⟩ := hp
        have heq_p : (A.immersion ∘ ψ) =ᶠ[𝓝 (complexToPlaneCLE ζ)] fP :=
          Filter.eventually_of_mem (hV₀_open.mem_nhds ⟨ζ, hζ, rfl⟩) hfP_eq
        rw [heq_p.fderiv_eq, hfd_fP_ev ζ hζ]
        change ⟪fderiv ℝ fC ζ (complexToPlaneCLE.symm (1, 0)), fderiv ℝ fC ζ (complexToPlaneCLE.symm (0, 1))⟫_ℝ = 0
        rw [hcpl_1, hcpl_I]; exact (hh_conf ζ hζ.1).2)
    have hD_fC : DifferentiableAt ℝ (fderiv ℝ fC) w :=
      ((hfC_sm.contDiffAt (e.open_target.mem_nhds hw)).fderiv_right
        (m := (1 : ℕ∞ω)) (by simp)).differentiableAt (by norm_num)
    have hlap_eq : Δ fC w =
        fderiv ℝ (fun p ↦ fderiv ℝ fP p (1, 0)) zP (1, 0) +
        fderiv ℝ (fun p ↦ fderiv ℝ fP p (0, 1)) zP (0, 1) := by
      rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hD_fC]
      have h1_ev : (fun p : Plane ↦ fderiv ℝ fP p (1, 0)) =ᶠ[𝓝 zP]
          fun p ↦ fderiv ℝ fC (complexToPlaneCLE.symm p) 1 := by
        filter_upwards [hV₀_open.mem_nhds hzP_mem] with p ⟨ζ, hζ, hζp⟩
        rw [← hζp, hfd_fP_ev ζ hζ]
        change fderiv ℝ fC ζ (complexToPlaneCLE.symm (1, 0)) = fderiv ℝ fC (complexToPlaneCLE.symm (complexToPlaneCLE ζ)) 1
        rw [hcpl_1, complexToPlaneCLE.symm_apply_apply]
      have h2_ev : (fun p : Plane ↦ fderiv ℝ fP p (0, 1)) =ᶠ[𝓝 zP]
          fun p ↦ fderiv ℝ fC (complexToPlaneCLE.symm p) Complex.I := by
        filter_upwards [hV₀_open.mem_nhds hzP_mem] with p ⟨ζ, hζ, hζp⟩
        rw [← hζp, hfd_fP_ev ζ hζ]
        change fderiv ℝ fC ζ (complexToPlaneCLE.symm (0, 1)) = fderiv ℝ fC (complexToPlaneCLE.symm (complexToPlaneCLE ζ)) Complex.I
        rw [hcpl_I, complexToPlaneCLE.symm_apply_apply]
      have hd1 : DifferentiableAt ℝ (fun ζ : ℂ ↦ fderiv ℝ fC ζ 1) w :=
        (ContinuousLinearMap.apply ℝ E (1 : ℂ)).differentiableAt.comp w hD_fC
      have hd2 : DifferentiableAt ℝ (fun ζ : ℂ ↦ fderiv ℝ fC ζ Complex.I) w :=
        (ContinuousLinearMap.apply ℝ E Complex.I).differentiableAt.comp w hD_fC
      have hc1 : fderiv ℝ (fun p : Plane ↦ fderiv ℝ fC (complexToPlaneCLE.symm p) 1) zP (1, 0) =
          fderiv ℝ (fun ζ : ℂ ↦ fderiv ℝ fC ζ 1) w 1 := by
        have h0 := (show HasFDerivAt (fun ζ : ℂ ↦ fderiv ℝ fC ζ 1)
            (fderiv ℝ (fun ζ : ℂ ↦ fderiv ℝ fC ζ 1) w) (complexToPlaneCLE.symm zP) by
          rw [show complexToPlaneCLE.symm zP = w from complexToPlaneCLE.symm_apply_apply w]
          exact hd1.hasFDerivAt).comp zP complexToPlaneCLE.symm.toContinuousLinearMap.hasFDerivAt
        rw [show fderiv ℝ (fun p : Plane ↦ fderiv ℝ fC (complexToPlaneCLE.symm p) 1) zP = _ from h0.fderiv]
        change fderiv ℝ (fun ζ : ℂ ↦ fderiv ℝ fC ζ 1) w (complexToPlaneCLE.symm (1, 0)) = _
        rw [hcpl_1]
      have hc2 : fderiv ℝ (fun p : Plane ↦ fderiv ℝ fC (complexToPlaneCLE.symm p) Complex.I) zP (0, 1) =
          fderiv ℝ (fun ζ : ℂ ↦ fderiv ℝ fC ζ Complex.I) w Complex.I := by
        have h0 := (show HasFDerivAt (fun ζ : ℂ ↦ fderiv ℝ fC ζ Complex.I)
            (fderiv ℝ (fun ζ : ℂ ↦ fderiv ℝ fC ζ Complex.I) w) (complexToPlaneCLE.symm zP) by
          rw [show complexToPlaneCLE.symm zP = w from complexToPlaneCLE.symm_apply_apply w]
          exact hd2.hasFDerivAt).comp zP complexToPlaneCLE.symm.toContinuousLinearMap.hasFDerivAt
        rw [show fderiv ℝ (fun p : Plane ↦ fderiv ℝ fC (complexToPlaneCLE.symm p) Complex.I) zP = _ from h0.fderiv]
        change fderiv ℝ (fun ζ : ℂ ↦ fderiv ℝ fC ζ Complex.I) w (complexToPlaneCLE.symm (0, 1)) = _
        rw [hcpl_I]
      rw [h1_ev.fderiv_eq, h2_ev.fderiv_eq, hc1, hc2]
    have hfd_ev : ∀ᶠ p in 𝓝 zP, fderiv ℝ (A.immersion ∘ ψ) p = fderiv ℝ fP p :=
      Filter.eventually_of_mem (hV₀_open.mem_nhds hzP_mem) fun p hp ↦
        Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hV₀_open.mem_nhds hp) hfP_eq)
    have hd1_ev : (fun p ↦ fderiv ℝ (A.immersion ∘ ψ) p (1, 0)) =ᶠ[𝓝 zP] fun p ↦ fderiv ℝ fP p (1, 0) :=
      hfd_ev.mono fun p hp ↦ show fderiv ℝ (A.immersion ∘ ψ) p (1, 0) = fderiv ℝ fP p (1, 0) by rw [hp]
    have hd2_ev : (fun p ↦ fderiv ℝ (A.immersion ∘ ψ) p (0, 1)) =ᶠ[𝓝 zP] fun p ↦ fderiv ℝ fP p (0, 1) :=
      hfd_ev.mono fun p hp ↦ show fderiv ℝ (A.immersion ∘ ψ) p (0, 1) = fderiv ℝ fP p (0, 1) by rw [hp]
    have hpde : (‖fderiv ℝ fP zP (1, 0)‖ ^ 2)⁻¹ •
        (fderiv ℝ (fun p ↦ fderiv ℝ fP p (1, 0)) zP (1, 0) +
         fderiv ℝ (fun p ↦ fderiv ℝ fP p (0, 1)) zP (0, 1)) +
        (1 / 2 : ℝ) • chartNormalPosition fP frame 0 zP = 0 := by
      have hraw := hres.2
      have hnp : chartNormalPosition (A.immersion ∘ ψ) frame 0 zP = chartNormalPosition fP frame 0 zP := by
        simp only [chartNormalPosition, hfev_eq.self_of_nhds, hfev_eq.fderiv_eq]
      rw [hfev_eq.fderiv_eq, hd1_ev.fderiv_eq, hd2_ev.fderiv_eq, hnp] at hraw
      exact hraw
    have hd1_eq : fderiv ℝ fP zP (1, 0) = fderiv ℝ fC w 1 := by
      rw [hfd_fP_ev w hw]
      change fderiv ℝ fC w (complexToPlaneCLE.symm (1, 0)) = _; rw [hcpl_1]
    have hd2_eq : fderiv ℝ fP zP (0, 1) = fderiv ℝ fC w Complex.I := by
      rw [hfd_fP_ev w hw]
      change fderiv ℝ fC w (complexToPlaneCLE.symm (0, 1)) = _; rw [hcpl_I]
    have hnorm_eq : ‖fderiv ℝ fP zP (1, 0)‖ = ‖fderiv ℝ fC w 1‖ := by rw [hd1_eq]
    have hcancel : ‖fderiv ℝ fC w 1‖ ^ 2 * (‖fderiv ℝ fP zP (1, 0)‖ ^ 2)⁻¹ = 1 := by
      rw [hnorm_eq, mul_inv_cancel₀ (sq_pos_of_pos hpos_w).ne']
    have hsc : ‖fderiv ℝ fC w 1‖ ^ 2 •
        ((‖fderiv ℝ fP zP (1, 0)‖ ^ 2)⁻¹ •
          (fderiv ℝ (fun p ↦ fderiv ℝ fP p (1, 0)) zP (1, 0) +
           fderiv ℝ (fun p ↦ fderiv ℝ fP p (0, 1)) zP (0, 1)) +
         (1 / 2 : ℝ) • chartNormalPosition fP frame 0 zP) = 0 := by rw [hpde, smul_zero]
    simp only [smul_add, smul_smul, hcancel, one_smul] at hsc
    rw [← hlap_eq] at hsc
    have hperp_eq : ‖fderiv ℝ fC w 1‖ ^ 2 • chartNormalPosition fP frame 0 zP =
        ‖fderiv ℝ fC w 1‖ ^ 2 • fC w -
          ⟪fC w, fderiv ℝ fC w 1⟫_ℝ • fderiv ℝ fC w 1 -
          ⟪fC w, fderiv ℝ fC w Complex.I⟫_ℝ • fderiv ℝ fC w Complex.I := by
      let d₁ := fderiv ℝ fC w 1
      let d₂ := fderiv ℝ fC w Complex.I
      let s := ‖d₁‖
      have hconf_c : ‖d₁‖ = ‖d₂‖ ∧ ⟪d₁, d₂⟫_ℝ = 0 := hconf_w
      have hs2_ne : s ^ 2 ≠ 0 := (sq_pos_of_pos hpos_w).ne'
      have hsub_eq : Submodule.span ℝ (range fun i : Fin 2 ↦ fderiv ℝ fP zP (frame i)) =
          Submodule.span ℝ {d₁, d₂} := by
        congr 1; ext v; simp only [mem_range, mem_insert_iff, mem_singleton_iff]
        constructor
        · rintro ⟨i, rfl⟩; fin_cases i
          · left; exact hd1_eq
          · right; exact hd2_eq
        · rintro (rfl | rfl)
          · exact ⟨0, hd1_eq⟩
          · exact ⟨1, hd2_eq⟩
      let v_tan : E := (⟪fC w, d₁⟫_ℝ / s ^ 2) • d₁ + (⟪fC w, d₂⟫_ℝ / s ^ 2) • d₂
      have htan_mem : v_tan ∈ Submodule.span ℝ {d₁, d₂} :=
        Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      have horth_mem : fC w - v_tan ∈ (Submodule.span ℝ {d₁, d₂})ᗮ := by
        rw [Submodule.mem_orthogonal]
        intro u hu
        refine Submodule.span_induction ?_ (by simp)
          (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
          (fun r a _ ha ↦ by rw [real_inner_smul_left, ha, mul_zero]) hu
        rintro a (rfl | rfl)
        · rw [inner_sub_right, inner_add_right, real_inner_smul_right,
            real_inner_smul_right, real_inner_self_eq_norm_sq, hconf_c.2,
            mul_zero, add_zero, real_inner_comm d₁ (fC w), div_mul_cancel₀ _ hs2_ne, sub_self]
        · rw [inner_sub_right, inner_add_right, real_inner_smul_right,
            real_inner_smul_right, real_inner_comm d₁ d₂, hconf_c.2,
            mul_zero, zero_add, real_inner_self_eq_norm_sq, ← hconf_c.1,
            real_inner_comm d₂ (fC w), div_mul_cancel₀ _ hs2_ne, sub_self]
      have hproj : (Submodule.span ℝ {d₁, d₂})ᗮ.starProjection (fC w) = fC w - v_tan := by
        have hsum : fC w = (fC w - v_tan) + v_tan := by abel
        conv_lhs => rw [hsum]
        rw [map_add, Submodule.starProjection_eq_self_iff.mpr horth_mem,
          Submodule.starProjection_orthogonal_apply_eq_zero htan_mem, add_zero]
      have hpos_eq : fP zP - 0 = fC w := by
        rw [sub_zero]
        change fC (complexToPlaneCLE.symm (complexToPlaneCLE w)) = fC w
        rw [complexToPlaneCLE.symm_apply_apply]
      change s ^ 2 • (Submodule.span ℝ (range fun i : Fin 2 ↦ fderiv ℝ fP zP (frame i)))ᗮ.starProjection (fP zP - 0) = _
      rw [hsub_eq, hpos_eq, hproj]
      dsimp only [v_tan]
      rw [smul_sub, smul_add, smul_smul, smul_smul,
        mul_div_cancel₀ _ hs2_ne, mul_div_cancel₀ _ hs2_ne]
      abel
    rw [mul_comm, ← smul_smul, hperp_eq] at hsc
    exact hsc

/-- **Global conformal puncture-filling branched self-shrinker** (Ilmanen 1995, Theorem 1). -/
public theorem exists_conformal_punctureFilling_branched_shrinker.{uM, uE}
    {M : Type uM} {E : Type uE} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : ℝ × M → E} {μ : ℝ → Measure M} {ν : ℝ → Measure E} {y_bu : E} {T : ℝ}
    {m_bu : ℝ → Measure E} {k_seq t_seq : ℕ → ℝ}
    {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {A_tan : Set E} {θ : E → ℝ} {τ_tan : A_tan → SurfacePlane E}
    {P_tan : ℝ → E → SurfacePlane E} {d C : ℝ} {B_fn : ℝ → ℝ}
    {Q : Set E} {ε : ℝ}
    (h : HasIntegralGaussianBlowup m_bu y_bu T ν W A_tan θ τ_tan P_tan d)
    (hsel : HasGaussianBlowupSelection F μ y_bu T k_seq t_seq S W (ν (-1)) Λ C B_fn)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B_fn)
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q) :
    letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
    letI : ChartedSpace Plane D.atlas.manifold :=
      @chartedSpacePlaneOfComplex D.atlas.manifold _ (atlasChartedSpaceComplex D.atlas)
    ∃ (ι : Type uE) (φ : ι → 𝔻* → D.atlas.manifold) (c : ι → E)
      (hφ_emb : ∀ i, IsOpenEmbedding (φ i)),
      let X := PunctureFilling φ
      letI : ChartedSpace ℂ X := PunctureFilling.chartedSpace hφ_emb
      letI : ChartedSpace Plane X := @chartedSpacePlaneOfComplex X _ (PunctureFilling.chartedSpace hφ_emb)
      let θ_map : X → E := PunctureFilling.extend D.atlas.immersion c
      (∀ i, PunctureFilling.puncturedDiscChart (hφ_emb i) ∈
        IsManifold.maximalAtlas IC ∞ D.atlas.manifold) ∧
      T2Space X ∧
      SecondCountableTopology X ∧
      IsManifold IC ∞ X ∧
      IsManifold IP ∞ X ∧
      (∀ i, c i ∈ Q) ∧
      (Q ⊆ range c) ∧
      (∀ q ∈ Q, {i : ι | c i = q}.Finite) ∧
      ContMDiff IC 𝓘(ℝ, E) ∞ θ_map ∧
      ContMDiff IP 𝓘(ℝ, E) ∞ θ_map ∧
      IsProperMap θ_map ∧
      range θ_map = (ν (-1)).support ∧
      θ_map ⁻¹' Q = range (PunctureFilling.center φ) ∧
      IsClosed (θ_map ⁻¹' Q) ∧
      IsDiscrete (θ_map ⁻¹' Q) ∧
      (∀ x : X, ∃ e ∈ IsManifold.maximalAtlas IC ∞ X,
        x ∈ e.source ∧
        ContDiffOn ℝ ∞ (θ_map ∘ e.symm) e.target ∧
        (∀ w ∈ e.target,
          ‖fderiv ℝ (θ_map ∘ e.symm) w 1‖ = ‖fderiv ℝ (θ_map ∘ e.symm) w Complex.I‖ ∧
          ⟪fderiv ℝ (θ_map ∘ e.symm) w 1, fderiv ℝ (θ_map ∘ e.symm) w Complex.I⟫_ℝ = 0 ∧
          Δ (θ_map ∘ e.symm) w + (1 / 2 : ℝ) •
            (‖fderiv ℝ (θ_map ∘ e.symm) w 1‖ ^ 2 • (θ_map ∘ e.symm) w -
              ⟪(θ_map ∘ e.symm) w, fderiv ℝ (θ_map ∘ e.symm) w 1⟫_ℝ •
                fderiv ℝ (θ_map ∘ e.symm) w 1 -
              ⟪(θ_map ∘ e.symm) w, fderiv ℝ (θ_map ∘ e.symm) w Complex.I⟫_ℝ •
                fderiv ℝ (θ_map ∘ e.symm) w Complex.I) = 0)) ∧
      (∀ x ∈ (univ : Set X) \ (θ_map ⁻¹' Q),
        Injective (mfderiv IP 𝓘(ℝ, E) θ_map x) ∧ Injective (mfderiv IC 𝓘(ℝ, E) θ_map x)) ∧
      branchLocus θ_map ⊆ θ_map ⁻¹' Q ∧
      IsClosed (branchLocus θ_map) ∧
      IsDiscrete (branchLocus θ_map) ∧
      θ_map '' branchLocus θ_map ⊆ Q ∧
      (∀ x : X, IsBranchPoint θ_map x ↔ IsFalseBranchPoint θ_map x ∨ IsTrueBranchPoint θ_map x) ∧
      (∀ x : X, ¬ (IsFalseBranchPoint θ_map x ∧ IsTrueBranchPoint θ_map x)) ∧
      θ_map '' {x : X | IsFalseBranchPoint θ_map x} ⊆ Q ∧
      θ_map '' {x : X | IsTrueBranchPoint θ_map x} ⊆ Q ∧
      (∀ z ∈ (ν (-1)).support \ Q,
        (θ_map ⁻¹' {z}).Finite ∧ (Nat.card (θ_map ⁻¹' {z}) : ℝ) = θ z) ∧
      (∀ s < 0, (ν s).support = range (fun x : X ↦ Real.sqrt (-s) • θ_map x)) ∧
      (∀ (U : Set E) (_ : IsOpen U), U ⊆ Qᶜ →
        ∃ (hV₁ : IsOpen (D.atlas.immersion ⁻¹' U)) (hV₂ : IsOpen (θ_map ⁻¹' U)),
          letI : ChartedSpace Plane ↥(D.atlas.immersion ⁻¹' U) :=
            TopologicalSpace.Opens.instChartedSpace (s := ⟨D.atlas.immersion ⁻¹' U, hV₁⟩)
          letI : ChartedSpace Plane ↥(θ_map ⁻¹' U) :=
            TopologicalSpace.Opens.instChartedSpace (s := ⟨θ_map ⁻¹' U, hV₂⟩)
          Nonempty (Diffeomorph IP IP ↥(D.atlas.immersion ⁻¹' U) ↥(θ_map ⁻¹' U) ∞)) := by
  let _ : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
  have _ : IsManifold IC ∞ D.atlas.manifold := atlasIsManifoldComplex D.atlas
  let _ : ChartedSpace Plane D.atlas.manifold :=
    @chartedSpacePlaneOfComplex D.atlas.manifold _ (atlasChartedSpaceComplex D.atlas)
  obtain ⟨ι, φ, c, hφ_emb, hCount, hφ_disj, hφ_atlas, hc_mem, hc_surj, hc_fin,
    hF_data, hend_cover, hscale⟩ :=
    exists_conformal_punctured_disc_ends h hsel hQ D
  let X := PunctureFilling φ
  let cX : ChartedSpace ℂ X := PunctureFilling.chartedSpace hφ_emb
  let pX : ChartedSpace Plane X := @chartedSpacePlaneOfComplex X _ cX
  have hManC : IsManifold IC ∞ X := PunctureFilling.isManifold hφ_emb hφ_atlas
  have hManP : IsManifold IP ∞ X := @isManifoldPlaneOfComplex X _ cX hManC
  let θ_map : X → E := PunctureFilling.extend D.atlas.immersion c
  have himm_cont : Continuous D.atlas.immersion := D.atlas.continuous_immersion
  have hθ_cont : Continuous θ_map :=
    continuous_extend_branched himm_cont (fun i ↦ (hφ_emb i).continuous)
      (fun i ↦ (hF_data i).choose_spec.2.2.2.2.2.2)
  have hT2 : T2Space X := by
    refine PunctureFilling.t2Space (fun i ↦ (hφ_emb i).continuous) (fun i ↦ (hφ_emb i).isOpenMap) ?_ ?_
    · intro i y
      have hne : D.atlas.immersion y ≠ c i := fun heq ↦ by
        have hmem : D.atlas.immersion y ∈ (ν (-1)).support \ Q := by
          rw [← D.range_eq]; exact mem_range_self y
        exact hmem.2 (heq ▸ hc_mem i)
      obtain ⟨U, V, hU, hV, hyU, hcV, hUV⟩ := t2_separation hne
      exact Filter.disjoint_iff.mpr
        ⟨D.atlas.immersion ⁻¹' U, himm_cont.continuousAt.preimage_mem_nhds (hU.mem_nhds hyU),
         D.atlas.immersion ⁻¹' V, (hF_data i).choose_spec.2.2.2.2.2.2 (hV.mem_nhds hcV),
         Set.disjoint_left.mpr fun x hxU hxV ↦ Set.disjoint_left.mp hUV hxU hxV⟩
    · intro i j hij
      exact Filter.disjoint_iff.mpr
        ⟨range (φ i), Filter.mem_map.mpr (Filter.Eventually.of_forall fun w ↦ mem_range_self w),
         range (φ j), Filter.mem_map.mpr (Filter.Eventually.of_forall fun w ↦ mem_range_self w),
         hφ_disj hij⟩
  have hSC : SecondCountableTopology X := by
    have _ : Countable ι := hCount
    exact PunctureFilling.secondCountableTopology hφ_emb
  have hQ_sub : Q ⊆ (ν (-1)).support := hQ.2.2.1
  have hQ_fin : ∀ K : Set E, IsCompact K → (Q ∩ K).Finite := fun K hK ↦ by
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
    exact (hQ.2.2.2.2.2.1 (max R 0) (le_max_right _ _)).1.subset
      (inter_subset_inter_right Q (hR.trans (closedBall_subset_closedBall (le_max_left _ _))))
  have hY_notQ : ∀ y : D.atlas.manifold, D.atlas.immersion y ∉ Q := fun y ↦ by
    have hmem : D.atlas.immersion y ∈ (ν (-1)).support \ Q := by
      rw [← D.range_eq]; exact mem_range_self y
    exact hmem.2
  have hrange : range θ_map = (ν (-1)).support := by
    rw [range_extend_branched, D.range_eq]
    ext z; constructor
    · rintro (⟨h1, _⟩ | ⟨i, rfl⟩)
      · exact h1
      · exact hQ_sub (hc_mem i)
    · intro hz
      by_cases hzQ : z ∈ Q
      · exact Or.inr (hc_surj hzQ)
      · exact Or.inl ⟨hz, hzQ⟩
  obtain ⟨hpreQ, hpreQ_cl, hpreQ_disc⟩ := preimage_Q_eq_range_center (φ := φ) hY_notQ hc_mem
  have hProper : IsProperMap θ_map := by
    rw [isProperMap_iff_isCompact_preimage]
    exact ⟨hθ_cont, fun K hK ↦ isCompact_preimage_branched hQ_fin hY_notQ hc_mem hθ_cont
      D.isCompact_preimage hc_fin hend_cover hK⟩
  -- Global conformal chart & denominator-free eq. (5) at every x : X (via Gulliver at centers!)
  have hconf_global : ∀ x : X, ∃ e ∈ IsManifold.maximalAtlas IC ∞ X,
      x ∈ e.source ∧
      ContDiffOn ℝ ∞ (θ_map ∘ e.symm) e.target ∧
      (∀ w ∈ e.target,
        ‖fderiv ℝ (θ_map ∘ e.symm) w 1‖ = ‖fderiv ℝ (θ_map ∘ e.symm) w Complex.I‖ ∧
        ⟪fderiv ℝ (θ_map ∘ e.symm) w 1, fderiv ℝ (θ_map ∘ e.symm) w Complex.I⟫_ℝ = 0 ∧
        Δ (θ_map ∘ e.symm) w + (1 / 2 : ℝ) •
          (‖fderiv ℝ (θ_map ∘ e.symm) w 1‖ ^ 2 • (θ_map ∘ e.symm) w -
            ⟪(θ_map ∘ e.symm) w, fderiv ℝ (θ_map ∘ e.symm) w 1⟫_ℝ •
              fderiv ℝ (θ_map ∘ e.symm) w 1 -
            ⟪(θ_map ∘ e.symm) w, fderiv ℝ (θ_map ∘ e.symm) w Complex.I⟫_ℝ •
              fderiv ℝ (θ_map ∘ e.symm) w Complex.I) = 0) := by
    intro x
    induction x using PunctureFilling.induction with
    | incl y =>
      exact exists_conformal_chart_eq5_at_regular D.atlas hφ_emb hφ_atlas y
    | center i =>
      obtain ⟨F_i, hFi_d, hFi_0, hFi_c, hFi_sm, hFi_pde, hFi_en, _⟩ := hF_data i
      have hG := gulliver_removable_puncture hFi_c hFi_sm
        (fun z hz ↦ (hFi_pde z hz).1)
        (fun z hz ↦ (hFi_pde z hz).2.1)
        hFi_en
        (fun z hz ↦ (hFi_pde z hz).2.2.2)
      let e_i := chartAt ℂ (PunctureFilling.center φ i)
      have heq_on : ∀ w ∈ Metric.ball (0 : ℂ) 1, (θ_map ∘ e_i.symm) w = F_i w := by
        intro w hw
        have hwD := PunctureFilling.chartAt_center_symm_apply hφ_emb i ⟨w, hw⟩
        change θ_map (e_i.symm w) = F_i w
        rw [hwD]
        by_cases hw0 : w = 0
        · subst hw0
          change PunctureFilling.extend D.atlas.immersion c (PunctureFilling.disc φ i 0) = F_i 0
          rw [PunctureFilling.disc_zero, PunctureFilling.extend_center, hFi_0]
        · have hwP : w ∈ Metric.ball (0 : ℂ) 1 \ {0} := ⟨hw, hw0⟩
          have hd_eq : PunctureFilling.disc φ i ⟨w, hw⟩ =
              PunctureFilling.incl φ (φ i ⟨w, hwP⟩) := by
            change PunctureFilling.disc φ i (inclusion sdiff_subset ⟨w, hwP⟩) = _
            exact PunctureFilling.disc_inclusion i ⟨w, hwP⟩
          rw [hd_eq]
          change PunctureFilling.extend D.atlas.immersion c (PunctureFilling.incl φ (φ i ⟨w, hwP⟩)) = F_i w
          rw [PunctureFilling.extend_incl, hFi_d ⟨w, hwP⟩]
      have htarg : e_i.target = Metric.ball (0 : ℂ) 1 := PunctureFilling.chartAt_center_target hφ_emb i
      refine ⟨e_i, IsManifold.chart_mem_maximalAtlas _, mem_chart_source ℂ _, ?_, ?_⟩
      · rw [htarg]; exact hG.1.congr heq_on
      · rw [htarg]; intro w hw
        have heq_ev : (θ_map ∘ e_i.symm) =ᶠ[𝓝 w] F_i :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) heq_on
        have hfd_eq : fderiv ℝ (θ_map ∘ e_i.symm) w = fderiv ℝ F_i w := heq_ev.fderiv_eq
        have hlap_eq : Δ (θ_map ∘ e_i.symm) w = Δ F_i w := by
          have hD_F : DifferentiableAt ℝ (fderiv ℝ F_i) w := by
            by_cases hw0 : w = 0
            · subst hw0
              exact ((hG.1.contDiffAt (isOpen_ball.mem_nhds hw)).fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiableAt (by norm_num)
            · exact ((hG.1.contDiffAt (isOpen_ball.mem_nhds hw)).fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiableAt (by norm_num)
          have hD_e : DifferentiableAt ℝ (fderiv ℝ (θ_map ∘ e_i.symm)) w := by
            have hfd_ev : fderiv ℝ (θ_map ∘ e_i.symm) =ᶠ[𝓝 w] fderiv ℝ F_i :=
              Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) fun ζ hζ ↦
                Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (isOpen_ball.mem_nhds hζ) heq_on)
            exact hD_F.congr_of_eventuallyEq hfd_ev
          have hfd_ev : fderiv ℝ (θ_map ∘ e_i.symm) =ᶠ[𝓝 w] fderiv ℝ F_i :=
            Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) fun ζ hζ ↦
              Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (isOpen_ball.mem_nhds hζ) heq_on)
          rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hD_e,
            TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hD_F,
            Filter.EventuallyEq.fderiv_eq (hfd_ev.mono fun ζ hζ ↦ show fderiv ℝ (θ_map ∘ e_i.symm) ζ 1 = fderiv ℝ F_i ζ 1 by rw [hζ]),
            Filter.EventuallyEq.fderiv_eq (hfd_ev.mono fun ζ hζ ↦ show fderiv ℝ (θ_map ∘ e_i.symm) ζ Complex.I = fderiv ℝ F_i ζ Complex.I by rw [hζ])]
        rw [hfd_eq, hlap_eq, heq_on w hw]
        exact ⟨(hG.2.1 w hw).1, (hG.2.1 w hw).2, hG.2.2 w hw⟩
  -- Global C^∞ regularity of θ_map for both IC and IP
  have hθ_mdiffC : ContMDiff IC 𝓘(ℝ, E) ∞ θ_map := by
    intro x
    obtain ⟨e, he_max, hx_e, hsm_e, _⟩ := hconf_global x
    rw [contMDiffAt_iff]
    refine ⟨hθ_cont.continuousAt, ?_⟩
    have hopen : IsOpen ((chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' e.source) :=
      (chartAt ℂ x).continuousOn_invFun.isOpen_inter_preimage (chartAt ℂ x).open_target e.open_source
    have hmem : extChartAt IC x x ∈ (chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' e.source :=
      ⟨(chartAt ℂ x).map_source (mem_chart_source ℂ x),
       by simpa [extChartAt, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)] using hx_e⟩
    have heq_ev : writtenInExtChartAt IC 𝓘(ℝ, E) x θ_map =ᶠ[𝓝 (extChartAt IC x x)]
        (θ_map ∘ e.symm) ∘ (e ∘ (chartAt ℂ x).symm) := by
      filter_upwards [hopen.mem_nhds hmem] with w hw
      simp [writtenInExtChartAt, extChartAt, e.left_inv hw.2]
    have htr_at : ContDiffAt ℝ ∞ (e ∘ (chartAt ℂ x).symm) (extChartAt IC x x) :=
      pf_chartTransition_contDiffAt (IsManifold.chart_mem_maximalAtlas x) he_max hmem.1 hmem.2
    have h1 := hsm_e.contDiffAt (e.open_target.mem_nhds (e.map_source hx_e))
    have h1' : ContDiffAt ℝ ∞ (θ_map ∘ e.symm) ((e ∘ (chartAt ℂ x).symm) (extChartAt IC x x)) := by
      have heq_pt : (e ∘ (chartAt ℂ x).symm) (extChartAt IC x x) = e x := by
        change e ((chartAt ℂ x).symm ((chartAt ℂ x) x)) = e x
        rw [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
      rwa [heq_pt]
    exact ((h1'.comp (extChartAt IC x x) htr_at).congr_of_eventuallyEq heq_ev).contDiffWithinAt
  have hθ_mdiffP : ContMDiff IP 𝓘(ℝ, E) ∞ θ_map := contMDiff_IP_of_IC hθ_mdiffC
  -- Immersion off θ_map ⁻¹' Q
  have himm_offQ : ∀ x ∈ (univ : Set X) \ (θ_map ⁻¹' Q),
      Injective (mfderiv IP 𝓘(ℝ, E) θ_map x) ∧ Injective (mfderiv IC 𝓘(ℝ, E) θ_map x) := by
    intro x ⟨_, hxQ⟩
    have hx_incl : ∃ y : D.atlas.manifold, PunctureFilling.incl φ y = x := by
      induction x using PunctureFilling.induction with
      | incl y => exact ⟨y, rfl⟩
      | center i => exact absurd (hpreQ.symm ▸ mem_range_self i) hxQ
    obtain ⟨y, rfl⟩ := hx_incl
    have hinjC : Injective (mfderiv IC 𝓘(ℝ, E) θ_map (PunctureFilling.incl φ y)) := by
      have hmd := (hθ_mdiffC (PunctureFilling.incl φ y)).mdifferentiableAt (by simp)
      let e₀ := chartAt ℂ (PunctureFilling.incl φ y)
      let w : ℂ := e₀ (PunctureFilling.incl φ y)
      have hfd : (mfderiv IC 𝓘(ℝ, E) θ_map (PunctureFilling.incl φ y) : ℂ →L[ℝ] E) =
          fderiv ℝ (θ_map ∘ e₀.symm) w := by
        ext v
        simp [mfderiv, ite_eq_left hmd, writtenInExtChartAt, extChartAt, range_id, fderivWithin_univ,
          e₀, w, tangentSpaceCastModel]
        rw [PunctureFilling.chartAt_incl_apply_incl hφ_emb]; rfl
      have he₀_target : e₀.target = (chartAt ℂ y).target := PunctureFilling.chartAt_incl_target hφ_emb y
      have hw_y : w ∈ (chartAt ℂ y).target := he₀_target ▸ e₀.map_source (mem_chart_source ℂ _)
      have hwV : complexToPlaneCLE w ∈ D.atlas.V (D.atlas.chosenIdx y) := by
        have h1 : complexToPlaneCLE w ∈ (D.atlas.sheetChart (D.atlas.chosenIdx y)).target := hw_y.2
        rwa [D.atlas.sheetChart_target] at h1
      have heq_ev : (θ_map ∘ e₀.symm) =ᶠ[𝓝 w] (D.atlas.G (D.atlas.chosenIdx y) ∘ complexToPlaneCLE) := by
        filter_upwards [e₀.open_target.mem_nhds (e₀.map_source (mem_chart_source ℂ _))] with ζ hζ
        change PunctureFilling.extend D.atlas.immersion c (e₀.symm ζ) = _
        rw [PunctureFilling.chartAt_incl_symm_apply hφ_emb y ζ, PunctureFilling.extend_incl]
        have hζV : complexToPlaneCLE ζ ∈ D.atlas.V (D.atlas.chosenIdx y) := by
          have h1 : complexToPlaneCLE ζ ∈ (D.atlas.sheetChart (D.atlas.chosenIdx y)).target :=
            (he₀_target ▸ hζ).2
          rwa [D.atlas.sheetChart_target] at h1
        change D.atlas.immersion ((D.atlas.sheetChart (D.atlas.chosenIdx y)).symm (complexToPlaneCLE ζ)) = _
        rw [D.atlas.sheetChart_symm_apply (D.atlas.chosenIdx y) (complexToPlaneCLE ζ) hζV]; rfl
      have hGk_imm : Injective (fderiv ℝ (D.atlas.G (D.atlas.chosenIdx y)) (complexToPlaneCLE w)) :=
        ((D.atlas.chart (D.atlas.chosenIdx y)).regular.2.2 (complexToPlaneCLE w) hwV).2.2.1
      have hfd_eq := (((D.atlas.smooth (D.atlas.chosenIdx y)).contDiffAt
        ((D.atlas.isOpen_V (D.atlas.chosenIdx y)).mem_nhds hwV)).differentiableAt (by simp)).hasFDerivAt.comp w
        complexToPlaneCLE.toContinuousLinearMap.hasFDerivAt |>.fderiv
      intro u₁ u₂ hu
      have h1 : (mfderiv IC 𝓘(ℝ, E) θ_map (PunctureFilling.incl φ y) : ℂ →L[ℝ] E) (u₁ : ℂ) =
          (mfderiv IC 𝓘(ℝ, E) θ_map (PunctureFilling.incl φ y) : ℂ →L[ℝ] E) (u₂ : ℂ) := hu
      rw [hfd, heq_ev.fderiv_eq, hfd_eq] at h1
      exact complexToPlaneCLE.injective (hGk_imm h1)
    exact ⟨(injective_mfderiv_IP_iff_IC θ_map _).mpr hinjC, hinjC⟩
  -- Branch locus properties
  have hbl_sub : branchLocus θ_map ⊆ θ_map ⁻¹' Q := fun x hx ↦ by
    by_contra hxQ
    exact hx (himm_offQ x ⟨mem_univ _, hxQ⟩).1
  have hbl_cl : IsClosed (branchLocus θ_map) :=
    isClosed_of_subset_closed_discrete hbl_sub hpreQ_cl hpreQ_disc
  have hbl_disc : IsDiscrete (branchLocus θ_map) := hpreQ_disc.mono hbl_sub
  have hbl_img : θ_map '' branchLocus θ_map ⊆ Q := by
    rintro _ ⟨x, hx, rfl⟩; exact hbl_sub hx
  have hpart : ∀ x : X, IsBranchPoint θ_map x ↔ IsFalseBranchPoint θ_map x ∨ IsTrueBranchPoint θ_map x :=
    fun x ↦ ⟨fun h ↦ by by_cases hs : IsLocallySmoothImageAt θ_map x <;> [exact Or.inl ⟨h, hs⟩; exact Or.inr ⟨h, hs⟩],
      fun h ↦ h.elim And.left And.left⟩
  have hmutex : ∀ x : X, ¬ (IsFalseBranchPoint θ_map x ∧ IsTrueBranchPoint θ_map x) :=
    fun _ ⟨⟨_, hs⟩, ⟨_, hns⟩⟩ ↦ hns hs
  have hf_img : θ_map '' {x : X | IsFalseBranchPoint θ_map x} ⊆ Q := by
    rintro _ ⟨x, ⟨hx, _⟩, rfl⟩; exact hbl_sub hx
  have ht_img : θ_map '' {x : X | IsTrueBranchPoint θ_map x} ⊆ Q := by
    rintro _ ⟨x, ⟨hx, _⟩, rfl⟩; exact hbl_sub hx
  -- Exact regular fiber count
  have hfib_eq : ∀ z ∈ (ν (-1)).support \ Q,
      (θ_map ⁻¹' {z}).Finite ∧ (Nat.card (θ_map ⁻¹' {z}) : ℝ) = θ z := by
    intro z hz
    let e_incl : ↥(D.atlas.immersion ⁻¹' {z}) ≃ ↥(θ_map ⁻¹' {z}) :=
      Equiv.ofBijective
        (fun y ↦ ⟨PunctureFilling.incl φ y.val, by
          simp only [mem_preimage, mem_singleton_iff, θ_map, PunctureFilling.extend_incl]
          exact y.property⟩)
        ⟨fun y₁ y₂ hy ↦ Subtype.ext (PunctureFilling.incl_injective (congrArg Subtype.val hy)),
         fun ⟨x, hx⟩ ↦ by
           have hx_incl : ∃ y : D.atlas.manifold, PunctureFilling.incl φ y = x := by
             induction x using PunctureFilling.induction with
             | incl y => exact ⟨y, rfl⟩
             | center i =>
               simp only [mem_preimage, mem_singleton_iff, θ_map, PunctureFilling.extend_center] at hx
               exact absurd (hx ▸ hc_mem i) hz.2
           obtain ⟨y, rfl⟩ := hx_incl
           simp only [mem_preimage, mem_singleton_iff, θ_map, PunctureFilling.extend_incl] at hx
           exact ⟨⟨y, hx⟩, rfl⟩⟩
    let e_fib : ↥(θ_map ⁻¹' {z}) ≃ Quotient (D.atlas.fiberSetoid z) :=
      e_incl.symm.trans (D.atlas.fiberEquiv z)
    have _ : Finite {i : D.atlas.ι // z ∈ D.atlas.D i ∩ D.atlas.U i} :=
      (D.fiber_finite z hz).to_subtype
    have _ : Finite (Quotient (D.atlas.fiberSetoid z)) := Quotient.finite _
    have _ : Finite ↥(θ_map ⁻¹' {z}) := Finite.of_equiv _ e_fib.symm
    exact ⟨Set.toFinite _, by rw [Nat.card_congr e_fib, D.fiber_mult z hz]⟩
  -- Negative-time support scaling
  have hscale_out : ∀ s < 0, (ν s).support = range (fun x : X ↦ Real.sqrt (-s) • θ_map x) := by
    intro s hs
    rw [hscale s hs, ← hrange]
    ext z; simp only [mem_image, mem_range]
    exact ⟨fun ⟨_, ⟨x, rfl⟩, hx⟩ ↦ ⟨x, hx⟩, fun ⟨x, hx⟩ ↦ ⟨θ_map x, ⟨x, rfl⟩, hx⟩⟩
  -- Open-subset Diffeomorph IP IP bridge
  have hbridge : ∀ (U : Set E) (_ : IsOpen U), U ⊆ Qᶜ →
      ∃ (hV₁ : IsOpen (D.atlas.immersion ⁻¹' U)) (hV₂ : IsOpen (θ_map ⁻¹' U)),
        letI : ChartedSpace Plane ↥(D.atlas.immersion ⁻¹' U) :=
          TopologicalSpace.Opens.instChartedSpace (s := ⟨D.atlas.immersion ⁻¹' U, hV₁⟩)
        letI : ChartedSpace Plane ↥(θ_map ⁻¹' U) :=
          TopologicalSpace.Opens.instChartedSpace (s := ⟨θ_map ⁻¹' U, hV₂⟩)
        Nonempty (Diffeomorph IP IP ↥(D.atlas.immersion ⁻¹' U) ↥(θ_map ⁻¹' U) ∞) := by
    intro U hU hUQ
    let V₁ : Set D.atlas.manifold := D.atlas.immersion ⁻¹' U
    let V₂ : Set X := θ_map ⁻¹' U
    have hV₁_open : IsOpen V₁ := hU.preimage himm_cont
    have hV₂_open : IsOpen V₂ := hU.preimage hθ_cont
    refine ⟨hV₁_open, hV₂_open, ?_⟩
    let oV₁ : TopologicalSpace.Opens D.atlas.manifold := ⟨V₁, hV₁_open⟩
    let oV₂ : TopologicalSpace.Opens X := ⟨V₂, hV₂_open⟩
    let _ : ChartedSpace Plane ↥V₁ := TopologicalSpace.Opens.instChartedSpace (s := oV₁)
    let _ : ChartedSpace Plane ↥V₂ := TopologicalSpace.Opens.instChartedSpace (s := oV₂)
    let toF : ↥V₁ → ↥V₂ := fun y ↦ ⟨PunctureFilling.incl φ y.val, by
      change PunctureFilling.extend D.atlas.immersion c (PunctureFilling.incl φ y.val) ∈ U
      rw [PunctureFilling.extend_incl]; exact y.property⟩
    have hsurj_toF : ∀ x : ↥V₂, ∃ y : D.atlas.manifold, PunctureFilling.incl φ y = x.val := fun x ↦ by
      induction hxv : x.val using PunctureFilling.induction with
      | incl y => exact ⟨y, rfl⟩
      | center i =>
        exfalso
        have hxU : PunctureFilling.extend D.atlas.immersion c x.val ∈ U := x.property
        rw [hxv, PunctureFilling.extend_center] at hxU
        exact hUQ hxU (hc_mem i)
    let invF : ↥V₂ → ↥V₁ := fun x ↦
      ⟨(hsurj_toF x).choose, by
        have hxU : PunctureFilling.extend D.atlas.immersion c x.val ∈ U := x.property
        rw [← (hsurj_toF x).choose_spec, PunctureFilling.extend_incl] at hxU
        exact hxU⟩
    have hopen_incl := PunctureFilling.isOpenEmbedding_incl (φ := φ) (fun i ↦ (hφ_emb i).continuous)
    have htoF_cont : Continuous toF :=
      Continuous.subtype_mk (hopen_incl.continuous.comp continuous_subtype_val) _
    have hinvF_cont : Continuous invF := by
      refine Continuous.subtype_mk ?_ _
      rw [hopen_incl.isEmbedding.isInducing.continuous_iff]
      exact continuous_subtype_val.congr fun z ↦ (hsurj_toF z).choose_spec.symm
    have htoF_md : ContMDiff IP IP ∞ toF := by
      intro y
      rw [contMDiffAt_iff]
      refine ⟨htoF_cont.continuousAt, ?_⟩
      have hcy_src : y.val ∈ (chartAt Plane y.val).source := mem_chart_source Plane y.val
      have hcy_t : (chartAt Plane y.val) y.val ∈ (chartAt Plane y.val).target :=
        (chartAt Plane y.val).map_source hcy_src
      have hopen_w : IsOpen ((chartAt Plane y.val).target ∩ (chartAt Plane y.val).symm ⁻¹' V₁) :=
        (chartAt Plane y.val).continuousOn_invFun.isOpen_inter_preimage
          (chartAt Plane y.val).open_target hV₁_open
      have hmem_w : (chartAt Plane y.val) y.val ∈ (chartAt Plane y.val).target ∩ (chartAt Plane y.val).symm ⁻¹' V₁ :=
        ⟨hcy_t, by rw [mem_preimage, (chartAt Plane y.val).left_inv hcy_src]; exact y.property⟩
      have heq_ev : (↑(extChartAt IP (toF y)) ∘ toF ∘ ↑(extChartAt IP y).symm) =ᶠ[𝓝 (extChartAt IP y y)] id := by
        have ht_eq : extChartAt IP y y = (chartAt Plane y.val) y.val := rfl
        rw [ht_eq]
        filter_upwards [hopen_w.mem_nhds hmem_w] with p hp
        have hsymm_val : ((chartAt Plane y).symm p).val = (chartAt Plane y.val).symm p := by
          have hp_t : p ∈ ((chartAt Plane y.val).subtypeRestr (s := oV₁) ⟨y⟩).target := by
            refine ⟨hp.1, ?_⟩
            rw [mem_preimage, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
            exact hp.2
          exact (chartAt Plane y.val).subtypeRestr_symm_apply (U := oV₁) ⟨y⟩ hp_t
        have hval_eq : (toF ((chartAt Plane y).symm p)).val = PunctureFilling.incl φ ((chartAt Plane y.val).symm p) := by
          change PunctureFilling.incl φ ((chartAt Plane y).symm p).val = _
          rw [hsymm_val]
        change chartAt Plane (toF y).val (toF ((chartAt Plane y).symm p)).val = p
        rw [hval_eq]
        change chartAt Plane (PunctureFilling.incl φ y.val) (PunctureFilling.incl φ ((chartAt Plane y.val).symm p)) = p
        rw [chartAt_planeOfComplex_apply, PunctureFilling.chartAt_incl_apply_incl hφ_emb,
          ← chartAt_planeOfComplex_apply, (chartAt Plane y.val).right_inv hp.1]
      exact (contDiffAt_id.congr_of_eventuallyEq heq_ev).contDiffWithinAt
    have hinvF_md : ContMDiff IP IP ∞ invF := by
      intro x
      rw [contMDiffAt_iff]
      refine ⟨hinvF_cont.continuousAt, ?_⟩
      let y : D.atlas.manifold := (invF x).val
      have hy : PunctureFilling.incl φ y = x.val := (hsurj_toF x).choose_spec
      have hc_eq : chartAt Plane x.val x.val = chartAt Plane y y := by
        rw [← hy, chartAt_planeOfComplex_apply, PunctureFilling.chartAt_incl_apply_incl hφ_emb,
          chartAt_planeOfComplex_apply]
      have hopen_w : IsOpen ((chartAt Plane y).target ∩ (chartAt Plane y).symm ⁻¹' V₁) :=
        (chartAt Plane y).continuousOn_invFun.isOpen_inter_preimage
          (chartAt Plane y).open_target hV₁_open
      have hmem_w : chartAt Plane x.val x.val ∈ (chartAt Plane y).target ∩ (chartAt Plane y).symm ⁻¹' V₁ :=
        ⟨by rw [hc_eq]; exact (chartAt Plane y).map_source (mem_chart_source Plane y), by
          rw [mem_preimage, hc_eq, (chartAt Plane y).left_inv (mem_chart_source Plane y)]
          exact (invF x).property⟩
      have heq_ev : (↑(extChartAt IP (invF x)) ∘ invF ∘ ↑(extChartAt IP x).symm) =ᶠ[𝓝 (extChartAt IP x x)] id := by
        have ht_eq : extChartAt IP x x = chartAt Plane x.val x.val := rfl
        rw [ht_eq]
        filter_upwards [hopen_w.mem_nhds hmem_w] with p hp
        have hsymm_val : ((chartAt Plane x).symm p).val = (chartAt Plane x.val).symm p := by
          have hp_t : p ∈ ((chartAt Plane x.val).subtypeRestr (s := oV₂) ⟨x⟩).target := by
            refine ⟨?_, ?_⟩
            · rw [← hy, chartAt_planeOfComplex_target, PunctureFilling.chartAt_incl_target hφ_emb,
                ← chartAt_planeOfComplex_target]
              exact hp.1
            · rw [mem_preimage, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
              change PunctureFilling.extend D.atlas.immersion c ((chartAt Plane x.val).symm p) ∈ U
              rw [← hy, chartAt_planeOfComplex_symm_apply, PunctureFilling.chartAt_incl_symm_apply hφ_emb,
                ← chartAt_planeOfComplex_symm_apply, PunctureFilling.extend_incl]
              exact hp.2
          exact (chartAt Plane x.val).subtypeRestr_symm_apply (U := oV₂) ⟨x⟩ hp_t
        have hval_eq : (invF ((chartAt Plane x).symm p)).val = (chartAt Plane y).symm p := by
          apply PunctureFilling.incl_injective
          rw [(hsurj_toF ((chartAt Plane x).symm p)).choose_spec, hsymm_val, ← hy,
            chartAt_planeOfComplex_symm_apply, PunctureFilling.chartAt_incl_symm_apply hφ_emb,
            ← chartAt_planeOfComplex_symm_apply]
        change chartAt Plane y (invF ((chartAt Plane x).symm p)).val = p
        rw [hval_eq, (chartAt Plane y).right_inv hp.1]
      exact (contDiffAt_id.congr_of_eventuallyEq heq_ev).contDiffWithinAt
    refine ⟨{
      toFun := toF
      invFun := invF
      left_inv := fun y ↦ Subtype.ext (PunctureFilling.incl_injective (hsurj_toF (toF y)).choose_spec)
      right_inv := fun x ↦ Subtype.ext (hsurj_toF x).choose_spec
      contMDiff_toFun := htoF_md
      contMDiff_invFun := hinvF_md
    }⟩
  exact ⟨ι, φ, c, hφ_emb, hφ_atlas, hT2, hSC, hManC, hManP, hc_mem, hc_surj, hc_fin,
    hθ_mdiffC, hθ_mdiffP, hProper, hrange, hpreQ, hpreQ_cl, hpreQ_disc,
    hconf_global, himm_offQ, hbl_sub, hbl_cl, hbl_disc, hbl_img,
    hpart, hmutex, hf_img, ht_img, hfib_eq, hscale_out, hbridge⟩

end MainTheorem

end LeanGeometry.Ilmanen1995
