module

public import LeanGeometry.Bridges.Kahler.HolomorphicComplexTime
public import LeanGeometry.Geometry.Complex.HolomorphicCircleSlice
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! # Holomorphic flow boxes for a circle action

Extend the orbit of an equivariant transverse section to complex times. In the
normalized coordinates of the section the full derivative at the origin is the
identity. Uniqueness of analytic continuation carries transverse equivariance
from real to complex time.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter Set IsManifold MulAction
open scoped ContDiff Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem complex_time_identity {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {A B : ℂ × E → W} (hA : ContDiffAt ℂ ω A 0) (hB : ContDiffAt ℂ ω B 0)
    (he : ∀ᶠ z in 𝓝 0, ∀ t : ℝ, A (t,z) = B (t,z)) : A =ᶠ[𝓝 0] B := by
  have h := (hA.eventually (by simp)).and (hB.eventually (by simp))
  rw [show (0 : ℂ × E) = (0,0) from rfl, nhds_prod_eq] at h ⊢
  obtain ⟨T,hT,U,hU,htu⟩ := Filter.mem_prod_iff.mp h
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hT
  let D := Metric.ball (0 : ℂ) r
  have hD : (0 : ℂ) ∈ D := Metric.mem_ball_self hr
  have hreal : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa only [Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    · exact eventually_mem_nhdsWithin.mono fun _ ht ↦ Complex.ofReal_ne_zero.mpr ht
  filter_upwards [Filter.prod_mem_prod (Metric.ball_mem_nhds _ hr) (inter_mem hU he)]
    with ⟨s,z⟩ ⟨hs,hz,heq⟩
  have ha : AnalyticOnNhd ℂ (fun t ↦ A (t,z)) D := fun t ht ↦
    ((htu (show (t,z) ∈ T ×ˢ U from ⟨hb ht,hz⟩)).1.comp
      (f := fun s ↦ (s,z)) t (contDiffAt_id.prodMk contDiffAt_const)).analyticAt
  have hB' : AnalyticOnNhd ℂ (fun t ↦ B (t,z)) D := fun t ht ↦
    ((htu (show (t,z) ∈ T ×ˢ U from ⟨hb ht,hz⟩)).2.comp
      (f := fun s ↦ (s,z)) t (contDiffAt_id.prodMk contDiffAt_const)).analyticAt
  refine ha.eqOn_of_preconnected_of_frequently_eq hB' (convex_ball _ _).isPreconnected hD ?_ hs
  intro hne
  obtain ⟨t, ht⟩ := (hreal.eventually hne).exists
  exact ht (heq t)

private theorem localDiffeomorphAt_of_normalized {F : ℂ × E → ℂ × E} [CompleteSpace E]
    (hF : ContDiffAt ℂ ω F 0)
    (ht : HasDerivAt (fun t : ℝ ↦ F (t,0)) (1,0) 0)
    (hz : ∀ᶠ z in 𝓝 0, F (0,z) = (0,z)) :
    IsLocalDiffeomorphAt 𝓘(ℂ, ℂ × E) 𝓘(ℂ, ℂ × E) ω F 0 := by
  have hd := (hF.differentiableAt (by simp)).hasFDerivAt
  let L := fderiv ℂ F 0
  have hr : HasDerivAt (fun t : ℝ ↦ ((t : ℂ), (0 : E))) (1,0) 0 := by
    have hr' := (Complex.ofRealCLM.hasFDerivAt (x := 0)).hasDerivAt
    exact hr'.prodMk (hasDerivAt_const 0 (0 : E))
  have h1 : L (1,0) = (1,0) := by
    have h' : HasFDerivAt F L ((↑(0 : ℝ) : ℂ), 0) := by
      rw [Complex.ofReal_zero]
      exact hd
    exact ((h'.restrictScalars ℝ).comp_hasDerivAt 0 hr).unique ht
  have h2 (v : E) : L (0,v) = (0,v) := by
    have h' := hd.comp (f := fun z ↦ ((0 : ℂ), z)) (0 : E)
      (hasFDerivAt_prodMk_right (𝕜 := ℂ) 0 0)
    exact DFunLike.congr_fun (h'.unique
      ((hasFDerivAt_prodMk_right (𝕜 := ℂ) (0 : ℂ) (0 : E)).congr_of_eventuallyEq hz)) v
  obtain ⟨U, hu, ho, h0⟩ := mem_nhds_iff.mp (hF.eventually (by simp))
  refine TauCeti.isLocalDiffeomorphAt_of_fderiv_eq
    (show ContDiffOn ℂ ω F U from fun _ hy ↦ (hu hy).contDiffWithinAt) ho h0 (by simp)
    (e := ContinuousLinearEquiv.refl ℂ _) ?_
  symm
  apply ContinuousLinearMap.ext
  rintro ⟨t,v⟩
  change L (t,v) = (t,v)
  rw [show (t,v) = t • ((1 : ℂ),(0 : E)) + (0,v) by simp, map_add, map_smul, h1, h2]

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [MulAction Circle X] [ContinuousSMul Circle X]
local notation "V" => (Fin n → ℂ)
local notation "M" => 𝓘(ℂ, V)
local notation "J" => 𝓘(ℂ, ℂ × E)

omit [ContinuousSMul Circle X] in
private theorem complex_time_equivariance {F : ℂ × E → X} (hF : ContMDiffAt J M ω F 0)
    (h : Circle) (hh : ContMDiff M M ω (fun x : X ↦ h • x)) (A : E →L[ℂ] E)
    (he : ∀ᶠ z in 𝓝 0, ∀ t : ℝ, F (t,A z) = h • F (t,z)) :
    ∀ᶠ p : ℂ × E in 𝓝 0, F (p.1,A p.2) = h • F p := by
  let a := fun p : ℂ × E ↦ (p.1,A p.2)
  let b := fun p : ℂ × E ↦ h • F p
  have ha : ContMDiffAt J J ω a 0 := contMDiffAt_iff_contDiffAt.mpr
    (contDiffAt_fst.prodMk (A.contDiff.contDiffAt.comp _ contDiffAt_snd))
  have ha' : ContMDiffAt J M ω (F ∘ a) 0 := by
    apply ContMDiffAt.comp _ _ ha
    rwa [show a 0 = 0 from Prod.ext rfl (map_zero A)]
  have hb : ContMDiffAt J M ω b 0 := (hh _).comp _ hF
  let q := achart V (b 0)
  have hqb : b 0 ∈ q.val.source := mem_chart_source _ _
  have hqa : (F ∘ a) 0 ∈ q.val.source := by
    have h0 := he.self_of_nhds (0 : ℝ)
    rw [Complex.ofReal_zero] at h0
    change F (0,A 0) ∈ _
    rw [h0]
    exact hqb
  have hd (P : ℂ × E → X) (hp : ContMDiffAt J M ω P 0) (hq : P 0 ∈ q.val.source) :
      ContDiffAt ℂ ω (q.val ∘ P) 0 :=
    contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_of_mem_maximalAtlas (subset_maximalAtlas q.property) hq).comp _ hp)
  have heq := complex_time_identity (hd _ ha' hqa) (hd _ hb hqb)
    (he.mono fun _ hz t ↦ congrArg q.val (hz t))
  filter_upwards [heq, ha'.continuousAt.eventually (q.val.open_source.eventually_mem hqa),
    hb.continuousAt.eventually (q.val.open_source.eventually_mem hqb)] with p hp hp₁ hp₂
  exact q.val.injOn hp₁ hp₂ hp

omit [MulAction Circle X] [ContinuousSMul Circle X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] in
private theorem localDiffeomorphAt_section [CompleteSpace E] {F : ℂ × E → X}
    (hF : ContMDiffAt J M ω F 0) (e : OpenPartialHomeomorph X (ℂ × E))
    (he : ContMDiffOn M J ω e e.source) (hei : ContMDiffOn J M ω e.symm e.target)
    (hx : F 0 ∈ e.source) (ht : HasDerivAt (fun t : ℝ ↦ e (F (t,0))) (1,0) 0)
    (hz : ∀ᶠ z in 𝓝 0, e (F (0,z)) = (0,z)) :
    IsLocalDiffeomorphAt J M ω F 0 := by
  have hE : IsLocalDiffeomorphAt M J ω e (F 0) :=
    PartialDiffeomorph.isLocalDiffeomorphAt M J ω
      ⟨e.toPartialEquiv, e.open_source, e.open_target, he, hei⟩ hx
  have hG : ContDiffAt ℂ ω (e ∘ F) 0 := contMDiffAt_iff_contDiffAt.mp
    (((he _ hx).contMDiffAt (e.open_source.mem_nhds hx)).comp _ hF)
  exact (localDiffeomorphAt_of_normalized hG ht hz).of_comp_left hE hF.continuousAt

local notation "D" => (Fin (n - 1) → ℂ)

/-- A holomorphic flow box for a nonzero orbit velocity. Its complex time satisfies
the original differential equation in the given chart. Real translations act by the
circle, and the transverse linear action of the stabilizer has precisely the kernel
of its action on germs. -/
theorem exists_holomorphic_circle_flow_box [T2Space X] {x : X}
    [Finite (stabilizer Circle x)]
    (hh : ∀ g : Circle, ContMDiff M M ω fun y : X ↦ g • y)
    (q : Chart n X) (hx : x ∈ q.val.source) (Y : V → V)
    (hvel : ∀ y ∈ q.val.source, HasDerivAt (fun t ↦ q.val (Circle.exp t • y)) (Y (q.val y)) 0)
    (hv : Y (q.val x) ≠ 0) :
    ∃ (ρ : ContRepresentation ℂ (stabilizer Circle x) D) (F : ℂ × D → X),
      (∀ h, ρ h = 1 ↔ h ∈ TauCeti.MulAction.germKernel (stabilizer Circle x) x) ∧
      F 0 = x ∧ IsLocalDiffeomorphAt 𝓘(ℂ, ℂ × D) M ω F 0 ∧
      (∀ᶠ p in 𝓝 (0 : ℂ × D), F p ∈ q.val.source ∧
        HasDerivAt (fun t : ℂ ↦ q.val (F (t,p.2))) (Y (q.val (F p))) p.1) ∧
      (∀ᶠ p : ℂ × D in 𝓝 0, F p = Circle.exp p.1.re • F (p.1.im • Complex.I,p.2)) ∧
      (∀ h : stabilizer Circle x, ∀ᶠ p : ℂ × D in 𝓝 0, F (p.1,ρ h p.2) = h.val • F p) ∧
      ∀ (t : ℝ) (p : ℂ × D), F ((t : ℂ) + p.1,p.2) = Circle.exp t • F p := by
  obtain ⟨ρ, e, hxe, he0, he, hei, ht, _, hk, hσ⟩ :=
    exists_holomorphic_circle_slice hh q.val (subset_maximalAtlas q.property) hx (hvel x hx) hv
  let σ := fun z : D ↦ e.symm (0,z)
  obtain ⟨hσ0, hσ, hσe⟩ := hσ
  change σ 0 = x at hσ0
  let Φ : Flow ℝ X := {
    toFun := fun t y ↦ Circle.exp t • y
    cont' := (Circle.exp.continuous.comp continuous_fst).smul continuous_snd
    map_add' := by intro s t y; rw [Circle.exp_add, mul_smul]
    map_zero' := by intro y; rw [Circle.exp_zero, one_smul] }
  obtain ⟨F, hf0, hf, hreal, htr, hd⟩ := exists_complex_time_through_section Φ
    (fun t ↦ hh (Circle.exp t)) q Y hvel σ hσ (hσ0.symm ▸ hx)
  have h0 : F 0 = x := hf0.trans hσ0
  refine ⟨ρ, F, hk, h0, ?_, hd, ?_, ?_, htr⟩
  · refine localDiffeomorphAt_section hf e he hei (h0.symm ▸ hxe) ?_ ?_
    · have hz (t : ℝ) : F (t,0) = Circle.exp t • x := by
        rw [hreal.self_of_nhds, hσ0]
      simpa only [hz] using ht
    · have htarget : ((0 : ℂ), (0 : D)) ∈ e.target := by
        change (0 : ℂ × D) ∈ e.target
        rw [← he0]
        exact e.map_source hxe
      have hc : Continuous (fun z : D ↦ ((0 : ℂ),z)) := continuous_const.prodMk continuous_id
      filter_upwards [hreal, hc.continuousAt.eventually (e.open_target.eventually_mem htarget)]
        with z hz hz'
      have h := hz 0
      rw [Complex.ofReal_zero, Φ.map_zero_apply] at h
      rw [h]
      exact e.right_inv hz'
  · exact Eventually.of_forall fun p ↦ by
      have h := htr p.1.re (p.1.im • Complex.I,p.2)
      change F ((p.1.re : ℂ) + p.1.im • Complex.I,p.2) = _ at h
      rw [Complex.real_smul, Complex.re_add_im, Prod.mk.eta] at h
      exact h
  · intro h
    refine complex_time_equivariance hf h.val (hh h.val) (ρ h) ?_
    have hc : Tendsto (ρ h) (𝓝 0) (𝓝 0) := by
      simpa only [map_zero] using (ρ h).continuous.tendsto 0
    filter_upwards [hreal, hc.eventually hreal, hσe] with z hz hz' heq t
    rw [hz', hz]
    change Circle.exp t • σ (ρ h z) = h.val • Circle.exp t • σ z
    rw [show σ (ρ h z) = h.val • σ z from heq h, ← mul_smul, mul_comm, mul_smul]

end LeanGeometry.Kahler
