module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Complex.Basic
import LeanGeometry.Geometry.Kahler.GradientHolomorphic
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import TauCeti.Analysis.ODE.LocalFlow
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-! # Local complex time for a holomorphic vector field

Use the real flow of the field for the real part of the time and a local real flow
of its rotation for the imaginary part. The linearized equation gives holomorphic
dependence on the initial value. Preservation of the first field under its real flow
then gives the Cauchy–Riemann equations in time.
-/

public section
namespace LeanGeometry.Kahler

open Filter Set
open scoped ContDiff Topology NNReal

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)

/-- A holomorphic vector field admits a local real flow whose time maps are
holomorphic in the initial value, uniformly for small times near a given point. -/
theorem exists_holomorphic_local_flow {Y : V → V} {z : V} (hY : ContDiffAt ℂ ω Y z) :
    ∃ S : ℝ → V → V, (∀ y, S 0 y = y) ∧
      ∀ᶠ p : ℝ × V in 𝓝 (0, z), DifferentiableAt ℝ (Function.uncurry S) p ∧
        DifferentiableAt ℂ (S p.1) p.2 ∧
        HasDerivAt (fun s ↦ S s p.2) (Y (S p.1 p.2)) p.1 := by
  obtain ⟨U, hU, hu⟩ := hY.contDiffOn (m := 2) (by simp) (by simp)
  obtain ⟨Φ, hΦ, h₀, _, hd⟩ := ODE.exists_contDiffAt_localFlow (n := 1) Y
    (hu.restrict_scalars ℝ) hU
  let S := fun (t : ℝ) y ↦ Φ y t
  have hS : ContDiffAt ℝ 2 (Function.uncurry S) (0, z) :=
    hΦ.comp (0, z) (contDiffAt_snd.prodMk contDiffAt_fst)
  have hswap : Tendsto (fun p : ℝ × V ↦ (p.2,p.1)) (𝓝 (0,z)) (𝓝 (z,0)) :=
    (continuous_snd.prodMk continuous_fst).continuousAt
  have hsd : ∀ᶠ p : ℝ × V in 𝓝 (0, z),
      HasDerivAt (fun s ↦ S s p.2) (Y (S p.1 p.2)) p.1 :=
    hswap.eventually hd
  have hlim : Tendsto (Function.uncurry S) (𝓝 (0, z)) (𝓝 z) := by
    simpa only [Function.uncurry, S, h₀] using hS.continuousAt.tendsto
  let K : ℝ≥0 := ‖fderiv ℂ Y z‖₊ + 1
  have hK : ∀ᶠ y in 𝓝 z, ‖fderiv ℂ Y y‖ < K :=
    (hY.fderiv_right (m := 0) (by simp)).continuousAt.norm.eventually
      (gt_mem_nhds (by simp [K]))
  have h := ((hS.eventually (by simp)).and hsd).and
    (hlim.eventually ((hY.eventually (by simp)).and hK))
  rw [nhds_prod_eq] at h
  obtain ⟨A, hA, B, hB, hab⟩ := Filter.mem_prod_iff.mp h
  obtain ⟨a, b, h0, ha⟩ := mem_nhds_iff_exists_Ioo_subset.mp hA
  obtain ⟨D, hD, ho, hz⟩ := mem_nhds_iff.mp hB
  refine ⟨S, h₀, ?_⟩
  rw [nhds_prod_eq]
  filter_upwards [Filter.prod_mem_prod (isOpen_Ioo.mem_nhds h0) (ho.mem_nhds hz)]
    with ⟨t,y⟩ ⟨ht,hy⟩
  have hs := hab (show (t,y) ∈ A ×ˢ B from ⟨ha ht, hD hy⟩)
  have hr : DifferentiableAt ℝ (Function.uncurry S) (t,y) := hs.1.1.differentiableAt two_ne_zero
  refine ⟨hr, ?_, hs.1.2⟩
  have hr' : DifferentiableAt ℝ (S t) y :=
    hr.comp y (hasFDerivAt_prodMk_right t y).differentiableAt
  have hm (c : ℂ) (v : V) : fderiv ℝ (S t) y (c • v) = c • fderiv ℝ (S t) y v := by
    have hu' (s : ℝ) (hs : s ∈ Ioo a b) :=
      hab (show (s,y) ∈ A ×ˢ B from ⟨ha hs, hD hy⟩)
    apply gradient_variation_map_smul S Y (K := K) (fun s h ↦ (hu' s h).1.1)
      (fun s h ↦ (hu' s h).2.1.differentiableAt (by simp))
      (fun s h ↦ (hu' s h).2.2.le) _ c v h0 ht
    · rw [show S 0 = id from funext h₀, fderiv_id]
      rfl
    · intro s hs
      filter_upwards [ho.mem_nhds hy] with u hu
      exact (hab (show (s,u) ∈ A ×ˢ B from ⟨ha hs, hD hu⟩)).1.2
  let L : V →L[ℂ] V := {
    toFun := fderiv ℝ (S t) y
    map_add' := map_add _
    map_smul' := hm
    cont := (fderiv ℝ (S t) y).continuous }
  exact (differentiableAt_iff_restrictScalars ℝ hr').mpr ⟨L, rfl⟩

private theorem flow_fderiv_apply {R : ℝ → V → V} {s : ℝ} {y b : V}
    (hr : DifferentiableAt ℝ (Function.uncurry R) (s,y))
    (hz : DifferentiableAt ℂ (R s) y) (ht : HasDerivAt (fun t ↦ R t y) b s)
    (r : ℝ) (v : V) :
    fderiv ℝ (Function.uncurry R) (s,y) (r,v) = r • b + fderiv ℂ (R s) y v := by
  have hda := hr.hasFDerivAt.comp s (hasFDerivAt_prodMk_left (𝕜 := ℝ) s y)
  have ha := hda.unique ht.hasFDerivAt
  have hdb := hr.hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) s y)
  have hb := hdb.unique (hz.hasFDerivAt.restrictScalars ℝ)
  rw [show (r,v) = (r,(0 : V)) + ((0 : ℝ),v) by simp, map_add]
  exact congrArg₂ (· + ·) (DFunLike.congr_fun ha r) (DFunLike.congr_fun hb v)

private theorem complex_time_derivative {R S : ℝ → V → V} {t : ℂ} {y a b : V}
    (hr : DifferentiableAt ℝ (Function.uncurry R) (t.re, S t.im y))
    (hrz : DifferentiableAt ℂ (R t.re) (S t.im y))
    (hrt : HasDerivAt (fun s ↦ R s (S t.im y)) b t.re)
    (hs : DifferentiableAt ℝ (Function.uncurry S) (t.im,y))
    (hsz : DifferentiableAt ℂ (S t.im) y)
    (hst : HasDerivAt (fun s ↦ S s y) (Complex.I • a) t.im)
    (hpush : fderiv ℂ (R t.re) (S t.im y) a = b) :
    HasFDerivAt (fun p : ℂ × V ↦ R p.1.re (S p.1.im p.2))
      (((ContinuousLinearMap.fst ℂ ℂ V).smulRight b) +
        ((fderiv ℂ (R t.re) (S t.im y)).comp
          ((fderiv ℂ (S t.im) y).comp (ContinuousLinearMap.snd ℂ ℂ V)))) (t,y) := by
  let re := Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ V)
  let im := Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ V)
  let z := ContinuousLinearMap.snd ℝ ℂ V
  have hd := hr.hasFDerivAt.comp (t,y)
    (re.hasFDerivAt.prodMk (hs.hasFDerivAt.comp (t,y) (im.prod z).hasFDerivAt))
  refine hasFDerivAt_of_restrictScalars ℝ hd ?_
  symm
  apply ContinuousLinearMap.ext
  rintro ⟨r,v⟩
  change fderiv ℝ (Function.uncurry R) (t.re, S t.im y)
    (r.re, fderiv ℝ (Function.uncurry S) (t.im,y) (r.im,v)) =
    r • b + fderiv ℂ (R t.re) (S t.im y) (fderiv ℂ (S t.im) y v)
  rw [flow_fderiv_apply hr hrz hrt, flow_fderiv_apply hs hsz hst, map_add, ← Complex.coe_smul r.im,
    map_smul, map_smul, hpush, ← add_assoc, ← Complex.coe_smul r.re,
    smul_smul, ← add_smul, Complex.re_add_im]

/-- A real flow preserving its holomorphic generator extends to complex times
by first flowing along the rotated generator. Both the joint holomorphicity and
the complex differential equation hold on a neighborhood of the initial data. -/
theorem exists_complex_time_flow (R : ℝ → V → V) {Y : V → V} {z : V}
    (hY : ContDiffAt ℂ ω Y z)
    (hR : ∀ᶠ p : ℝ × V in 𝓝 (0, z), DifferentiableAt ℝ (Function.uncurry R) p ∧
      DifferentiableAt ℂ (R p.1) p.2 ∧
      HasDerivAt (fun s ↦ R s p.2) (Y (R p.1 p.2)) p.1 ∧
      fderiv ℂ (R p.1) p.2 (Y p.2) = Y (R p.1 p.2)) :
    ∃ S : ℝ → V → V, (∀ y, S 0 y = y) ∧ ContinuousAt (Function.uncurry S) (0,z) ∧
      ContDiffAt ℂ ω (fun p : ℂ × V ↦ R p.1.re (S p.1.im p.2)) (0,z) ∧
      ∀ᶠ p : ℂ × V in 𝓝 (0,z), HasDerivAt (fun s : ℂ ↦ R s.re (S s.im p.2))
        (Y (R p.1.re (S p.1.im p.2))) p.1 := by
  obtain ⟨S, h₀, hS⟩ := exists_holomorphic_local_flow (Y := fun y ↦ Complex.I • Y y)
    (hY.const_smul _)
  have hc := hS.self_of_nhds.1.continuousAt
  have ht : Tendsto (fun p : ℂ × V ↦ (p.1.im,p.2)) (𝓝 (0,z)) (𝓝 (0,z)) :=
    ((Complex.continuous_im.comp continuous_fst).prodMk continuous_snd).continuousAt
  have hu : Tendsto (fun p : ℂ × V ↦ (p.1.re,S p.1.im p.2)) (𝓝 (0,z)) (𝓝 (0,z)) := by
    have hs : Tendsto (Function.uncurry S) (𝓝 (0,z)) (𝓝 z) := by
      simpa only [Function.uncurry, h₀] using hc.tendsto
    exact (Complex.continuous_re.comp continuous_fst).continuousAt.prodMk_nhds (hs.comp ht)
  let F := fun p : ℂ × V ↦ R p.1.re (S p.1.im p.2)
  have hd : ∀ᶠ p : ℂ × V in 𝓝 (0,z), DifferentiableAt ℂ F p ∧
      HasDerivAt (fun s : ℂ ↦ F (s,p.2)) (Y (F p)) p.1 := by
    filter_upwards [ht.eventually hS, hu.eventually hR] with ⟨s,y⟩ hs hr
    have h := complex_time_derivative (R := R) (S := S) (t := s) (y := y)
      hr.1 hr.2.1 hr.2.2.1 hs.1 hs.2.1 hs.2.2 hr.2.2.2
    refine ⟨h.differentiableAt, ?_⟩
    have hx := (h.comp s (hasFDerivAt_prodMk_left (𝕜 := ℂ) s y)).hasDerivAt
    change HasDerivAt (fun t : ℂ ↦ F (t,y))
      ((1 : ℂ) • Y (F (s,y)) + fderiv ℂ (R s.re) (S s.im y) (fderiv ℂ (S s.im) y 0)) s at hx
    rwa [one_smul, map_zero, map_zero, add_zero] at hx
  refine ⟨S, h₀, hc, ?_, hd.mono fun _ hp ↦ hp.2⟩
  have hdiff : DifferentiableOn ℂ F {p | DifferentiableAt ℂ F p} :=
    fun _ hp ↦ (show DifferentiableAt ℂ F _ from hp).differentiableWithinAt
  exact (hdiff.analyticAt_of_finiteDimensional (hd.mono fun _ hp ↦ hp.1)).contDiffAt

end LeanGeometry.Kahler
