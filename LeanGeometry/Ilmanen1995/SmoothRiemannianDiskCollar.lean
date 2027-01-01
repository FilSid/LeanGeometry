module

public import LeanGeometry.Ilmanen1995.SmoothRiemannianDiskFlow

/-! # Smooth Riemannian disk recognition: two-step collar gluing

Completing the proof of the smooth Riemannian disk recognition theorem on top of
`SmoothRiemannianDiskFlow`:

* **Step D2**: Two-step disjoint collar gluing (circle-preserving angular map
  followed by ray-preserving radial map) yielding
  `CollaredRegion.exists_diffeomorph_ball_complex_agreeing_on_outerCollar` and
  `CollaredRegion.exists_diffeomorph_ball_plane_agreeing_on_outerCollar`.
-/

@[expose] public section

namespace LeanGeometry.Ilmanen1995

open Set Function Filter Topology Metric MeasureTheory Bundle
open TopologicalSpace (Opens)
open scoped Manifold ContDiff RealInnerProductSpace ComplexConjugate ENNReal NNReal Gradient
open scoped Laplacian Matrix Distributions

universe u

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓘(ℝ, E2)

variable {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace Plane M] [IsManifold IP ∞ M]
  {C : CollaredRegion M}

/-! ## Section 5 (Step D2): Two-step collar gluing and disk-recognition diffeomorphisms -/

section CollarGluing

open TauCeti

/-- Smooth monotone transition equal to `0` on `(-∞, a]` and `1` on `[b, ∞)` (for `a < b`). -/
private noncomputable def smoothRamp (a b t : ℝ) : ℝ :=
  Real.smoothTransition ((t - a) / (b - a))

private theorem contDiff_smoothRamp (a b : ℝ) : ContDiff ℝ ∞ (smoothRamp a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

private theorem smoothRamp_eq_zero {a b t : ℝ} (hab : a < b) (ht : t ≤ a) :
    smoothRamp a b t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

private theorem smoothRamp_eq_one {a b t : ℝ} (hab : a < b) (ht : b ≤ t) :
    smoothRamp a b t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by linarith))

private theorem smoothRamp_mem_Icc (a b t : ℝ) : smoothRamp a b t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem deriv_smoothRamp_nonneg {a b : ℝ} (hab : a < b) (t : ℝ) :
    0 ≤ deriv (smoothRamp a b) t := by
  have hm : Monotone (smoothRamp a b) := fun x y hxy ↦
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by linarith))
  exact hm.deriv_nonneg

/-- Smooth inverse of a bijective smooth map between open subsets of `ℂ` with everywhere
injective real Fréchet derivative. -/
private theorem contDiffAt_invFunOn_of_inj_fderiv {U V : Set ℂ} (hU : IsOpen U) (_hV : IsOpen V)
    {F : ℂ → ℂ} (hF_sm : ContDiffOn ℝ ∞ F U) (hF_bij : BijOn F U V)
    (hF_inj_d : ∀ z ∈ U, Injective (fderiv ℝ F z))
    {y : ℂ} (hy : y ∈ V) :
    ContDiffAt ℝ ∞ (invFunOn F U) y := by
  obtain ⟨z, hz, rfl⟩ := hF_bij.surjOn hy
  have hsm : ContDiffAt ℝ ∞ F z := hF_sm.contDiffAt (hU.mem_nhds hz)
  have hbij_d : Bijective (fderiv ℝ F z).toLinearMap :=
    ⟨hF_inj_d z hz, LinearMap.injective_iff_surjective.mp (hF_inj_d z hz)⟩
  let e : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective (fderiv ℝ F z).toLinearMap hbij_d).toContinuousLinearEquiv
  have he_eq : (e : ℂ →L[ℝ] ℂ) = fderiv ℝ F z := ContinuousLinearMap.ext fun _ ↦ rfl
  have hfd : HasFDerivAt F (e : ℂ →L[ℝ] ℂ) z := he_eq ▸ (hsm.differentiableAt (by simp)).hasFDerivAt
  have hsfd : HasStrictFDerivAt F (e : ℂ →L[ℝ] ℂ) z := hsm.hasStrictFDerivAt hfd (by simp)
  let hloc := hsfd.toOpenPartialHomeomorph F
  have hinv_sm : ContDiffAt ℝ ∞ (hsm.localInverse hfd (by simp)) (F z) :=
    hsm.to_localInverse hfd (by simp)
  have hsrc_mem : z ∈ hloc.source ∩ U := ⟨hsfd.mem_toOpenPartialHomeomorph_source, hz⟩
  have hev : invFunOn F U =ᶠ[𝓝 (F z)] hsm.localInverse hfd (by simp) := by
    have hopen : IsOpen (hloc.target ∩ hloc.symm ⁻¹' U) :=
      hloc.continuousOn_symm.isOpen_inter_preimage hloc.open_target hU
    have hmem : F z ∈ hloc.target ∩ hloc.symm ⁻¹' U :=
      ⟨hloc.map_source hsrc_mem.1, by change hloc.symm (hloc z) ∈ U; rw [hloc.left_inv hsrc_mem.1]; exact hz⟩
    filter_upwards [hopen.mem_nhds hmem] with w hw
    have hw_src : hloc.symm w ∈ U := hw.2
    have hFw : F (hloc.symm w) = w := hloc.right_inv hw.1
    calc invFunOn F U w = invFunOn F U (F (hloc.symm w)) := by rw [hFw]
      _ = hloc.symm w := hF_bij.injOn.leftInvOn_invFunOn hw_src
      _ = hsm.localInverse hfd (by simp) w := rfl
  exact hinv_sm.congr_of_eventuallyEq hev

/-- Smooth inverse of a bijective smooth map from a nonempty smooth surface `X` (`IP`) to an
open subset `V ⊆ ℂ` (`IC`) with everywhere injective differential. -/
private theorem contMDiffAt_invFun_surface_to_complex
    {X : Type u} [TopologicalSpace X] [ChartedSpace Plane X] [IsManifold IP ∞ X] [Nonempty X]
    {V : Set ℂ} (_hV : IsOpen V)
    {F : X → ℂ} (hF_sm : ContMDiff IP IC ∞ F)
    (hF_bij : BijOn F univ V)
    (hF_inj_d : ∀ x : X, Injective (mfderiv IP IC F x))
    {y : ℂ} (hy : y ∈ V) :
    ContMDiffAt IC IP ∞ (invFun F) y := by
  obtain ⟨x, _, rfl⟩ := hF_bij.surjOn hy
  let c := chartAt Plane x
  let e : OpenPartialHomeomorph X ℂ := c.trans Complex.equivRealProdCLM.symm.toHomeomorph.toOpenPartialHomeomorph
  have hxe : x ∈ e.source := ⟨mem_chart_source Plane x, mem_univ _⟩
  let G : ℂ → ℂ := F ∘ e.symm
  have hsm_es_at : ContMDiffAt IC IP ∞ e.symm (e x) := by
    have h1 : ContMDiffAt IP IP ∞ c.symm (Complex.equivRealProdCLM (e x)) :=
      contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (by
        change Complex.equivRealProdCLM (Complex.equivRealProdCLM.symm (c x)) ∈ c.target
        rw [Complex.equivRealProdCLM.apply_symm_apply]
        exact c.map_source (mem_chart_source _ _)))
    have h2 : ContMDiffAt IC IP ∞ (Complex.equivRealProdCLM : ℂ → Plane) (e x) :=
      Complex.equivRealProdCLM.contDiff.contMDiff.contMDiffAt
    exact h1.comp (e x) h2
  have hG_sm : ContDiffAt ℝ ∞ G (e x) :=
    (hF_sm.contMDiffAt.comp (e x) hsm_es_at).contDiffAt
  have hG_inj_d : Injective (fderiv ℝ G (e x)) := by
    intro v₁ v₂ h
    have hd_symm : MDifferentiableAt IC IP e.symm (e x) := hsm_es_at.mdifferentiableAt (by simp)
    have hd_to : MDifferentiableAt IP IC e x :=
      ((Complex.equivRealProdCLM.symm.contDiff.contMDiff.contMDiffAt (n := ∞)).comp x
        ((contMDiffOn_chart (I := IP) (n := ∞)).contMDiffAt (c.open_source.mem_nhds (mem_chart_source _ _)))).mdifferentiableAt (by simp)
    have hd_F : MDifferentiableAt IP IC F (e.symm (e x)) := by
      rw [e.left_inv hxe]; exact hF_sm.contMDiffAt.mdifferentiableAt (by simp)
    have h1 : mfderiv IP IC F x (mfderiv IC IP e.symm (e x) v₁) =
        mfderiv IP IC F x (mfderiv IC IP e.symm (e x) v₂) := by
      have hL : (mfderiv IC IC G (e x)) (v₁ : TangentSpace IC (e x)) =
          (mfderiv IP IC F x) ((mfderiv IC IP e.symm (e x)) (v₁ : TangentSpace IC (e x))) := by
        have hcomp := congrArg (fun L ↦ L (v₁ : TangentSpace IC (e x))) (mfderiv_comp (e x) hd_F hd_symm)
        change (mfderiv IC IC G (e x)) v₁ = (mfderiv IP IC F (e.symm (e x))) ((mfderiv IC IP e.symm (e x)) v₁) at hcomp
        rw [e.left_inv hxe] at hcomp
        exact hcomp
      have hR : (mfderiv IC IC G (e x)) (v₂ : TangentSpace IC (e x)) =
          (mfderiv IP IC F x) ((mfderiv IC IP e.symm (e x)) (v₂ : TangentSpace IC (e x))) := by
        have hcomp := congrArg (fun L ↦ L (v₂ : TangentSpace IC (e x))) (mfderiv_comp (e x) hd_F hd_symm)
        change (mfderiv IC IC G (e x)) v₂ = (mfderiv IP IC F (e.symm (e x))) ((mfderiv IC IP e.symm (e x)) v₂) at hcomp
        rw [e.left_inv hxe] at hcomp
        exact hcomp
      have hG : (mfderiv IC IC G (e x)) (v₁ : TangentSpace IC (e x)) =
          (mfderiv IC IC G (e x)) (v₂ : TangentSpace IC (e x)) := by
        rwa [mfderiv_eq_fderiv]
      exact hL.symm.trans (hG.trans hR)
    have h2 : mfderiv IC IP e.symm (e x) v₁ = mfderiv IC IP e.symm (e x) v₂ :=
      hF_inj_d x h1
    have hd_e_at : MDifferentiableAt IP IC e (e.symm (e x)) := by rwa [e.left_inv hxe]
    have hid : e ∘ e.symm =ᶠ[𝓝 (e x)] id := by
      filter_upwards [e.open_target.mem_nhds (e.map_source hxe)] with z hz; exact e.right_inv hz
    have heq_id : ∀ v : ℂ, mfderiv IP IC e x (mfderiv IC IP e.symm (e x) v) = v := fun v ↦ by
      have hv : (mfderiv IC IC (e ∘ e.symm) (e x)) (v : TangentSpace IC (e x)) =
          (mfderiv IP IC e x) ((mfderiv IC IP e.symm (e x)) (v : TangentSpace IC (e x))) := by
        have hcomp := congrArg (fun L ↦ L (v : TangentSpace IC (e x))) (mfderiv_comp (e x) hd_e_at hd_symm)
        change (mfderiv IC IC (e ∘ e.symm) (e x)) v = (mfderiv IP IC e (e.symm (e x))) ((mfderiv IC IP e.symm (e x)) v) at hcomp
        rw [e.left_inv hxe] at hcomp
        exact hcomp
      have hidv : (mfderiv IC IC (e ∘ e.symm) (e x)) (v : TangentSpace IC (e x)) = v := by
        rw [Filter.EventuallyEq.mfderiv_eq hid, mfderiv_id]; rfl
      exact hv.symm.trans hidv
    rw [← heq_id v₁, ← heq_id v₂, h2]
  have hbij_d : Bijective (fderiv ℝ G (e x)).toLinearMap :=
    ⟨hG_inj_d, LinearMap.injective_iff_surjective.mp hG_inj_d⟩
  let L : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective (fderiv ℝ G (e x)).toLinearMap hbij_d).toContinuousLinearEquiv
  have hL_eq : (L : ℂ →L[ℝ] ℂ) = fderiv ℝ G (e x) := ContinuousLinearMap.ext fun _ ↦ rfl
  have hfd : HasFDerivAt G (L : ℂ →L[ℝ] ℂ) (e x) := hL_eq ▸ (hG_sm.differentiableAt (by simp)).hasFDerivAt
  have hsfd : HasStrictFDerivAt G (L : ℂ →L[ℝ] ℂ) (e x) := hG_sm.hasStrictFDerivAt hfd (by simp)
  let hloc := hsfd.toOpenPartialHomeomorph G
  have hinv_sm : ContDiffAt ℝ ∞ (hG_sm.localInverse hfd (by simp)) (G (e x)) :=
    hG_sm.to_localInverse hfd (by simp)
  have hGe : G (e x) = F x := by dsimp [G]; rw [e.left_inv hxe]
  rw [hGe] at hinv_sm
  have hinv_eq : invFun F =ᶠ[𝓝 (F x)] fun w ↦ e.symm (hG_sm.localInverse hfd (by simp) w) := by
    have hopen : IsOpen (hloc.target ∩ hloc.symm ⁻¹' e.target) :=
      hloc.continuousOn_symm.isOpen_inter_preimage hloc.open_target e.open_target
    have hmem : F x ∈ hloc.target ∩ hloc.symm ⁻¹' e.target := by
      rw [← hGe]
      exact ⟨hloc.map_source hsfd.mem_toOpenPartialHomeomorph_source, by
        change hloc.symm (hloc (e x)) ∈ e.target
        rw [hloc.left_inv hsfd.mem_toOpenPartialHomeomorph_source]; exact e.map_source hxe⟩
    filter_upwards [hopen.mem_nhds hmem] with w hw
    have hGw : F (e.symm (hloc.symm w)) = w := hloc.right_inv hw.1
    exact (hF_bij.injOn.eq_iff (mem_univ _) (mem_univ _)).mp
      ((Function.invFun_eq (show ∃ y : X, F y = w from ⟨e.symm (hloc.symm w), hGw⟩)).trans hGw.symm)
  have hloc_ex : hG_sm.localInverse hfd (by simp) (F x) = e x := by
    rw [← hGe]; exact hloc.left_inv hsfd.mem_toOpenPartialHomeomorph_source
  have hsm_es_at' : ContMDiffAt IC IP ∞ e.symm (hG_sm.localInverse hfd (by simp) (F x)) := by
    rwa [hloc_ex]
  exact (hsm_es_at'.comp (F x) hinv_sm.contMDiffAt).congr_of_eventuallyEq hinv_eq

/-- Helper: in `ℂ`, any vector orthogonal to `z ≠ 0` is a real multiple of `Complex.I * z`. -/
private theorem eq_real_smul_I_mul_of_inner_eq_zero {z v : ℂ} (hz : z ≠ 0) (h : inner ℝ z v = 0) :
    ∃ t : ℝ, v = t • (Complex.I * z) := by
  have hre : (v * starRingEnd ℂ z).re = 0 := by
    have h1 : inner ℝ z v = (v * starRingEnd ℂ z).re := by
      rw [Complex.inner]
    linarith
  refine ⟨(v * starRingEnd ℂ z).im / ‖z‖ ^ 2, ?_⟩
  have hmul : v * starRingEnd ℂ z = (((v * starRingEnd ℂ z).im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hre]
  have hzz : z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hnsq_ne : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hz).ne'
  rw [Complex.real_smul]
  have : (((v * starRingEnd ℂ z).im / ‖z‖ ^ 2 : ℝ) : ℂ) * (Complex.I * z) * starRingEnd ℂ z =
      v * starRingEnd ℂ z := by
    calc (((v * starRingEnd ℂ z).im / ‖z‖ ^ 2 : ℝ) : ℂ) * (Complex.I * z) * starRingEnd ℂ z
        = (((v * starRingEnd ℂ z).im / ‖z‖ ^ 2 : ℝ) : ℂ) * Complex.I * (z * starRingEnd ℂ z) := by ring
      _ = (((v * starRingEnd ℂ z).im / ‖z‖ ^ 2 : ℝ) : ℂ) * Complex.I * ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [hzz]
      _ = (((v * starRingEnd ℂ z).im : ℝ) : ℂ) * Complex.I := by push_cast; field_simp [hnsq_ne]
      _ = v * starRingEnd ℂ z := hmul.symm
  exact (mul_right_cancel₀ ((map_ne_zero (starRingEnd ℂ)).mpr hz) this).symm

/-- Clean interface decoupling Steps 1–2b'' (Green function + circle untwist + angular alignment)
from Step 2c (ray-preserving radial collar gluing). -/
private structure AlignedCollarData (C : CollaredRegion M) where
  ε₁ : ℝ
  hε₁_pos : 0 < ε₁
  ε₂ : ℝ
  hε₂_pos : 0 < ε₂
  hε₂_lt : ε₂ < ε₁
  r_b : ℝ
  hrb_lo : 3 / 2 < r_b
  hrb_hi : r_b < 7 / 4
  r_a : ℝ
  hra_lo : 3 / 2 < r_a
  hra_lt_rb : r_a < r_b
  U₀ : Set ↥C.U
  hU₀_open : IsOpen U₀
  Φ₁_fun : ↥C.U → ℂ
  Φ₁_inv : ℂ → ↥C.U
  hΦ₁_sm : ∀ x ∈ U₀, ContMDiffAt IP IC ∞ Φ₁_fun x
  hΦ₁_inv_sm : ∀ z : ℂ, ‖z‖ < 1 + ε₁ → ContMDiffAt IC IP ∞ Φ₁_inv z
  hΦ₁_left : ∀ x ∈ U₀, Φ₁_inv (Φ₁_fun x) = x
  hΦ₁_injOn : InjOn Φ₁_fun U₀
  ψ_sub : ℂ → ↥C.U
  hψ_sub_eq : ∀ (w : ℂ) (hw : w ∈ collarAnnulus), ψ_sub w = ⟨C.ψ w, C.hψ_maps hw⟩
  hψ_sub_sm : ContMDiffOn IC IP ∞ ψ_sub collarAnnulus
  hψ_sub_inv_sm : ∀ w ∈ collarAnnulus, ContMDiffAt IP IC ∞ (fun x : ↥C.U ↦ C.ψ_inv x.val) (ψ_sub w)
  f_rad : ℂ → ℝ
  M_f : ℝ
  hfrad_ab : ∀ w : ℂ, r_a ≤ ‖w‖ → ‖w‖ ≤ r_b →
    0 < f_rad w ∧ f_rad w ≤ M_f ∧ f_rad w < 1 + ε₂ ∧
    ContDiffAt ℝ ∞ f_rad w ∧ 0 < fderiv ℝ f_rad w (((1 / ‖w‖ : ℝ) : ℂ) * w)
  B_fun : ℂ → ℂ
  hB_norm : ∀ z : ℂ, ‖B_fun z‖ = ‖z‖
  hB_sm : ContDiffOn ℝ ∞ B_fun (ball (0 : ℂ) (1 + ε₂))
  hB_inj_d : ∀ z ∈ ball (0 : ℂ) (1 + ε₂), Injective (fderiv ℝ B_fun z)
  hB_injOn : InjOn B_fun (ball (0 : ℂ) (1 + ε₂))
  hSigma_U₂ : ∀ x : ↥C.U, x.val ∈ C.SigmaBar → x ∈ U₀ ∧ ‖Φ₁_fun x‖ < 1 + ε₂
  hcollar_U₂ : ∀ w ∈ collarAnnulus, ‖w‖ ≤ r_b →
    ψ_sub w ∈ U₀ ∧ ‖Φ₁_fun (ψ_sub w)‖ < 1 + ε₂
  hB_align : ∀ w : ℂ, r_a ≤ ‖w‖ → ‖w‖ ≤ r_b →
    B_fun (Φ₁_fun (ψ_sub w)) = ((f_rad w : ℝ) : ℂ) * (w / ((‖w‖ : ℝ) : ℂ))
  h0_in_core : ∃ x₀ : ↥C.U, (¬ ∃ w ∈ collarAnnulus, r_a ≤ ‖w‖ ∧ x₀.val = C.ψ w) ∧
    B_fun (Φ₁_fun x₀) = 0

set_option maxHeartbeats 800000 in
private theorem exists_aligned_collar_data
    (C : CollaredRegion M)
    [FiniteCWType ↥C.SigmaBar]
    (hSigma_euler : eulerChar ↥C.SigmaBar = 1) :
    Nonempty (AlignedCollarData C) := by
  classical
  have : ConnectedSpace (DoubleE2 C) := inferInstance
  obtain ⟨S⟩ := C.exists_symmetricFlatMetricData
  obtain ⟨Ω, ε₀, hΩ_open, Ψ, hε₀_pos, hHpos_sub_Ω, hxNeg_not_Ω, _, hΨ_zero, hΨ_norm, hΨ_eq1, hΨ_lt1⟩ :=
    exists_greenFn_flow_diffeomorph hSigma_euler S
  let _ : ChartedSpace ℂ ↥(ball (0 : ℂ) (Real.exp ε₀)) :=
    TopologicalSpace.Opens.instChartedSpace (s := ⟨ball (0 : ℂ) (Real.exp ε₀), isOpen_ball⟩)
  let _ : ChartedSpace E2 ↥Ω :=
    TopologicalSpace.Opens.instChartedSpace (s := ⟨Ω, hΩ_open⟩)
  have ⟨hneg, hpos, _⟩ := greenFn_sign_trichotomy hSigma_euler S
  -- Step 1: Shrink `ball 0 (exp ε₀)` to `ball 0 (1 + ε₁)` whose `Ψ`-image lies in `range doubleSheetPos`.
  have hfix_sub_range : doubleFixSet C ⊆ range (doubleSheetPos (C := C)) := fun x hx ↦ by
    obtain ⟨w, hw, _, rfl⟩ := (mem_doubleFixSet_iff x).1 hx
    exact ⟨⟨C.ψ w, C.hψ_maps hw⟩, rfl⟩
  have hHpos_sub_range : doubleHpos C ⊆ range (doubleSheetPos (C := C)) := fun x ⟨a, _, ha⟩ ↦ ⟨a, ha⟩
  have hopen_r : IsOpen (range (doubleSheetPos (C := C))) :=
    (isOpenEmbedding_doubleSheetPos (C := C)).isOpen_range
  let V_pre : Set ℂ := Subtype.val '' (Ψ.symm '' (Subtype.val ⁻¹' range (doubleSheetPos (C := C))))
  have hV_open : IsOpen V_pre :=
    isOpen_ball.isOpenMap_subtype_val _
      (Ψ.symm.toHomeomorph.isOpenMap _ (hopen_r.preimage continuous_subtype_val))
  have hsph_sub_V : sphere (0 : ℂ) 1 ⊆ V_pre := fun z hz ↦ by
    have hlt : ‖z‖ < Real.exp ε₀ := by
      rw [mem_sphere_zero_iff_norm.mp hz]; exact Real.one_lt_exp_iff.mpr hε₀_pos
    refine ⟨⟨z, mem_ball_zero_iff.mpr hlt⟩, ⟨Ψ ⟨z, mem_ball_zero_iff.mpr hlt⟩, ?_, Ψ.symm_apply_apply _⟩, rfl⟩
    apply hfix_sub_range
    rw [← hΨ_eq1 (Ψ ⟨z, mem_ball_zero_iff.mpr hlt⟩), Ψ.symm_apply_apply]
    exact mem_sphere_zero_iff_norm.mp hz
  obtain ⟨δ_r, hδ_r_pos, hthick_V⟩ :=
    (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open hV_open hsph_sub_V
  let ε₁ : ℝ := min (δ_r / 2) ((Real.exp ε₀ - 1) / 2)
  have hε₁_pos : 0 < ε₁ := lt_min (by positivity) (by linarith [Real.one_lt_exp_iff.mpr hε₀_pos])
  have h1ε₁ : 1 + ε₁ < Real.exp ε₀ := by
    linarith [min_le_right (δ_r / 2) ((Real.exp ε₀ - 1) / 2), Real.one_lt_exp_iff.mpr hε₀_pos]
  have hε₁_range : ∀ z : ℂ, (hz : ‖z‖ < 1 + ε₁) →
      (Ψ ⟨z, mem_ball_zero_iff.mpr (lt_trans hz h1ε₁)⟩).val ∈ range (doubleSheetPos (C := C)) := by
    intro z hz
    by_cases h1 : ‖z‖ < 1
    · exact hHpos_sub_range ((hΨ_lt1 (Ψ ⟨z, mem_ball_zero_iff.mpr (lt_trans hz h1ε₁)⟩)).mp
        (by rwa [Ψ.symm_apply_apply])).1
    · have hz_ge : 1 ≤ ‖z‖ := not_lt.mp h1
      have hmem_t : z ∈ Metric.thickening δ_r (sphere (0 : ℂ) 1) := by
        rw [Metric.mem_thickening_iff]
        refine ⟨(1 / ‖z‖ : ℝ) • z, ?_, ?_⟩
        · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
            div_mul_cancel₀ _ (by linarith)]
        · rw [dist_eq_norm, show z - (1 / ‖z‖ : ℝ) • z = ((‖z‖ - 1) / ‖z‖ : ℝ) • z by
            rw [Complex.real_smul, Complex.real_smul]; push_cast
            have hzn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (by linarith : ‖z‖ ≠ 0)
            field_simp [hzn],
            norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (by linarith)]
          linarith [min_le_left (δ_r / 2) ((Real.exp ε₀ - 1) / 2)]
      obtain ⟨w, ⟨p, hp, hwp⟩, hwz⟩ := hthick_V hmem_t
      have hw_eq : w = ⟨z, mem_ball_zero_iff.mpr (lt_trans hz h1ε₁)⟩ := Subtype.ext hwz
      rw [← hw_eq, ← hwp, Ψ.apply_symm_apply]
      exact hp
  -- Pull back `Ψ` along `doubleSheetPos` to `Φ₀ : ↥U₀ ≃ₘ⟮IP, IC⟯ ↥(ball 0 (1 + ε₁))`.
  let U₀ : Set ↥C.U := doubleSheetPos ⁻¹'
    (Subtype.val '' (Ψ '' {w : ↥(ball (0 : ℂ) (Real.exp ε₀)) | ‖w.val‖ < 1 + ε₁}))
  have hU₀_open : IsOpen U₀ :=
    (hΩ_open.isOpenMap_subtype_val _ (Ψ.toHomeomorph.isOpenMap _
      (isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const))).preimage
      (continuous_doubleSheetPos (C := C))
  let u₀Open : TopologicalSpace.Opens ↥C.U := ⟨U₀, hU₀_open⟩
  let _ : ChartedSpace Plane ↥U₀ := u₀Open.instChartedSpace
  let ballE₀Open : TopologicalSpace.Opens ℂ := ⟨ball (0 : ℂ) (Real.exp ε₀), isOpen_ball⟩
  let ball1Open : TopologicalSpace.Opens ℂ := ⟨ball (0 : ℂ) (1 + ε₁), isOpen_ball⟩
  let _ : ChartedSpace ℂ ↥(ball (0 : ℂ) (1 + ε₁)) := ball1Open.instChartedSpace
  let ωOpen : TopologicalSpace.Opens (DoubleE2 C) := ⟨Ω, hΩ_open⟩
  have hU₀_mem_Ω : ∀ x ∈ U₀, doubleSheetPos x ∈ Ω := by
    rintro x ⟨p, _, hp⟩; rw [← hp]; exact p.2
  have hU₀_symm_lt : ∀ x (hx : x ∈ U₀), ‖(Ψ.symm ⟨doubleSheetPos x, hU₀_mem_Ω x hx⟩).val‖ < 1 + ε₁ := by
    rintro x ⟨p, ⟨w, hw, hwp⟩, hp⟩
    have : (⟨doubleSheetPos x, hU₀_mem_Ω x ⟨p, ⟨w, hw, hwp⟩, hp⟩⟩ : ↥Ω) = Ψ w :=
      Subtype.ext (hp.symm.trans (congrArg Subtype.val hwp.symm))
    rw [this, Ψ.symm_apply_apply]; exact hw
  let Φ₀_fun : ↥C.U → ℂ := fun x ↦
    if hx : doubleSheetPos x ∈ Ω then (Ψ.symm ⟨doubleSheetPos x, hx⟩).val else 0
  let Φ₀_inv : ℂ → ↥C.U := fun z ↦
    if hz : ‖z‖ < Real.exp ε₀ then doubleSheetPos_inv (Ψ ⟨z, mem_ball_zero_iff.mpr hz⟩).val
    else ⟨C.ψ ((3 / 2 : ℝ) : ℂ), C.hψ_maps (by simp [collarAnnulus]; norm_num)⟩
  have hΦ₀_eq1 : ∀ x ∈ U₀, ‖Φ₀_fun x‖ = 1 ↔ ∃ w ∈ collarAnnulus, ‖w‖ = 3 / 2 ∧ x.val = C.ψ w := by
    intro x hx
    dsimp only [Φ₀_fun]; rw [dite_eq_left (hU₀_mem_Ω x hx), hΨ_eq1 ⟨doubleSheetPos x, hU₀_mem_Ω x hx⟩, mem_doubleFixSet_iff]
    exact ⟨fun ⟨w, hw, hn, heq⟩ ↦ ⟨w, hw, hn, congrArg Subtype.val ((isOpenEmbedding_doubleSheetPos (C := C)).injective heq)⟩,
      fun ⟨w, hw, hn, heq⟩ ↦ ⟨w, hw, hn, congrArg doubleSheetPos (Subtype.ext heq)⟩⟩
  let Φ₀ : Diffeomorph IP IC ↥U₀ ↥(ball (0 : ℂ) (1 + ε₁)) ∞ :=
    { toFun := fun x ↦ ⟨Φ₀_fun x.val, by
        rw [mem_ball_zero_iff]; dsimp only [Φ₀_fun]; rw [dite_eq_left (hU₀_mem_Ω x.val x.2)]
        exact hU₀_symm_lt x.val x.2⟩
      invFun := fun z ↦ ⟨Φ₀_inv z.val, by
        have hz_lt : ‖z.val‖ < 1 + ε₁ := mem_ball_zero_iff.mp z.2
        have hz_e : ‖z.val‖ < Real.exp ε₀ := lt_trans hz_lt h1ε₁
        have hpos_r : doubleSheetPos (Φ₀_inv z.val) = (Ψ ⟨z.val, mem_ball_zero_iff.mpr hz_e⟩).val := by
          dsimp only [Φ₀_inv]; rw [dite_eq_left hz_e]
          exact doubleSheetPos_doubleSheetPos_inv (hε₁_range z.val hz_lt)
        exact ⟨Ψ ⟨z.val, mem_ball_zero_iff.mpr hz_e⟩, ⟨⟨z.val, mem_ball_zero_iff.mpr hz_e⟩, hz_lt, rfl⟩, hpos_r.symm⟩⟩
      left_inv := fun x ↦ Subtype.ext (by
        have hxΩ := hU₀_mem_Ω x.val x.2
        have hxlt := hU₀_symm_lt x.val x.2
        have hx_e : ‖(Ψ.symm ⟨doubleSheetPos x.val, hxΩ⟩).val‖ < Real.exp ε₀ := lt_trans hxlt h1ε₁
        simp only [Φ₀_fun, Φ₀_inv, hxΩ, hx_e, ↓reduceDIte]
        have : (Ψ ⟨(Ψ.symm ⟨doubleSheetPos x.val, hxΩ⟩).val, mem_ball_zero_iff.mpr hx_e⟩).val =
            doubleSheetPos x.val := congrArg Subtype.val (Ψ.apply_symm_apply ⟨doubleSheetPos x.val, hxΩ⟩)
        rw [this, doubleSheetPos_inv_apply])
      right_inv := fun z ↦ Subtype.ext (by
        have hz_lt : ‖z.val‖ < 1 + ε₁ := mem_ball_zero_iff.mp z.2
        have hz_e : ‖z.val‖ < Real.exp ε₀ := lt_trans hz_lt h1ε₁
        have hpos_r : doubleSheetPos (doubleSheetPos_inv (Ψ ⟨z.val, mem_ball_zero_iff.mpr hz_e⟩).val) =
            (Ψ ⟨z.val, mem_ball_zero_iff.mpr hz_e⟩).val :=
          doubleSheetPos_doubleSheetPos_inv (hε₁_range z.val hz_lt)
        have hmem : doubleSheetPos (doubleSheetPos_inv (Ψ ⟨z.val, mem_ball_zero_iff.mpr hz_e⟩).val) ∈ Ω := by
          rw [hpos_r]; exact (Ψ ⟨z.val, mem_ball_zero_iff.mpr hz_e⟩).2
        simp only [Φ₀_inv, Φ₀_fun, hz_e, hmem, ↓reduceDIte]
        have : (⟨doubleSheetPos (doubleSheetPos_inv (Ψ ⟨z.val, mem_ball_zero_iff.mpr hz_e⟩).val), hmem⟩ : ↥Ω) =
            Ψ ⟨z.val, mem_ball_zero_iff.mpr hz_e⟩ := Subtype.ext hpos_r
        rw [this, Ψ.symm_apply_apply])
      contMDiff_toFun := fun x ↦ by
        rw [← ContMDiffAt.subtypeVal_comp_iff ball1Open]
        have hev : (fun y : ↥U₀ ↦ Φ₀_fun y.val) =ᶠ[𝓝 x] fun y ↦ (Ψ.symm ⟨doubleSheetPos y.val, hU₀_mem_Ω y.val y.2⟩).val :=
          Eventually.of_forall fun y ↦ by dsimp only [Φ₀_fun]; rw [dite_eq_left (hU₀_mem_Ω y.val y.2)]
        have harg : ContMDiffAt IP I2 ∞ (fun y : ↥U₀ ↦ (⟨doubleSheetPos y.val, hU₀_mem_Ω y.val y.2⟩ : ↥Ω)) x := by
          rw [← ContMDiffAt.subtypeVal_comp_iff ωOpen]
          exact contMDiff_doubleSheetPos.contMDiffAt.comp x
            ((contMDiff_subtype_val (U := u₀Open)).contMDiffAt)
        have hsm : ContMDiffAt IP IC ∞ (fun y : ↥U₀ ↦ (Ψ.symm ⟨doubleSheetPos y.val, hU₀_mem_Ω y.val y.2⟩).val) x :=
          (contMDiff_subtype_val (U := ballE₀Open)).contMDiffAt.comp x
            (Ψ.symm.contMDiff.contMDiffAt.comp x harg)
        exact hsm.congr_of_eventuallyEq hev
      contMDiff_invFun := fun z ↦ by
        rw [← ContMDiffAt.subtypeVal_comp_iff u₀Open]
        have hz_lt : ‖z.val‖ < 1 + ε₁ := mem_ball_zero_iff.mp z.2
        have hz_e : ‖z.val‖ < Real.exp ε₀ := lt_trans hz_lt h1ε₁
        have hev : (fun w : ↥(ball (0 : ℂ) (1 + ε₁)) ↦ Φ₀_inv w.val) =ᶠ[𝓝 z]
            fun w ↦ doubleSheetPos_inv (Ψ ⟨w.val, mem_ball_zero_iff.mpr (lt_trans (mem_ball_zero_iff.mp w.2) h1ε₁)⟩).val :=
          Eventually.of_forall fun w ↦ by dsimp only [Φ₀_inv]; rw [dite_eq_left (lt_trans (mem_ball_zero_iff.mp w.2) h1ε₁)]
        have harg : ContMDiffAt IC IC ∞
            (fun w : ↥(ball (0 : ℂ) (1 + ε₁)) ↦ (⟨w.val, mem_ball_zero_iff.mpr (lt_trans (mem_ball_zero_iff.mp w.2) h1ε₁)⟩ : ↥(ball (0 : ℂ) (Real.exp ε₀)))) z := by
          rw [← ContMDiffAt.subtypeVal_comp_iff ballE₀Open]
          exact (contMDiff_subtype_val (U := ball1Open)).contMDiffAt
        have hsm_Ψ : ContMDiffAt IC I2 ∞
            (fun w : ↥(ball (0 : ℂ) (1 + ε₁)) ↦ (Ψ ⟨w.val, mem_ball_zero_iff.mpr (lt_trans (mem_ball_zero_iff.mp w.2) h1ε₁)⟩).val) z :=
          (contMDiff_subtype_val (U := ωOpen)).contMDiffAt.comp z (Ψ.contMDiff.contMDiffAt.comp z harg)
        have hsm_inv : ContMDiffAt I2 IP ∞ (doubleSheetPos_inv (C := C))
            (Ψ ⟨z.val, mem_ball_zero_iff.mpr hz_e⟩).val := by
          obtain ⟨y, hy⟩ := hε₁_range z.val hz_lt
          rw [← hy]; exact contMDiffAt_doubleSheetPos_inv y
        exact (hsm_inv.comp z hsm_Ψ).congr_of_eventuallyEq hev }
  have hΦ₀_eq_fun : ∀ x : ↥U₀, (Φ₀ x).val = Φ₀_fun x.val := fun _ ↦ rfl
  -- Helper: smooth embedding `ψ_sub` of `collarAnnulus` into `↥C.U` and its inverse `ψ_inv_sub`.
  let ψ_sub : ℂ → ↥C.U := fun w ↦
    if hw : w ∈ collarAnnulus then ⟨C.ψ w, C.hψ_maps hw⟩
    else ⟨C.ψ ((3 / 2 : ℝ) : ℂ), C.hψ_maps (by simp [collarAnnulus]; norm_num)⟩
  have hψ_sub_sm : ContMDiffOn IC IP ∞ ψ_sub collarAnnulus := fun w hw ↦ by
    have hsm : ContMDiffAt IC IP ∞ C.ψ w := C.hψ_smooth.contMDiffAt (isOpen_collarAnnulus.mem_nhds hw)
    have hev : (fun z : ℂ ↦ (ψ_sub z).val) =ᶠ[𝓝 w] C.ψ := by
      filter_upwards [isOpen_collarAnnulus.mem_nhds hw] with z hz; simp only [ψ_sub, hz, ↓reduceDIte]
    have hsub : ContMDiffAt IC IP ∞ ψ_sub w :=
      (ContMDiffAt.subtypeVal_comp_iff C.uOpen ψ_sub w).mp (hsm.congr_of_eventuallyEq hev)
    exact hsub.contMDiffWithinAt
  have hψ_sub_inv_sm : ∀ w ∈ collarAnnulus, ContMDiffAt IP IC ∞ (fun x : ↥C.U ↦ C.ψ_inv x.val) (ψ_sub w) := by
    intro w hw
    have hmem : (ψ_sub w).val ∈ C.ψ '' collarAnnulus := by
      simp only [ψ_sub, hw, ↓reduceDIte]; exact ⟨w, hw, rfl⟩
    have hopen_im : IsOpen (C.ψ '' collarAnnulus) := by
      have : (Subtype.val '' range (fun z : ↥collarAnnulus ↦ (⟨C.ψ z.val, C.hψ_maps z.2⟩ : ↥C.U))) =
          C.ψ '' collarAnnulus := by
        ext m; simp only [mem_image, mem_range, Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, ⟨z, hz, heq⟩⟩ ↦ ⟨z, hz, congrArg Subtype.val heq⟩,
          fun ⟨z, hz, heq⟩ ↦ ⟨heq ▸ C.hψ_maps hz, z, hz, Subtype.ext heq⟩⟩
      rw [← this]; exact C.hU_open.isOpenMap_subtype_val _ C.hψ_emb.isOpen_range
    exact (C.hψ_inv_smooth.contMDiffAt (hopen_im.mem_nhds hmem)).comp (ψ_sub w)
      (contMDiff_subtype_val (U := C.uOpen)).contMDiffAt
  have hψ_sub_mem_U₀_32 : ∀ w : ℂ, ‖w‖ = 3 / 2 → w ∈ collarAnnulus ∧ ψ_sub w ∈ U₀ := by
    intro w hw
    have hwc : w ∈ collarAnnulus := ⟨by linarith, by linarith⟩
    refine ⟨hwc, ?_⟩
    have hfix : doubleSheetPos (ψ_sub w) ∈ doubleFixSet C := by
      simp only [ψ_sub, hwc, ↓reduceDIte]
      exact (mem_doubleFixSet_iff _).2 ⟨w, hwc, hw, rfl⟩
    have hΩm := hHpos_sub_Ω (doubleFixSet_subset_doubleHpos hfix)
    refine ⟨⟨doubleSheetPos (ψ_sub w), hΩm⟩,
      ⟨Ψ.symm ⟨doubleSheetPos (ψ_sub w), hΩm⟩, ?_, Ψ.apply_symm_apply _⟩, rfl⟩
    show ‖(Ψ.symm ⟨doubleSheetPos (ψ_sub w), hΩm⟩).val‖ < 1 + ε₁
    rw [(hΨ_eq1 ⟨doubleSheetPos (ψ_sub w), hΩm⟩).mpr hfix]; linarith
  -- Open neighborhood of `sphere 0 (3/2)` mapped into `U₀`.
  have hΦ₀_ψ_sm : ∀ w ∈ collarAnnulus, ψ_sub w ∈ U₀ →
      ContDiffAt ℝ ∞ (fun z : ℂ ↦ Φ₀_fun (ψ_sub z)) w := by
    intro w hw hU
    have hcont_ψ : ContinuousAt ψ_sub w := (hψ_sub_sm.contMDiffAt (isOpen_collarAnnulus.mem_nhds hw)).continuousAt
    have hmem_nhds : ∀ᶠ z in 𝓝 w, ψ_sub z ∈ U₀ := hcont_ψ.preimage_mem_nhds (hU₀_open.mem_nhds hU)
    have h1 : ContMDiffAt IC IP ∞ (fun z : ℂ ↦ (⟨if hz : ψ_sub z ∈ U₀ then ψ_sub z else ψ_sub w,
        by split_ifs with hz; exact hz; exact hU⟩ : ↥U₀)) w := by
      rw [← ContMDiffAt.subtypeVal_comp_iff u₀Open]
      exact (hψ_sub_sm.contMDiffAt (isOpen_collarAnnulus.mem_nhds hw)).congr_of_eventuallyEq (by
        filter_upwards [hmem_nhds] with z hz
        simp only [Function.comp_apply, hz, ↓reduceDIte])
    have h2 : ContMDiffAt IP IC ∞ (fun u : ↥U₀ ↦ (Φ₀ u).val) ⟨ψ_sub w, hU⟩ :=
      (contMDiff_subtype_val (U := ball1Open)).contMDiffAt.comp _ Φ₀.contMDiff.contMDiffAt
    have hev : (fun z : ℂ ↦ Φ₀_fun (ψ_sub z)) =ᶠ[𝓝 w]
        fun z ↦ (Φ₀ ⟨if hz : ψ_sub z ∈ U₀ then ψ_sub z else ψ_sub w,
          by split_ifs with hz; exact hz; exact hU⟩).val := by
      filter_upwards [hmem_nhds] with z hz
      rw [hΦ₀_eq_fun]; simp only [hz, ↓reduceDIte]
    have hcomp := h2.comp_of_eq h1 (Subtype.ext (by simp only [hU, ↓reduceDIte]))
    exact (hcomp.congr_of_eventuallyEq hev).contDiffAt
  -- Step 2a: Untwist the circle map `z ↦ Φ₀_fun (ψ_sub ((3 / 2) * z))` via `SmoothCircleDiskExtension`.
  let φ_circ : ℂ → ℂ := fun z ↦ Φ₀_fun (ψ_sub (((3 / 2 : ℝ) : ℂ) * z))
  have hmul32 : ∀ z : ℂ, ‖z‖ = 1 → ‖((3 / 2 : ℝ) : ℂ) * z‖ = 3 / 2 := fun z hz ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num), hz, mul_one]
  have hφ_circ_sm : ∀ z : ℂ, ‖z‖ = 1 → ContDiffAt ℝ ∞ φ_circ z := fun z hz ↦ by
    obtain ⟨hwc, hwU⟩ := hψ_sub_mem_U₀_32 _ (hmul32 z hz)
    have hsm_mul : ContDiffAt ℝ ∞ (fun w : ℂ ↦ ((3 / 2 : ℝ) : ℂ) * w) z :=
      (contDiff_const.mul contDiff_id).contDiffAt
    exact (hΦ₀_ψ_sm _ hwc hwU).comp z hsm_mul
  have hφ_circ_norm : ∀ z : ℂ, ‖z‖ = 1 → ‖φ_circ z‖ = 1 := fun z hz ↦ by
    obtain ⟨hwc, hwU⟩ := hψ_sub_mem_U₀_32 _ (hmul32 z hz)
    refine (hΦ₀_eq1 (ψ_sub (((3 / 2 : ℝ) : ℂ) * z)) hwU).mpr ⟨_, hwc, hmul32 z hz, ?_⟩
    simp only [ψ_sub, hwc, ↓reduceDIte]
  have hφ_circ_inj : InjOn φ_circ (sphere (0 : ℂ) 1) := by
    intro z₁ hz₁ z₂ hz₂ heq
    obtain ⟨hc₁, hU₁⟩ := hψ_sub_mem_U₀_32 _ (hmul32 z₁ (mem_sphere_zero_iff_norm.mp hz₁))
    obtain ⟨hc₂, hU₂⟩ := hψ_sub_mem_U₀_32 _ (hmul32 z₂ (mem_sphere_zero_iff_norm.mp hz₂))
    have hΦ_eq : Φ₀ ⟨ψ_sub (((3 / 2 : ℝ) : ℂ) * z₁), hU₁⟩ = Φ₀ ⟨ψ_sub (((3 / 2 : ℝ) : ℂ) * z₂), hU₂⟩ :=
      Subtype.ext heq
    have hψ_eq : ψ_sub (((3 / 2 : ℝ) : ℂ) * z₁) = ψ_sub (((3 / 2 : ℝ) : ℂ) * z₂) :=
      congrArg Subtype.val (Φ₀.injective hΦ_eq)
    have hval_eq : C.ψ (((3 / 2 : ℝ) : ℂ) * z₁) = C.ψ (((3 / 2 : ℝ) : ℂ) * z₂) := by
      have := congrArg Subtype.val hψ_eq; simpa only [ψ_sub, hc₁, hc₂, ↓reduceDIte] using this
    have hmul_eq : ((3 / 2 : ℝ) : ℂ) * z₁ = ((3 / 2 : ℝ) : ℂ) * z₂ :=
      congrArg Subtype.val (C.hψ_emb.injective
        (a₁ := ⟨_, hc₁⟩) (a₂ := ⟨_, hc₂⟩) (Subtype.ext hval_eq))
    exact mul_left_cancel₀ (by norm_num : ((3 / 2 : ℝ) : ℂ) ≠ 0) hmul_eq
  have hφ_circ_diff_inj : ∀ z : ℂ, ‖z‖ = 1 → fderiv ℝ φ_circ z (Complex.I * z) ≠ 0 := by
    intro z hz h0
    obtain ⟨hwc, hwU⟩ := hψ_sub_mem_U₀_32 _ (hmul32 z hz)
    let g_inv : ℂ → ℂ := fun u ↦ ((2 / 3 : ℝ) : ℂ) * C.ψ_inv (Φ₀_inv u)
    have hg_inv_sm : ContDiffAt ℝ ∞ g_inv (φ_circ z) := by
      have hφ_mem : φ_circ z ∈ ball (0 : ℂ) (1 + ε₁) := by
        rw [mem_ball_zero_iff, hφ_circ_norm z hz]; linarith
      have h1 : ContMDiffAt IC IP ∞ Φ₀_inv (φ_circ z) := by
        have hsub : ContMDiffAt IC IC ∞ (fun u : ℂ ↦ (⟨if hu : u ∈ ball (0 : ℂ) (1 + ε₁) then u else φ_circ z,
            by split_ifs with hu; exact hu; exact hφ_mem⟩ : ↥(ball (0 : ℂ) (1 + ε₁)))) (φ_circ z) := by
          rw [← ContMDiffAt.subtypeVal_comp_iff ball1Open]
          exact contMDiffAt_id.congr_of_eventuallyEq (by
            filter_upwards [isOpen_ball.mem_nhds hφ_mem] with u hu
            simp only [Function.comp_apply, id_eq, hu, ↓reduceDIte])
        have hsm := (Φ₀.symm.contMDiff.contMDiffAt (x := ⟨φ_circ z, hφ_mem⟩))
        have hcomp := (contMDiff_subtype_val (U := u₀Open)).contMDiffAt.comp (φ_circ z)
          (hsm.comp_of_eq hsub (Subtype.ext (by simp only [hφ_mem, ↓reduceDIte])))
        refine hcomp.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_ball.mem_nhds hφ_mem] with u hu
        simp only [Function.comp_apply, hu, ↓reduceDIte]
        rfl
      have hΦinv_eq : Φ₀_inv (φ_circ z) = ψ_sub (((3 / 2 : ℝ) : ℂ) * z) := by
        have := Φ₀.left_inv ⟨ψ_sub (((3 / 2 : ℝ) : ℂ) * z), hwU⟩
        exact congrArg Subtype.val this
      have h2 := hψ_sub_inv_sm _ hwc
      rw [← hΦinv_eq] at h2
      have h3 := (h2.comp (φ_circ z) h1).contDiffAt
      exact (contDiff_const.mul contDiff_id).contDiffAt.comp (φ_circ z) h3
    have hcomp_id : (g_inv ∘ φ_circ) =ᶠ[𝓝 z] id := by
      have hcont_ψ : ContinuousAt (fun w : ℂ ↦ ψ_sub (((3 / 2 : ℝ) : ℂ) * w)) z :=
        (hψ_sub_sm.contMDiffAt (isOpen_collarAnnulus.mem_nhds hwc)).continuousAt.comp
          (continuous_const.mul continuous_id).continuousAt
      filter_upwards [(isOpen_collarAnnulus.preimage (continuous_const.mul continuous_id)).mem_nhds hwc,
        hcont_ψ.eventually (hU₀_open.mem_nhds hwU)] with w hwc' hwU'
      have hwc'' : ((3 / 2 : ℝ) : ℂ) * w ∈ collarAnnulus := hwc'
      dsimp only [Function.comp_apply, g_inv, φ_circ, id_eq]
      have h1 : Φ₀_inv (Φ₀_fun (ψ_sub (((3 / 2 : ℝ) : ℂ) * w))) = ψ_sub (((3 / 2 : ℝ) : ℂ) * w) :=
        congrArg Subtype.val (Φ₀.left_inv ⟨ψ_sub (((3 / 2 : ℝ) : ℂ) * w), hwU'⟩)
      rw [h1]; simp only [ψ_sub, hwc'', ↓reduceDIte, C.hψ_left _ hwc'']; push_cast; ring
    have hd_comp := congrFun (congrArg DFunLike.coe
      ((Filter.EventuallyEq.fderiv_eq hcomp_id).symm.trans
        (fderiv_comp z (hg_inv_sm.differentiableAt (by simp)) ((hφ_circ_sm z hz).differentiableAt (by simp)))))
      (Complex.I * z)
    rw [fderiv_id, ContinuousLinearMap.comp_apply, h0, map_zero] at hd_comp
    have hIz : Complex.I * z ≠ 0 := mul_ne_zero Complex.I_ne_zero (norm_pos_iff.mp (by rw [hz]; exact one_pos))
    exact hIz (by simpa using hd_comp)
  obtain ⟨rev, θ_lift, hθ_sm, hθ_per, hθ_pos, hθ_eq⟩ :=
    exists_smooth_lift_of_circle_map hφ_circ_sm hφ_circ_norm hφ_circ_inj hφ_circ_diff_inj
  obtain ⟨H_twist, hH_norm, _, hH_outer⟩ :=
    exists_smooth_circle_lift_diffeomorph_complex (r₁ := 1 / 4) (r₂ := 1 / 2)
      (by norm_num) (by norm_num) hθ_sm hθ_per hθ_pos
  let restrictBallLocal : ∀ (H : Diffeomorph IC IC ℂ ℂ ∞) (_ : ∀ z : ℂ, ‖H z‖ = ‖z‖),
      Diffeomorph IC IC ↥(ball (0 : ℂ) (1 + ε₁)) ↥(ball (0 : ℂ) (1 + ε₁)) ∞ := fun H hnorm ↦
    { toFun := fun z ↦ ⟨H z.val, by rw [mem_ball_zero_iff, hnorm]; exact mem_ball_zero_iff.mp z.2⟩
      invFun := fun z ↦ ⟨H.symm z.val, by
        rw [mem_ball_zero_iff]; have h := hnorm (H.symm z.val); rw [H.apply_symm_apply] at h
        rw [← h]; exact mem_ball_zero_iff.mp z.2⟩
      left_inv := fun z ↦ Subtype.ext (H.symm_apply_apply z.val)
      right_inv := fun z ↦ Subtype.ext (H.apply_symm_apply z.val)
      contMDiff_toFun := fun z ↦
        (ContMDiffAt.subtypeVal_comp_iff ball1Open _ z).mp
          (H.contMDiff.contMDiffAt.comp z (contMDiff_subtype_val (U := ball1Open)).contMDiffAt)
      contMDiff_invFun := fun z ↦
        (ContMDiffAt.subtypeVal_comp_iff ball1Open _ z).mp
          (H.symm.contMDiff.contMDiffAt.comp z (contMDiff_subtype_val (U := ball1Open)).contMDiffAt) }
  let H_ball := restrictBallLocal H_twist hH_norm
  let conjD : Diffeomorph IC IC ℂ ℂ ∞ :=
    if rev then
      { toEquiv := Complex.conjCLE.toEquiv
        contMDiff_toFun := Complex.conjCLE.contDiff.contMDiff
        contMDiff_invFun := Complex.conjCLE.symm.contDiff.contMDiff }
    else Diffeomorph.refl IC ℂ ∞
  have hconj_norm : ∀ z : ℂ, ‖conjD z‖ = ‖z‖ := fun z ↦ by
    dsimp only [conjD]
    cases rev
    · simp
    · change ‖Complex.conjCLE z‖ = ‖z‖; exact Complex.norm_conj z
  let conj_ball := restrictBallLocal conjD hconj_norm
  let Φ₁ : Diffeomorph IP IC ↥U₀ ↥(ball (0 : ℂ) (1 + ε₁)) ∞ :=
    (Φ₀.trans conj_ball).trans H_ball.symm
  let Φ₁_fun : ↥C.U → ℂ := fun x ↦ H_twist.symm (conjD (Φ₀_fun x))
  have hΦ₁_eq_fun : ∀ x : ↥U₀, (Φ₁ x).val = Φ₁_fun x.val := fun _ ↦ rfl
  have hΦ₁_norm : ∀ x : ↥U₀, ‖(Φ₁ x).val‖ = ‖(Φ₀ x).val‖ := fun x ↦ by
    have h1 := hH_norm (H_twist.symm (conjD (Φ₀ x).val))
    rw [H_twist.apply_symm_apply, hconj_norm] at h1
    exact h1.symm
  have hΦ₁_circle : ∀ w : ℂ, ‖w‖ = 3 / 2 →
      Φ₁_fun (ψ_sub w) = ((2 / 3 : ℝ) : ℂ) * w := by
    intro w hw
    have hz_norm : ‖((2 / 3 : ℝ) : ℂ) * w‖ = 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num), hw]; norm_num
    set z : ℂ := ((2 / 3 : ℝ) : ℂ) * w
    have hw_eq : w = ((3 / 2 : ℝ) : ℂ) * z := by dsimp only [z]; push_cast; ring
    set t : ℝ := Complex.arg z
    have hz_exp : z = ((1 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
      have := Complex.norm_mul_exp_arg_mul_I z; rw [hz_norm] at this; simpa [t] using this.symm
    have hconj_val : conjD (Φ₀_fun (ψ_sub w)) = Complex.exp ((θ_lift t : ℂ) * Complex.I) := by
      have harg_eq : z = Complex.exp ((t : ℂ) * Complex.I) := by simpa using hz_exp
      rw [hw_eq, show Φ₀_fun (ψ_sub (((3 / 2 : ℝ) : ℂ) * z)) = φ_circ z from rfl, harg_eq, hθ_eq t]
      dsimp only [conjD]; cases rev <;> rfl
    have hH_val : H_twist z = Complex.exp ((θ_lift t : ℂ) * Complex.I) := by
      rw [hz_exp]; simpa using hH_outer 1 t (by norm_num)
    dsimp only [Φ₁_fun]; rw [hconj_val, ← hH_val, H_twist.symm_apply_apply]
  -- Step 2b: Choose `ρ₁ ∈ (3/2, 2)` and `ε₂ ∈ (0, ε₁)` for angular alignment `B` on `[1, 1 + ε₂]`.
  let Φ₁_inv : ℂ → ↥C.U := fun z ↦ Φ₀_inv (conjD.symm (H_twist z))
  have hΦ₁_inv_eq : ∀ z : ↥(ball (0 : ℂ) (1 + ε₁)), (Φ₁.symm z).val = Φ₁_inv z.val := fun _ ↦ rfl
  let g_inv_fn : ℂ → ℂ := fun z ↦ C.ψ_inv (Φ₁_inv z).val
  have hg_inv_circle : ∀ z : ℂ, ‖z‖ = 1 → g_inv_fn z = ((3 / 2 : ℝ) : ℂ) * z := by
    intro z hz
    have hwc : ((3 / 2 : ℝ) : ℂ) * z ∈ collarAnnulus := by
      simp [collarAnnulus, hz]; norm_num
    obtain ⟨_, hwU⟩ := hψ_sub_mem_U₀_32 _ (hmul32 z hz)
    have h1 : Φ₁_fun (ψ_sub (((3 / 2 : ℝ) : ℂ) * z)) = z := by
      rw [hΦ₁_circle _ (hmul32 z hz)]; push_cast; ring
    have hzm : z ∈ ball (0 : ℂ) (1 + ε₁) := by rw [mem_ball_zero_iff, hz]; linarith
    have h2 : Φ₁_inv z = ψ_sub (((3 / 2 : ℝ) : ℂ) * z) := by
      have hli := Φ₁.left_inv ⟨ψ_sub (((3 / 2 : ℝ) : ℂ) * z), hwU⟩
      have hsub : Φ₁ ⟨ψ_sub (((3 / 2 : ℝ) : ℂ) * z), hwU⟩ = ⟨z, hzm⟩ := Subtype.ext (by
        rw [hΦ₁_eq_fun]; exact h1)
      have := congrArg Φ₁.symm hsub
      rw [Φ₁.symm_apply_apply] at this
      exact congrArg Subtype.val this.symm
    dsimp only [g_inv_fn]; rw [h2]; simp only [ψ_sub, hwc, ↓reduceDIte, C.hψ_left _ hwc]
  let γ_ang : ℂ → ℝ := fun z ↦ (Complex.log (g_inv_fn z / z)).im
  have hγ_circle : ∀ z : ℂ, ‖z‖ = 1 → γ_ang z = 0 := fun z hz ↦ by
    have hzn : z ≠ 0 := norm_pos_iff.mp (by rw [hz]; exact one_pos)
    dsimp only [γ_ang]; rw [hg_inv_circle z hz, mul_div_cancel_right₀ _ hzn]
    rw [Complex.log_im, Complex.arg_ofReal_of_nonneg (by norm_num)]
  have hγ_sm_circle : ∀ z : ℂ, ‖z‖ = 1 → ContDiffAt ℝ ∞ γ_ang z := by
    intro z hz
    have hzm : z ∈ ball (0 : ℂ) (1 + ε₁) := by rw [mem_ball_zero_iff, hz]; linarith
    have hwc : ((3 / 2 : ℝ) : ℂ) * z ∈ collarAnnulus := by
      simp [collarAnnulus, hz]; norm_num
    obtain ⟨_, hwU⟩ := hψ_sub_mem_U₀_32 _ (hmul32 z hz)
    have h1 : Φ₁_inv z = ψ_sub (((3 / 2 : ℝ) : ℂ) * z) := by
      have hsub : Φ₁ ⟨ψ_sub (((3 / 2 : ℝ) : ℂ) * z), hwU⟩ = ⟨z, hzm⟩ :=
        Subtype.ext (by rw [hΦ₁_eq_fun, hΦ₁_circle _ (hmul32 z hz)]; push_cast; ring)
      have := congrArg Φ₁.symm hsub
      rw [Φ₁.symm_apply_apply] at this
      exact congrArg Subtype.val this.symm
    have hginv_sm : ContDiffAt ℝ ∞ g_inv_fn z := by
      have hsm_inv : ContMDiffAt IC IP ∞ Φ₁_inv z := by
        have hsub : ContMDiffAt IC IC ∞ (fun u : ℂ ↦ (⟨if hu : u ∈ ball (0 : ℂ) (1 + ε₁) then u else z,
            by split_ifs with hu; exact hu; exact hzm⟩ : ↥(ball (0 : ℂ) (1 + ε₁)))) z := by
          rw [← ContMDiffAt.subtypeVal_comp_iff ball1Open]
          exact contMDiffAt_id.congr_of_eventuallyEq (by
            filter_upwards [isOpen_ball.mem_nhds hzm] with u hu
            dsimp only [Function.comp_apply, id_eq]; simp only [hu, ↓reduceDIte])
        have hcomp := (contMDiff_subtype_val (U := u₀Open)).contMDiffAt.comp z
          ((Φ₁.symm.contMDiff.contMDiffAt (x := ⟨z, hzm⟩)).comp_of_eq hsub (Subtype.ext (by simp only [hzm, ↓reduceDIte])))
        exact hcomp.congr_of_eventuallyEq (by
          filter_upwards [isOpen_ball.mem_nhds hzm] with u hu
          simp only [Function.comp_apply, hu, ↓reduceDIte]; rfl)
      have h2 := hψ_sub_inv_sm _ hwc; rw [← h1] at h2
      exact (h2.comp z hsm_inv).contDiffAt
    have hzn : z ≠ 0 := norm_pos_iff.mp (by rw [hz]; exact one_pos)
    have hquot_sm : ContDiffAt ℝ ∞ (fun u : ℂ ↦ g_inv_fn u / u) z := by
      have hinv_sm : ContDiffAt ℝ ∞ (fun u : ℂ ↦ u⁻¹) z :=
        ((contDiffAt_id.inv hzn : ContDiffAt ℂ ∞ (fun u : ℂ ↦ u⁻¹) z).restrict_scalars ℝ)
      simpa only [div_eq_mul_inv] using hginv_sm.mul hinv_sm
    have hq_val : g_inv_fn z / z = ((3 / 2 : ℝ) : ℂ) := by
      rw [hg_inv_circle z hz, mul_div_cancel_right₀ _ hzn]
    have hlog_sm : ContDiffAt ℝ ∞ (fun u : ℂ ↦ Complex.log (g_inv_fn u / u)) z :=
      ((Complex.contDiffAt_log (by rw [hq_val]; exact Or.inl (by norm_num))).restrict_scalars ℝ).comp z hquot_sm
    exact Complex.imCLM.contDiff.contDiffAt.comp z hlog_sm
  have hdθ_γ_zero : ∀ z : ℂ, ‖z‖ = 1 → fderiv ℝ γ_ang z (Complex.I * z) = 0 := by
    intro z hz
    have hconst : (γ_ang ∘ fun t : ℝ ↦ z * Complex.exp ((t : ℂ) * Complex.I)) = fun _ ↦ 0 :=
      funext fun t ↦ hγ_circle _ (by rw [norm_mul, hz, Complex.norm_exp_ofReal_mul_I, one_mul])
    have hd_e : HasDerivAt (fun t : ℝ ↦ z * Complex.exp ((t : ℂ) * Complex.I)) (Complex.I * z) 0 := by
      have h := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp).const_mul z
      simpa [mul_comm, mul_left_comm] using h
    have hfd_γ : HasFDerivAt γ_ang (fderiv ℝ γ_ang z) (z * Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) := by
      simpa using ((hγ_sm_circle z hz).differentiableAt (by simp)).hasFDerivAt
    have hd_c := hfd_γ.comp_hasDerivAt 0 hd_e
    rw [hconst] at hd_c
    exact (hd_c.unique (hasDerivAt_const 0 0))
  -- Choose `ε₂ ∈ (0, ε₁)` so on `1 ≤ ‖z‖ ≤ 1 + ε₂`: `Φ₁_inv z ∈ C.ψ '' {3/2 ≤ ‖w‖ ≤ 7/4}`,
  -- `(g_inv_fn z / z).re > 0`, `γ_ang` is smooth, and `|fderiv ℝ γ_ang z (I * z)| ≤ 1 / 2`.
  have hε₂_ex : ∃ ε₂ : ℝ, 0 < ε₂ ∧ ε₂ < ε₁ ∧
      ∀ z : ℂ, 1 ≤ ‖z‖ → ‖z‖ ≤ 1 + ε₂ →
        (∃ w ∈ collarAnnulus, 3 / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 7 / 4 ∧ (Φ₁_inv z).val = C.ψ w) ∧
        0 < (g_inv_fn z / z).re ∧
        ContDiffAt ℝ ∞ γ_ang z ∧
        |fderiv ℝ γ_ang z (Complex.I * z)| ≤ 1 / 2 := by
    let G_open_dom : Set ℂ := {z : ℂ |
      ‖z‖ < 1 + ε₁ ∧
      (Φ₁_inv z).val ∈ C.ψ '' {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < 7 / 4} ∧
      0 < (g_inv_fn z / z).re}
    have hγ_sm_of_dom : ∀ z ∈ G_open_dom, ContDiffAt ℝ ∞ γ_ang z := by
      rintro z ⟨hz_lt, ⟨w, hw, heq_w⟩, hz_re⟩
      have hzm : z ∈ ball (0 : ℂ) (1 + ε₁) := mem_ball_zero_iff.mpr hz_lt
      have hwc : w ∈ collarAnnulus := ⟨hw.1, by linarith [hw.2]⟩
      have hsm_Φ1inv : ContMDiffAt IC IP ∞ Φ₁_inv z := by
        have hsub : ContMDiffAt IC IC ∞ (fun u : ℂ ↦ (⟨if hu : u ∈ ball (0 : ℂ) (1 + ε₁) then u else z,
            by split_ifs with hu; exact hu; exact hzm⟩ : ↥(ball (0 : ℂ) (1 + ε₁)))) z := by
          rw [← ContMDiffAt.subtypeVal_comp_iff ball1Open]
          exact contMDiffAt_id.congr_of_eventuallyEq (by
            filter_upwards [isOpen_ball.mem_nhds hzm] with u hu
            dsimp only [Function.comp_apply, id_eq]; simp only [hu, ↓reduceDIte])
        have hcomp := (contMDiff_subtype_val (U := u₀Open)).contMDiffAt.comp z
          ((Φ₁.symm.contMDiff.contMDiffAt (x := ⟨z, hzm⟩)).comp_of_eq hsub (Subtype.ext (by simp only [hzm, ↓reduceDIte])))
        exact hcomp.congr_of_eventuallyEq (by
          filter_upwards [isOpen_ball.mem_nhds hzm] with u hu
          simp only [Function.comp_apply, hu, ↓reduceDIte]; rfl)
      have hψi_sm : ContMDiffAt IP IC ∞ (fun x : ↥C.U ↦ C.ψ_inv x.val) (Φ₁_inv z) := by
        have := hψ_sub_inv_sm w hwc
        have heq : ψ_sub w = Φ₁_inv z := Subtype.ext (by simp only [ψ_sub, hwc, ↓reduceDIte]; exact heq_w)
        exact heq ▸ this
      have hginv_sm : ContDiffAt ℝ ∞ g_inv_fn z := (hψi_sm.comp z hsm_Φ1inv).contDiffAt
      have hzn : z ≠ 0 := fun h0 ↦ by subst h0; simp at hz_re
      have hquot_sm : ContDiffAt ℝ ∞ (fun u : ℂ ↦ g_inv_fn u / u) z := by
        have hinv_sm : ContDiffAt ℝ ∞ (fun u : ℂ ↦ u⁻¹) z :=
          ((contDiffAt_id.inv hzn : ContDiffAt ℂ ∞ (fun u : ℂ ↦ u⁻¹) z).restrict_scalars ℝ)
        simpa only [div_eq_mul_inv] using hginv_sm.mul hinv_sm
      have hlog_sm : ContDiffAt ℝ ∞ (fun u : ℂ ↦ Complex.log (g_inv_fn u / u)) z :=
        ContDiffAt.comp (f := fun u : ℂ ↦ g_inv_fn u / u) (g := Complex.log) z
          ((Complex.contDiffAt_log (Or.inl hz_re)).restrict_scalars ℝ) hquot_sm
      exact Complex.imCLM.contDiff.contDiffAt.comp z hlog_sm
    let G_good : Set ℂ := {z : ℂ |
      z ∈ G_open_dom ∧
      |fderiv ℝ γ_ang z (Complex.I * z)| < 1 / 2}
    have hG_open : IsOpen G_good := by
      rw [isOpen_iff_mem_nhds]
      rintro z ⟨⟨hz_lt, hz_im, hz_re⟩, hz_der⟩
      have hz_sm : ContDiffAt ℝ ∞ γ_ang z := hγ_sm_of_dom z ⟨hz_lt, hz_im, hz_re⟩
      have hopen_im : IsOpen (C.ψ '' {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < 7 / 4}) := by
        let A' : Set ↥collarAnnulus := {w | ‖w.val‖ < 7 / 4}
        have hA'_open : IsOpen A' := isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
        have heq : Subtype.val '' ((fun w : ↥collarAnnulus ↦ (⟨C.ψ w.val, C.hψ_maps w.2⟩ : ↥C.U)) '' A') =
            C.ψ '' {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < 7 / 4} := by
          ext m; constructor
          · rintro ⟨_, ⟨⟨w, hw⟩, hlt, rfl⟩, rfl⟩
            exact ⟨w, ⟨hw.1, hlt⟩, rfl⟩
          · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
            have hwc : w ∈ collarAnnulus := ⟨h1, by linarith⟩
            exact ⟨⟨C.ψ w, C.hψ_maps hwc⟩, ⟨⟨w, hwc⟩, h2, rfl⟩, rfl⟩
        rw [← heq]; exact C.hU_open.isOpenMap_subtype_val _ (C.hψ_emb.isOpenMap _ hA'_open)
      have hsm_Φ1inv : ContMDiffAt IC IP ∞ Φ₁_inv z := by
        have hzm : z ∈ ball (0 : ℂ) (1 + ε₁) := mem_ball_zero_iff.mpr hz_lt
        have hsub : ContMDiffAt IC IC ∞ (fun u : ℂ ↦ (⟨if hu : u ∈ ball (0 : ℂ) (1 + ε₁) then u else z,
            by split_ifs with hu; exact hu; exact hzm⟩ : ↥(ball (0 : ℂ) (1 + ε₁)))) z := by
          rw [← ContMDiffAt.subtypeVal_comp_iff ball1Open]
          exact contMDiffAt_id.congr_of_eventuallyEq (by
            filter_upwards [isOpen_ball.mem_nhds hzm] with u hu
            dsimp only [Function.comp_apply, id_eq]; simp only [hu, ↓reduceDIte])
        have hcomp := (contMDiff_subtype_val (U := u₀Open)).contMDiffAt.comp z
          ((Φ₁.symm.contMDiff.contMDiffAt (x := ⟨z, hzm⟩)).comp_of_eq hsub (Subtype.ext (by simp only [hzm, ↓reduceDIte])))
        exact hcomp.congr_of_eventuallyEq (by
          filter_upwards [isOpen_ball.mem_nhds hzm] with u hu
          simp only [Function.comp_apply, hu, ↓reduceDIte]; rfl)
      have hcont_inv : ContinuousAt (fun u : ℂ ↦ (Φ₁_inv u).val) z :=
        ((contMDiff_subtype_val (U := C.uOpen)).contMDiffAt.comp z hsm_Φ1inv).continuousAt
      have hcont_re : ContinuousAt (fun u : ℂ ↦ (g_inv_fn u / u).re) z := by
        obtain ⟨w, hw, heq_w⟩ := hz_im
        have hwc : w ∈ collarAnnulus := ⟨hw.1, by linarith [hw.2]⟩
        have hcont_ψi : ContinuousAt (fun x : ↥C.U ↦ C.ψ_inv x.val) (Φ₁_inv z) := by
          have := hψ_sub_inv_sm w hwc
          have heq : ψ_sub w = Φ₁_inv z := Subtype.ext (by simp only [ψ_sub, hwc, ↓reduceDIte]; exact heq_w)
          exact (heq ▸ this).continuousAt
        have hzn : z ≠ 0 := fun h0 ↦ by subst h0; simp at hz_re
        have hcont_g : ContinuousAt g_inv_fn z := hcont_ψi.comp hsm_Φ1inv.continuousAt
        exact Complex.continuous_re.continuousAt.comp (hcont_g.div continuousAt_id hzn)
      have hcont_der : ContinuousAt (fun u : ℂ ↦ |fderiv ℝ γ_ang u (Complex.I * u)|) z :=
        continuous_abs.continuousAt.comp
          (((hz_sm.fderiv_right (m := 1) (by simp)).continuousAt).clm_apply
            (continuous_const.mul continuous_id).continuousAt)
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz_lt),
        hcont_inv.eventually (hopen_im.mem_nhds hz_im),
        hcont_re.eventually (isOpen_Ioi.mem_nhds hz_re),
        hcont_der.eventually (isOpen_Iio.mem_nhds hz_der)] with u hu1 hu2 hu3 hu5
      exact ⟨⟨mem_ball_zero_iff.mp hu1, hu2, hu3⟩, hu5⟩
    have hsph_G : sphere (0 : ℂ) 1 ⊆ G_good := fun z hz ↦ by
      have hzn : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
      have hwc : ((3 / 2 : ℝ) : ℂ) * z ∈ collarAnnulus := by
        simp [collarAnnulus, hzn]; norm_num
      obtain ⟨_, hwU⟩ := hψ_sub_mem_U₀_32 _ (hmul32 z hzn)
      have hzm : z ∈ ball (0 : ℂ) (1 + ε₁) := by rw [mem_ball_zero_iff, hzn]; linarith
      have hinv_eq : (Φ₁_inv z).val = C.ψ (((3 / 2 : ℝ) : ℂ) * z) := by
        have hsub : Φ₁ ⟨ψ_sub (((3 / 2 : ℝ) : ℂ) * z), hwU⟩ = ⟨z, hzm⟩ :=
          Subtype.ext (by rw [hΦ₁_eq_fun, hΦ₁_circle _ (hmul32 z hzn)]; push_cast; ring)
        have h1 := congrArg Φ₁.symm hsub
        rw [Φ₁.symm_apply_apply] at h1
        have h2 := congrArg (fun p : ↥U₀ ↦ p.val.val) h1.symm
        rw [hΦ₁_inv_eq ⟨z, hzm⟩] at h2
        simpa only [ψ_sub, hwc, ↓reduceDIte] using h2
      refine ⟨⟨by linarith, ⟨_, ⟨by rw [hmul32 z hzn]; norm_num, by rw [hmul32 z hzn]; norm_num⟩, hinv_eq.symm⟩,
        by rw [hg_inv_circle z hzn, mul_div_cancel_right₀ _ (norm_pos_iff.mp (by rw [hzn]; exact one_pos))]; norm_num⟩,
        by rw [hdθ_γ_zero z hzn]; norm_num⟩
    obtain ⟨δ, hδ_pos, hthick⟩ := (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open hG_open hsph_G
    refine ⟨min (δ / 2) (ε₁ / 2), lt_min (by positivity) (by positivity),
      lt_of_le_of_lt (min_le_right _ _) (by linarith), fun z hz1 hz2 ↦ ?_⟩
    have hmem_t : z ∈ Metric.thickening δ (sphere (0 : ℂ) 1) := by
      rw [Metric.mem_thickening_iff]
      refine ⟨(1 / ‖z‖ : ℝ) • z, ?_, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ (by linarith)]
      · rw [dist_eq_norm, show z - (1 / ‖z‖ : ℝ) • z = ((‖z‖ - 1) / ‖z‖ : ℝ) • z by
          rw [Complex.real_smul, Complex.real_smul]; push_cast
          have hzn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (by linarith : ‖z‖ ≠ 0)
          field_simp [hzn],
          norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (by linarith)]
        linarith [min_le_left (δ / 2) (ε₁ / 2)]
    obtain ⟨⟨h1, ⟨w, hw, hweq⟩, h3⟩, h5⟩ := hthick hmem_t
    have h4 : ContDiffAt ℝ ∞ γ_ang z := hγ_sm_of_dom z ⟨h1, ⟨w, hw, hweq⟩, h3⟩
    have hwc : w ∈ collarAnnulus := ⟨hw.1, by linarith [hw.2]⟩
    have hw_ge : 3 / 2 ≤ ‖w‖ := by
      by_contra hlt; push Not at hlt
      have hsig : C.ψ w ∈ C.SigmaBar :=
        (show C.ψ w ∈ C.SigmaBar ∩ C.ψ '' collarAnnulus by
          rw [C.hψ_inter]; exact ⟨w, ⟨hw.1, hlt.le⟩, rfl⟩).1
      have hhp : doubleSheetPos (Φ₁_inv z) ∈ doubleHpos C :=
        ⟨Φ₁_inv z, by change (Φ₁_inv z).val ∈ C.SigmaBar; rw [← hweq]; exact hsig, rfl⟩
      have hnf : doubleSheetPos (Φ₁_inv z) ∉ doubleFixSet C := by
        intro hf; obtain ⟨w', hw', hn', heq'⟩ := (mem_doubleFixSet_iff _).1 hf
        have hww' : C.ψ w' = C.ψ w := (congrArg Subtype.val ((isOpenEmbedding_doubleSheetPos (C := C)).injective heq')).symm.trans hweq.symm
        have heq_w' : w' = w := congrArg Subtype.val (C.hψ_emb.injective (a₁ := ⟨w', hw'⟩) (a₂ := ⟨w, hwc⟩) (Subtype.ext hww'))
        have : ‖w'‖ = ‖w‖ := congrArg norm heq_w'
        linarith
      have hnorm_lt : ‖z‖ < 1 := by
        have hzm : z ∈ ball (0 : ℂ) (1 + ε₁) := mem_ball_zero_iff.mpr h1
        have heq_n := hΦ₁_norm (Φ₁.symm ⟨z, hzm⟩)
        rw [Φ₁.apply_symm_apply] at heq_n
        have hlt1 := (hΨ_lt1 ⟨doubleSheetPos (Φ₁_inv z), hHpos_sub_Ω hhp⟩).mpr ⟨hhp, hnf⟩
        have hΦ0_val : (Φ₀ (Φ₁.symm ⟨z, hzm⟩)).val = (Ψ.symm ⟨doubleSheetPos (Φ₁_inv z), hHpos_sub_Ω hhp⟩).val := by
          dsimp only [Φ₀, Φ₀_fun]; exact dite_eq_left (hHpos_sub_Ω hhp)
        rw [heq_n, hΦ0_val]; exact hlt1
      linarith
    exact ⟨⟨w, hwc, hw_ge, hw.2.le, hweq.symm⟩, h3, h4, h5.le⟩
  obtain ⟨ε₂, hε₂_pos, hε₂_lt, hε₂_prop⟩ := hε₂_ex
  -- Step 2b': Choose `r_b ∈ (3/2, 7/4)` so `3/2 ≤ ‖w‖ ≤ r_b` has `‖Φ₁_fun (ψ_sub w)‖ < 1 + ε₂`
  -- AND strictly positive radial derivative `0 < fderiv ℝ (fun w ↦ ‖Φ₁_fun (ψ_sub w)‖) w (w / ‖w‖)`.
  let f_rad : ℂ → ℝ := fun w ↦ ‖Φ₁_fun (ψ_sub w)‖
  have hfrad_sm_32 : ∀ w : ℂ, ‖w‖ = 3 / 2 → ContDiffAt ℝ ∞ f_rad w := fun w hw ↦ by
    obtain ⟨hwc, hwU⟩ := hψ_sub_mem_U₀_32 w hw
    have hsm_Φ1 : ContDiffAt ℝ ∞ (fun z : ℂ ↦ Φ₁_fun (ψ_sub z)) w :=
      (H_twist.symm.contMDiff.contMDiffAt.comp _ (conjD.contMDiff.contMDiffAt.comp _
        (hΦ₀_ψ_sm w hwc hwU).contMDiffAt)).contDiffAt
    have hnz : Φ₁_fun (ψ_sub w) ≠ 0 := by
      rw [hΦ₁_circle w hw]; exact mul_ne_zero (by norm_num) (norm_pos_iff.mp (by rw [hw]; norm_num))
    exact (contDiffAt_norm ℝ hnz).comp w hsm_Φ1
  have hfrad_32 : ∀ w : ℂ, ‖w‖ = 3 / 2 → f_rad w = 1 := fun w hw ↦ by
    dsimp only [f_rad]; rw [hΦ₁_circle w hw, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num), hw]; norm_num
  have hfrad_pos_der : ∀ w : ℂ, ‖w‖ = 3 / 2 → 0 < fderiv ℝ f_rad w (((1 / ‖w‖ : ℝ) : ℂ) * w) := by
    intro w hw
    obtain ⟨hwc, hwU⟩ := hψ_sub_mem_U₀_32 w hw
    have hge_nonneg : 0 ≤ fderiv ℝ f_rad w (((1 / ‖w‖ : ℝ) : ℂ) * w) := by
      have hev_ge : ∀ᶠ t : ℝ in 𝓝[>] 0, 1 ≤ f_rad (w + ((t / ‖w‖ : ℝ) : ℂ) * w) := by
        have hlin_c : Continuous (fun t : ℝ ↦ w + ((t / ‖w‖ : ℝ) : ℂ) * w) :=
          continuous_const.add ((Complex.continuous_ofReal.comp (continuous_id.div_const ‖w‖)).mul continuous_const)
        have hcont_ψ : ContinuousAt ψ_sub w := (hψ_sub_sm.contMDiffAt (isOpen_collarAnnulus.mem_nhds hwc)).continuousAt
        have hev_c : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), w + ((t / ‖w‖ : ℝ) : ℂ) * w ∈ collarAnnulus := by
          have h0_mem : w + (((0 : ℝ) / ‖w‖ : ℝ) : ℂ) * w ∈ collarAnnulus := by simpa using hwc
          exact hlin_c.continuousAt.eventually (isOpen_collarAnnulus.mem_nhds h0_mem)
        have hev_U : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ψ_sub (w + ((t / ‖w‖ : ℝ) : ℂ) * w) ∈ U₀ := by
          have h1 : ContinuousAt (fun t : ℝ ↦ ψ_sub (w + ((t / ‖w‖ : ℝ) : ℂ) * w)) 0 :=
            hcont_ψ.comp_of_eq hlin_c.continuousAt (by simp)
          exact h1.eventually (hU₀_open.mem_nhds (by simpa using hwU))
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev_c, nhdsWithin_le_nhds hev_U,
          nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) < 3 / 4))] with t ht hwc' hU' ht_lt
        have ht_pos : 0 < t := ht
        set w' := w + ((t / ‖w‖ : ℝ) : ℂ) * w
        have hwn' : ‖w'‖ = 3 / 2 + t := by
          have : w' = ((1 + t / ‖w‖ : ℝ) : ℂ) * w := by dsimp [w']; push_cast; ring
          rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hw]
          field_simp [(by rw [hw]; norm_num : (‖w‖ : ℝ) ≠ 0)]
        have hwr := collarReflect_mapsTo hwc'
        have hnr : ‖collarReflect w'‖ < 3 / 2 := by
          rw [norm_collarReflect, div_lt_iff₀ (by linarith)]; linarith
        have hsig_r : C.ψ (collarReflect w') ∈ C.SigmaBar :=
          (show C.ψ (collarReflect w') ∈ C.SigmaBar ∩ C.ψ '' collarAnnulus by
            rw [C.hψ_inter]; exact ⟨collarReflect w', ⟨hwr.1, hnr.le⟩, rfl⟩).1
        have hswap_eq : doubleSheetPos (ψ_sub w') =
            DoubleE2.swap (doubleSheetPos ⟨C.ψ (collarReflect w'), C.hψ_maps hwr⟩) := by
          rw [swap_doubleSheetPos]; simp only [ψ_sub, hwc', ↓reduceDIte]
          exact DoubleE2.ext (C.doubleι_collarReflect false hwc')
        have hhn : doubleSheetPos (ψ_sub w') ∈ doubleHneg C := ⟨_, ⟨_, hsig_r, rfl⟩, hswap_eq.symm⟩
        have hnf : doubleSheetPos (ψ_sub w') ∉ doubleFixSet C := fun hf ↦ by
          obtain ⟨u, hu, hun, heq⟩ := (mem_doubleFixSet_iff _).1 hf
          simp only [ψ_sub, hwc', ↓reduceDIte] at heq
          have heq_uw : u = w' := congrArg Subtype.val (C.hψ_emb.injective (a₁ := ⟨u, hu⟩) (a₂ := ⟨w', hwc'⟩)
            (Subtype.ext (congrArg Subtype.val ((isOpenEmbedding_doubleSheetPos (C := C)).injective heq.symm))))
          have : ‖u‖ = ‖w'‖ := congrArg norm heq_uw
          linarith
        have hne_p : doubleSheetPos (ψ_sub w') ≠ S.xPos := fun h ↦
          hnf ((doubleHpos_inter_doubleHneg (C := C)) ▸ ⟨h ▸ (xPos_mem_doubleHpos_diff_fix S).1, hhn⟩)
        have hne_n : doubleSheetPos (ψ_sub w') ≠ S.xNeg := fun h ↦ hxNeg_not_Ω (h ▸ hU₀_mem_Ω _ hU')
        have h1 := hΦ₁_norm ⟨ψ_sub w', hU'⟩
        have h2 := hΨ_norm ⟨doubleSheetPos (ψ_sub w'), hU₀_mem_Ω _ hU'⟩ hne_p
        have hΦ0 : (Φ₀ ⟨ψ_sub w', hU'⟩).val = (Ψ.symm ⟨doubleSheetPos (ψ_sub w'), hU₀_mem_Ω _ hU'⟩).val :=
          dite_eq_left (hU₀_mem_Ω _ hU')
        change 1 ≤ ‖(Φ₁ ⟨ψ_sub w', hU'⟩).val‖
        rw [h1, hΦ0, h2]
        exact (Real.one_lt_exp_iff.mpr (hpos _ hhn hne_n hnf)).le
      have hd_c : HasDerivAt (fun t : ℝ ↦ f_rad (w + ((t / ‖w‖ : ℝ) : ℂ) * w))
          (fderiv ℝ f_rad w (((1 / ‖w‖ : ℝ) : ℂ) * w)) 0 := by
        have hlin : HasDerivAt (fun t : ℝ ↦ w + ((t / ‖w‖ : ℝ) : ℂ) * w) (((1 / ‖w‖ : ℝ) : ℂ) * w) 0 := by
          simpa using (((hasDerivAt_id (0 : ℝ)).div_const ‖w‖).ofReal_comp.mul_const w).const_add w
        have hfd_f : HasFDerivAt f_rad (fderiv ℝ f_rad w) (w + (((0 : ℝ) / ‖w‖ : ℝ) : ℂ) * w) := by
          simpa using ((hfrad_sm_32 w hw).differentiableAt (by simp)).hasFDerivAt
        exact HasFDerivAt.comp_hasDerivAt (l := f_rad) 0 hfd_f hlin
      refine ge_of_tendsto hd_c.tendsto_slope_zero_right ?_
      filter_upwards [self_mem_nhdsWithin, hev_ge] with t ht hge
      have h0 : f_rad (w + ((0 / ‖w‖ : ℝ) : ℂ) * w) = 1 := by simpa using hfrad_32 w hw
      simp only [zero_add, h0, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr (le_of_lt ht)) (sub_nonneg.mpr hge)
    have hne0 : fderiv ℝ f_rad w (((1 / ‖w‖ : ℝ) : ℂ) * w) ≠ 0 := by
      intro h0
      have htang : fderiv ℝ f_rad w (Complex.I * w) = 0 := by
        have hconst : (f_rad ∘ fun t : ℝ ↦ w * Complex.exp ((t : ℂ) * Complex.I)) = fun _ ↦ 1 :=
          funext fun t ↦ hfrad_32 _ (by rw [norm_mul, hw, Complex.norm_exp_ofReal_mul_I, mul_one])
        have hd_e : HasDerivAt (fun t : ℝ ↦ w * Complex.exp ((t : ℂ) * Complex.I)) (Complex.I * w) 0 := by
          have h := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp).const_mul w
          simpa [mul_comm, mul_left_comm] using h
        have hfd_f : HasFDerivAt f_rad (fderiv ℝ f_rad w) (w * Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) := by
          simpa using ((hfrad_sm_32 w hw).differentiableAt (by simp)).hasFDerivAt
        have hd_c := HasFDerivAt.comp_hasDerivAt (l := f_rad) 0 hfd_f hd_e
        rw [hconst] at hd_c; exact hd_c.unique (hasDerivAt_const 0 1)
      have hfd_zero : fderiv ℝ f_rad w = 0 := by
        ext v
        have hbasis : ∃ a b : ℝ, v = a • (((1 / ‖w‖ : ℝ) : ℂ) * w) + b • (Complex.I * w) := by
          have hw_ne : w ≠ 0 := norm_pos_iff.mp (by rw [hw]; norm_num)
          refine ⟨(v * starRingEnd ℂ w).re / ‖w‖, (v * starRingEnd ℂ w).im / ‖w‖ ^ 2, ?_⟩
          have hzz : w * starRingEnd ℂ w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
          apply mul_right_cancel₀ ((map_ne_zero (starRingEnd ℂ)).mpr hw_ne)
          rw [Complex.real_smul, Complex.real_smul, add_mul]
          have hwn : (‖w‖ : ℝ) ≠ 0 := by rw [hw]; norm_num
          have hL : v * starRingEnd ℂ w =
              (((v * starRingEnd ℂ w).re : ℝ) : ℂ) + (((v * starRingEnd ℂ w).im : ℝ) : ℂ) * Complex.I :=
            (Complex.re_add_im _).symm
          rw [show (((v * starRingEnd ℂ w).re / ‖w‖ : ℝ) : ℂ) * (((1 / ‖w‖ : ℝ) : ℂ) * w) * starRingEnd ℂ w =
              (((v * starRingEnd ℂ w).re / ‖w‖ : ℝ) : ℂ) * ((1 / ‖w‖ : ℝ) : ℂ) * (w * starRingEnd ℂ w) by ring,
            show (((v * starRingEnd ℂ w).im / ‖w‖ ^ 2 : ℝ) : ℂ) * (Complex.I * w) * starRingEnd ℂ w =
              (((v * starRingEnd ℂ w).im / ‖w‖ ^ 2 : ℝ) : ℂ) * Complex.I * (w * starRingEnd ℂ w) by ring, hzz]
          nth_rw 1 [hL]
          have hwc_ne : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast hwn
          push_cast; field_simp [hwc_ne]
        obtain ⟨a, b, rfl⟩ := hbasis
        rw [map_add, map_smul, map_smul, h0, htang]; simp
      -- Since `log f_rad w = greenFn S (doubleSheetPos (ψ_sub w))`, `mvfderiv (greenFn S) = 0`, contradicting `greenFn_mgradient_ne_zero`!
      have hne_p : doubleSheetPos (ψ_sub w) ≠ S.xPos := fun h ↦
        (xPos_mem_doubleHpos_diff_fix S).2 (h ▸ (mem_doubleFixSet_iff _).2 ⟨w, hwc, hw, by simp only [ψ_sub, hwc, ↓reduceDIte]⟩)
      have hne_n : doubleSheetPos (ψ_sub w) ≠ S.xNeg := fun h ↦
        hxNeg_not_Ω (h ▸ hU₀_mem_Ω _ hwU)
      let := doubleRiemannianBundle S
      have hmvf0 : mvfderiv I2 (greenFn S) (doubleSheetPos (ψ_sub w)) = 0 := by
        have hcomp_eq : (greenFn S ∘ doubleSheetPos ∘ ψ_sub) =ᶠ[𝓝 w] fun z ↦ Real.log (f_rad z) := by
          have hcont_ψ : ContinuousAt ψ_sub w := (hψ_sub_sm.contMDiffAt (isOpen_collarAnnulus.mem_nhds hwc)).continuousAt
          filter_upwards [isOpen_collarAnnulus.mem_nhds hwc, hcont_ψ.eventually (hU₀_open.mem_nhds hwU)] with z hzc hzU
          have hne_p' : doubleSheetPos (ψ_sub z) ≠ S.xPos := fun h ↦ by
            have := S.hxPos_not_collar z hzc
            simp only [ψ_sub, hzc, ↓reduceDIte] at h
            exact this (congrArg DoubleE2.val h).symm
          have h1 := hΦ₁_norm ⟨ψ_sub z, hzU⟩
          have h2 := hΨ_norm ⟨doubleSheetPos (ψ_sub z), hU₀_mem_Ω _ hzU⟩ hne_p'
          have hfr : f_rad z = Real.exp (greenFn S (doubleSheetPos (ψ_sub z))) := by
            change ‖(Φ₁ ⟨ψ_sub z, hzU⟩).val‖ = _; rw [h1]
            have : (Φ₀ ⟨ψ_sub z, hzU⟩).val = (Ψ.symm ⟨doubleSheetPos (ψ_sub z), hU₀_mem_Ω _ hzU⟩).val :=
              dite_eq_left (hU₀_mem_Ω _ hzU)
            rw [this, h2]
          dsimp only [Function.comp_apply]; rw [hfr, Real.log_exp]
        have hfd_log0 : fderiv ℝ (fun z ↦ Real.log (f_rad z)) w = 0 := by
          have h1 := (Real.hasDerivAt_log (by rw [hfrad_32 w hw]; norm_num : f_rad w ≠ 0)).comp_hasFDerivAt w
            ((hfrad_sm_32 w hw).differentiableAt (by simp)).hasFDerivAt
          change HasFDerivAt (fun z ↦ Real.log (f_rad z)) _ w at h1
          rw [hfd_zero] at h1; simpa using h1.fderiv
        have hfd_g0 : fderiv ℝ (greenFn S ∘ doubleSheetPos ∘ ψ_sub) w = 0 :=
          (Filter.EventuallyEq.fderiv_eq hcomp_eq).trans hfd_log0
        ext v
        -- Pull back `v` through the local diffeomorphism `doubleSheetPos ∘ ψ_sub`!
        let u := mfderiv I2 IP (doubleSheetPos_inv (C := C)) (doubleSheetPos (ψ_sub w)) v
        let ξ := mfderiv IP IC (fun x : ↥C.U ↦ C.ψ_inv x.val) (ψ_sub w) u
        have hpush : mfderiv IC I2 (doubleSheetPos ∘ ψ_sub) w ξ = v := by
          have hd1 := (contMDiff_doubleSheetPos (ψ_sub w)).mdifferentiableAt (by simp)
          have hd2 := (hψ_sub_sm.contMDiffAt (isOpen_collarAnnulus.mem_nhds hwc)).mdifferentiableAt (by simp)
          have hd3 := (contMDiffAt_doubleSheetPos_inv (ψ_sub w)).mdifferentiableAt (by simp)
          have hd4 := (hψ_sub_inv_sm w hwc).mdifferentiableAt (by simp)
          have hψ_id : ψ_sub ∘ (fun x : ↥C.U ↦ C.ψ_inv x.val) =ᶠ[𝓝 (ψ_sub w)] id := by
            have hopen_im : IsOpen (C.ψ '' collarAnnulus) := by
              have : Subtype.val '' range (fun z : ↥collarAnnulus ↦ (⟨C.ψ z.val, C.hψ_maps z.2⟩ : ↥C.U)) =
                  C.ψ '' collarAnnulus := by
                ext m; simp only [mem_image, mem_range, Subtype.exists, exists_and_right, exists_eq_right]
                exact ⟨fun ⟨_, z, hz, heq⟩ ↦ ⟨z, hz, congrArg Subtype.val heq⟩,
                  fun ⟨z, hz, heq⟩ ↦ ⟨heq ▸ C.hψ_maps hz, z, hz, Subtype.ext heq⟩⟩
              rw [← this]; exact C.hU_open.isOpenMap_subtype_val _ C.hψ_emb.isOpen_range
            filter_upwards [(hopen_im.preimage continuous_subtype_val).mem_nhds (by
              simp only [ψ_sub, hwc, ↓reduceDIte]; exact ⟨w, hwc, rfl⟩)] with x hx
            obtain ⟨z, hz, hzx⟩ := hx
            dsimp only [Function.comp_apply, ψ_sub, id_eq]
            rw [← hzx, C.hψ_left z hz, dite_eq_left hz]; exact Subtype.ext hzx
          have hpos_id : (doubleSheetPos (C := C)) ∘ doubleSheetPos_inv =ᶠ[𝓝 (doubleSheetPos (ψ_sub w))] id := by
            filter_upwards [hopen_r.mem_nhds ⟨ψ_sub w, rfl⟩] with q hq
            exact doubleSheetPos_doubleSheetPos_inv hq
          have hc1 := congrFun (congrArg DFunLike.coe (mfderiv_comp w hd1 hd2)) ξ
          have hψ_u : mfderiv IC IP ψ_sub w ξ = u := by
            have hwc_eq : C.ψ_inv (ψ_sub w).val = w := by
              simp only [ψ_sub, hwc, ↓reduceDIte, C.hψ_left w hwc]
            have hc2 := congrFun (congrArg DFunLike.coe (mfderiv_comp (ψ_sub w) (by rwa [hwc_eq]) hd4)) u
            rw [Filter.EventuallyEq.mfderiv_eq hψ_id, mfderiv_id] at hc2
            change u = (mfderiv IC IP ψ_sub (C.ψ_inv (ψ_sub w).val)) ξ at hc2
            have hEq_ψ : ∀ (w₁ w₂ : ℂ), w₁ = w₂ → ∀ (ξ₁ : TangentSpace IC w₁),
                mfderiv IC IP ψ_sub w₁ ξ₁ = mfderiv IC IP ψ_sub w₂ ξ₁ := by
              rintro w₁ _ rfl ξ₁; rfl
            exact (hEq_ψ w (C.ψ_inv (ψ_sub w).val) hwc_eq.symm ξ).trans hc2.symm
          change mfderiv IC I2 (doubleSheetPos ∘ ψ_sub) w ξ =
            mfderiv IP I2 doubleSheetPos (ψ_sub w) (mfderiv IC IP ψ_sub w ξ) at hc1
          rw [hc1, hψ_u]
          have hc3 := congrFun (congrArg DFunLike.coe (mfderiv_comp (doubleSheetPos (ψ_sub w)) (by rw [doubleSheetPos_inv_apply]; exact hd1) hd3)) v
          rw [Filter.EventuallyEq.mfderiv_eq hpos_id, mfderiv_id] at hc3
          change v = mfderiv IP I2 doubleSheetPos (doubleSheetPos_inv (doubleSheetPos (ψ_sub w))) u at hc3
          rw [doubleSheetPos_inv_apply] at hc3
          exact hc3.symm
        have hcomp_d := congrFun (congrArg DFunLike.coe (mfderiv_comp w
          ((contMDiffAt_greenFn S hne_p hne_n).mdifferentiableAt (by simp))
          (((contMDiff_doubleSheetPos (ψ_sub w)).mdifferentiableAt (by simp)).comp w
            ((hψ_sub_sm.contMDiffAt (isOpen_collarAnnulus.mem_nhds hwc)).mdifferentiableAt (by simp))))) ξ
        change mfderiv IC IR (greenFn S ∘ doubleSheetPos ∘ ψ_sub) w ξ =
          mfderiv I2 IR (greenFn S) (doubleSheetPos (ψ_sub w)) (mfderiv IC I2 (doubleSheetPos ∘ ψ_sub) w ξ) at hcomp_d
        rw [hpush] at hcomp_d
        have : mfderiv IC IR (greenFn S ∘ doubleSheetPos ∘ ψ_sub) w ξ = 0 := by
          rw [mfderiv_eq_fderiv, hfd_g0]; rfl
        exact hcomp_d.symm.trans this
      exact greenFn_mgradient_ne_zero S hSigma_euler hne_p hne_n
        (TauCeti.Manifold.mgradient_eq_zero_iff.mpr hmvf0)
    exact lt_of_le_of_ne hge_nonneg hne0.symm
  -- Shrink to `r_b ∈ (3/2, 7/4)` where `ψ_sub w ∈ U₀`, `f_rad w < 1 + ε₂`, and `∂_r f_rad w > 0`.
  have hrb_ex : ∃ r_b : ℝ, 3 / 2 < r_b ∧ r_b < 7 / 4 ∧
      ∀ w : ℂ, 3 / 2 ≤ ‖w‖ → ‖w‖ ≤ r_b →
        w ∈ collarAnnulus ∧ ψ_sub w ∈ U₀ ∧ f_rad w < 1 + ε₂ ∧
        0 < fderiv ℝ f_rad w (((1 / ‖w‖ : ℝ) : ℂ) * w) := by
    let H_good : Set ℂ := {w : ℂ |
      w ∈ collarAnnulus ∧ ψ_sub w ∈ U₀ ∧ f_rad w < 1 + ε₂ ∧
      0 < fderiv ℝ f_rad w (((1 / ‖w‖ : ℝ) : ℂ) * w)}
    have hH_open : IsOpen H_good := by
      rw [isOpen_iff_mem_nhds]
      rintro w ⟨hwc, hwU, hflt, hfd_pos⟩
      have hcont_ψ : ContinuousAt ψ_sub w := (hψ_sub_sm.contMDiffAt (isOpen_collarAnnulus.mem_nhds hwc)).continuousAt
      have hsm_f : ContDiffAt ℝ ∞ f_rad w := by
        have hsm_Φ1 : ContDiffAt ℝ ∞ (fun z : ℂ ↦ Φ₁_fun (ψ_sub z)) w :=
          (H_twist.symm.contMDiff.contMDiffAt.comp _ (conjD.contMDiff.contMDiffAt.comp _
            (hΦ₀_ψ_sm w hwc hwU).contMDiffAt)).contDiffAt
        have hnz : Φ₁_fun (ψ_sub w) ≠ 0 := by
          have : 0 < ‖Φ₁_fun (ψ_sub w)‖ := by
            by_cases hxp : doubleSheetPos (ψ_sub w) = S.xPos
            · exfalso; exact S.hxPos_not_collar w hwc (by
                simp only [ψ_sub, hwc, ↓reduceDIte] at hxp; exact (congrArg DoubleE2.val hxp).symm)
            · have := hΦ₁_norm ⟨ψ_sub w, hwU⟩
              have h2 := hΨ_norm ⟨doubleSheetPos (ψ_sub w), hU₀_mem_Ω _ hwU⟩ hxp
              have hΦ0 : (Φ₀ ⟨ψ_sub w, hwU⟩).val = (Ψ.symm ⟨doubleSheetPos (ψ_sub w), hU₀_mem_Ω _ hwU⟩).val :=
                dite_eq_left (hU₀_mem_Ω _ hwU)
              rw [show Φ₁_fun (ψ_sub w) = (Φ₁ ⟨ψ_sub w, hwU⟩).val from rfl, this, hΦ0, h2]
              exact Real.exp_pos _
          exact norm_pos_iff.mp this
        exact (contDiffAt_norm ℝ hnz).comp w hsm_Φ1
      have hwn : ‖w‖ ≠ 0 := (by linarith [hwc.1] : (0 : ℝ) < ‖w‖).ne'
      have hcont_dir : ContinuousAt (fun z : ℂ ↦ ((1 / ‖z‖ : ℝ) : ℂ) * z) w :=
        (Complex.continuous_ofReal.continuousAt.comp
          (continuousAt_const.div continuous_norm.continuousAt hwn)).mul continuousAt_id
      have hcont_der : ContinuousAt (fun z : ℂ ↦ fderiv ℝ f_rad z (((1 / ‖z‖ : ℝ) : ℂ) * z)) w :=
        ((hsm_f.fderiv_right (m := 1) (by simp)).continuousAt).clm_apply hcont_dir
      filter_upwards [isOpen_collarAnnulus.mem_nhds hwc, hcont_ψ.eventually (hU₀_open.mem_nhds hwU),
        hsm_f.continuousAt.eventually (isOpen_Iio.mem_nhds hflt),
        hcont_der.eventually (isOpen_Ioi.mem_nhds hfd_pos)] with z hz1 hz2 hz3 hz4
      exact ⟨hz1, hz2, hz3, hz4⟩
    have hsph_H : sphere (0 : ℂ) (3 / 2) ⊆ H_good := fun w hw ↦ by
      have hwn : ‖w‖ = 3 / 2 := mem_sphere_zero_iff_norm.mp hw
      obtain ⟨hwc, hwU⟩ := hψ_sub_mem_U₀_32 w hwn
      exact ⟨hwc, hwU, by rw [hfrad_32 w hwn]; linarith, hfrad_pos_der w hwn⟩
    obtain ⟨δ, hδ_pos, hthick⟩ := (isCompact_sphere (0 : ℂ) (3 / 2)).exists_thickening_subset_open hH_open hsph_H
    let r_b : ℝ := 3 / 2 + min (δ / 2) (1 / 8)
    have hrb_gt : 3 / 2 < r_b := by dsimp [r_b]; linarith [lt_min (by positivity : 0 < δ / 2) (by norm_num : (0 : ℝ) < 1 / 8)]
    have hrb_lt : r_b < 7 / 4 := by dsimp [r_b]; linarith [min_le_right (δ / 2) (1 / 8)]
    refine ⟨r_b, hrb_gt, hrb_lt, fun w hw1 hw2 ↦ hthick ?_⟩
    rw [Metric.mem_thickening_iff]
    refine ⟨((3 / 2 / ‖w‖ : ℝ) : ℂ) * w, ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ (by linarith)]
    · rw [dist_eq_norm, show w - ((3 / 2 / ‖w‖ : ℝ) : ℂ) * w = (((‖w‖ - 3 / 2) / ‖w‖ : ℝ) : ℂ) * w by
        have hwn : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast (by linarith : ‖w‖ ≠ 0)
        push_cast; field_simp [hwn],
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (by linarith)]
      dsimp [r_b] at hw2
      linarith [min_le_left (δ / 2) (1 / 8)]
  obtain ⟨r_b, hrb_lo, hrb_hi, hrb_prop⟩ := hrb_ex
  let r_a : ℝ := (3 / 2 + r_b) / 2
  have hra_lo : 3 / 2 < r_a := by dsimp [r_a]; linarith
  have hra_lt_rb : r_a < r_b := by dsimp [r_a]; linarith
  -- Minimum `m_ab > 1` of `f_rad` on the compact annulus `r_a ≤ ‖w‖ ≤ r_b`.
  let K_ab : Set ℂ := {w : ℂ | r_a ≤ ‖w‖ ∧ ‖w‖ ≤ r_b}
  have hKab_comp : IsCompact K_ab :=
    (isCompact_closedBall (0 : ℂ) r_b).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun _ hw ↦ mem_closedBall_zero_iff.mpr hw.2)
  have hKab_ne : K_ab.Nonempty := ⟨((r_a : ℝ) : ℂ), by
    simp [K_ab, Complex.norm_real, abs_of_pos (by linarith : 0 < r_a), hra_lt_rb.le]⟩
  have hfrad_cont_ab : ContinuousOn f_rad K_ab := fun w hw ↦ by
    obtain ⟨hwc, hwU, _, _⟩ := hrb_prop w (by linarith [hw.1]) hw.2
    have hsm : ContDiffAt ℝ ∞ (fun z : ℂ ↦ Φ₁_fun (ψ_sub z)) w :=
      (H_twist.symm.contMDiff.contMDiffAt.comp _ (conjD.contMDiff.contMDiffAt.comp _
        (hΦ₀_ψ_sm w hwc hwU).contMDiffAt)).contDiffAt
    exact (continuous_norm.continuousAt.comp hsm.continuousAt).continuousWithinAt
  obtain ⟨w_min, hw_min_K, hw_min⟩ := hKab_comp.exists_isMinOn hKab_ne hfrad_cont_ab
  obtain ⟨w_max, hw_max_K, hw_max⟩ := hKab_comp.exists_isMaxOn hKab_ne hfrad_cont_ab
  let m_ab : ℝ := f_rad w_min
  have hm_ab_gt1 : 1 < m_ab := by
    obtain ⟨hwc, hwU, _, _⟩ := hrb_prop w_min (by linarith [hw_min_K.1]) hw_min_K.2
    have hwr := collarReflect_mapsTo hwc
    have hnr : ‖collarReflect w_min‖ < 3 / 2 := by
      rw [norm_collarReflect, div_lt_iff₀ (by linarith [hw_min_K.1])]; linarith [hw_min_K.1]
    have hsig_r : C.ψ (collarReflect w_min) ∈ C.SigmaBar :=
      (show C.ψ (collarReflect w_min) ∈ C.SigmaBar ∩ C.ψ '' collarAnnulus by
        rw [C.hψ_inter]; exact ⟨collarReflect w_min, ⟨hwr.1, hnr.le⟩, rfl⟩).1
    have hswap_eq : doubleSheetPos (ψ_sub w_min) = DoubleE2.swap (doubleSheetPos ⟨C.ψ (collarReflect w_min), C.hψ_maps hwr⟩) := by
      rw [swap_doubleSheetPos]; simp only [ψ_sub, hwc, ↓reduceDIte]
      exact DoubleE2.ext (C.doubleι_collarReflect false hwc)
    have hhn : doubleSheetPos (ψ_sub w_min) ∈ doubleHneg C := ⟨_, ⟨_, hsig_r, rfl⟩, hswap_eq.symm⟩
    have hnf : doubleSheetPos (ψ_sub w_min) ∉ doubleFixSet C := fun hf ↦ by
      obtain ⟨u, hu, hun, heq⟩ := (mem_doubleFixSet_iff _).1 hf
      simp only [ψ_sub, hwc, ↓reduceDIte] at heq
      have heq_uw : u = w_min := congrArg Subtype.val (C.hψ_emb.injective (a₁ := ⟨u, hu⟩) (a₂ := ⟨w_min, hwc⟩)
        (Subtype.ext (congrArg Subtype.val ((isOpenEmbedding_doubleSheetPos (C := C)).injective heq.symm))))
      have : ‖u‖ = ‖w_min‖ := congrArg norm heq_uw
      linarith [hw_min_K.1]
    have hxp_ne : doubleSheetPos (ψ_sub w_min) ≠ S.xPos := fun h ↦
      S.hxPos_not_collar w_min hwc (by simp only [ψ_sub, hwc, ↓reduceDIte] at h; exact (congrArg DoubleE2.val h).symm)
    have hxn_ne : doubleSheetPos (ψ_sub w_min) ≠ S.xNeg := fun h ↦ hxNeg_not_Ω (h ▸ hU₀_mem_Ω _ hwU)
    have h1 := hΦ₁_norm ⟨ψ_sub w_min, hwU⟩
    have h2 := hΨ_norm ⟨doubleSheetPos (ψ_sub w_min), hU₀_mem_Ω _ hwU⟩ hxp_ne
    have hΦ0 : (Φ₀ ⟨ψ_sub w_min, hwU⟩).val = (Ψ.symm ⟨doubleSheetPos (ψ_sub w_min), hU₀_mem_Ω _ hwU⟩).val :=
      dite_eq_left (hU₀_mem_Ω _ hwU)
    change 1 < ‖(Φ₁ ⟨ψ_sub w_min, hwU⟩).val‖
    rw [h1, hΦ0, h2]
    exact Real.one_lt_exp_iff.mpr (hpos _ hhn hxn_ne hnf)
  -- Step 2b'': Define the circle-preserving angular alignment diffeomorphism `B` on `ball 0 (1 + ε₂)`.
  let t₁ : ℝ := 1 + (m_ab - 1) / 4
  let t₂ : ℝ := 1 + 3 * (m_ab - 1) / 4
  have ht₁_lt_t₂ : t₁ < t₂ := by dsimp [t₁, t₂]; linarith
  have ht₂_lt_mab : t₂ < m_ab := by dsimp [t₂]; linarith
  have hm_ab_lt : m_ab < 1 + ε₂ := (hrb_prop w_min (by linarith [hw_min_K.1]) hw_min_K.2).2.2.1
  let s₁ : ℝ → ℝ := smoothRamp t₁ t₂
  let B_fun : ℂ → ℂ := fun z ↦
    if ‖z‖ ≤ t₁ then z else z * Complex.exp (((s₁ ‖z‖ * γ_ang z : ℝ) : ℂ) * Complex.I)
  have hB_norm : ∀ z : ℂ, ‖B_fun z‖ = ‖z‖ := fun z ↦ by
    dsimp only [B_fun]; split_ifs with h
    · rfl
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hB_sm : ContDiffOn ℝ ∞ B_fun (ball (0 : ℂ) (1 + ε₂)) := by
    intro z hz
    have hz_lt : ‖z‖ < 1 + ε₂ := mem_ball_zero_iff.mp hz
    by_cases hlt : ‖z‖ < t₁
    · exact (contDiffAt_id.congr_of_eventuallyEq (by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with u hu
        dsimp only [B_fun]; exact ite_eq_left hu.le)).contDiffWithinAt
    · have hz_ge : 1 < ‖z‖ := by dsimp [t₁] at hlt; linarith
      obtain ⟨_, _, hγ_sm, _⟩ := hε₂_prop z hz_ge.le hz_lt.le
      have hnz : z ≠ 0 := norm_pos_iff.mp (by linarith)
      have hsm_s : ContDiffAt ℝ ∞ (fun u : ℂ ↦ s₁ ‖u‖) z :=
        (contDiff_smoothRamp t₁ t₂).contDiffAt.comp z (contDiffAt_norm ℝ hnz)
      have hsm_g : ContDiffAt ℝ ∞ (fun u : ℂ ↦ u * Complex.exp (((s₁ ‖u‖ * γ_ang u : ℝ) : ℂ) * Complex.I)) z :=
        contDiffAt_id.mul (((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).contDiffAt.comp z
          ((Complex.ofRealCLM.contDiff.contDiffAt.comp z (hsm_s.mul hγ_sm)).mul contDiffAt_const))
      have hev : B_fun =ᶠ[𝓝 z] fun u ↦ u * Complex.exp (((s₁ ‖u‖ * γ_ang u : ℝ) : ℂ) * Complex.I) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (show 0 < ‖z‖ by linarith)] with u _
        dsimp only [B_fun]; split_ifs with hu
        · change u = u * Complex.exp (((smoothRamp t₁ t₂ ‖u‖ * γ_ang u : ℝ) : ℂ) * Complex.I)
          rw [smoothRamp_eq_zero ht₁_lt_t₂ hu]; simp
        · rfl
      exact (hsm_g.congr_of_eventuallyEq hev).contDiffWithinAt
  have hB_maps : MapsTo B_fun (ball (0 : ℂ) (1 + ε₂)) (ball (0 : ℂ) (1 + ε₂)) := fun z hz ↦ by
    rw [mem_ball_zero_iff, hB_norm]; exact mem_ball_zero_iff.mp hz
  have hB_inj_d : ∀ z ∈ ball (0 : ℂ) (1 + ε₂), Injective (fderiv ℝ B_fun z) := by
    intro z hz
    have hz_lt : ‖z‖ < 1 + ε₂ := mem_ball_zero_iff.mp hz
    by_cases hlt : ‖z‖ < t₁
    · have hev : B_fun =ᶠ[𝓝 z] id := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with u hu
        dsimp only [B_fun]; exact ite_eq_left hu.le
      rw [Filter.EventuallyEq.fderiv_eq hev, fderiv_id]; exact injective_id
    · have hz_ge : 1 < ‖z‖ := by dsimp [t₁] at hlt; linarith
      obtain ⟨_, _, hγ_sm, hγ_bd⟩ := hε₂_prop z hz_ge.le hz_lt.le
      have hnz : z ≠ 0 := norm_pos_iff.mp (by linarith)
      have hB_at := hB_sm.contDiffAt (isOpen_ball.mem_nhds hz)
      have hBz_ne : B_fun z ≠ 0 := norm_pos_iff.mp (by rw [hB_norm]; linarith)
      -- Angular derivative along `t ↦ z * exp (t * I)`.
      have hB_ang : fderiv ℝ B_fun z (Complex.I * z) =
          Complex.I * B_fun z * (((1 + s₁ ‖z‖ * fderiv ℝ γ_ang z (Complex.I * z) : ℝ) : ℂ)) := by
        have hd_e : HasDerivAt (fun t : ℝ ↦ z * Complex.exp ((t : ℂ) * Complex.I)) (Complex.I * z) 0 := by
          have h := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp).const_mul z
          simpa [mul_comm, mul_left_comm] using h
        have hd_LHS : HasDerivAt (fun t : ℝ ↦ B_fun (z * Complex.exp ((t : ℂ) * Complex.I)))
            (fderiv ℝ B_fun z (Complex.I * z)) 0 := by
          have hfd_B : HasFDerivAt B_fun (fderiv ℝ B_fun z) (z * Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) := by
            simpa using (hB_at.differentiableAt (by simp)).hasFDerivAt
          exact hfd_B.comp_hasDerivAt 0 hd_e
        have hcomp_eq : (fun t : ℝ ↦ B_fun (z * Complex.exp ((t : ℂ) * Complex.I))) =
            fun t : ℝ ↦ z * Complex.exp (((t + s₁ ‖z‖ * γ_ang (z * Complex.exp ((t : ℂ) * Complex.I)) : ℝ) : ℂ) * Complex.I) := by
          funext t
          have hn_t : ‖z * Complex.exp ((t : ℂ) * Complex.I)‖ = ‖z‖ := by
            rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
          dsimp only [B_fun]; rw [hn_t]; split_ifs with hle
          · change z * Complex.exp ((t : ℂ) * Complex.I) =
              z * Complex.exp (((t + smoothRamp t₁ t₂ ‖z‖ * γ_ang (z * Complex.exp ((t : ℂ) * Complex.I)) : ℝ) : ℂ) * Complex.I)
            rw [smoothRamp_eq_zero ht₁_lt_t₂ hle]; simp
          · rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
        have hd_ang : HasDerivAt (fun t : ℝ ↦ t + s₁ ‖z‖ * γ_ang (z * Complex.exp ((t : ℂ) * Complex.I)))
            (1 + s₁ ‖z‖ * fderiv ℝ γ_ang z (Complex.I * z)) 0 := by
          have hfd_γ : HasFDerivAt γ_ang (fderiv ℝ γ_ang z) (z * Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) := by
            simpa using (hγ_sm.differentiableAt (by simp)).hasFDerivAt
          have h1 := (hfd_γ.comp_hasDerivAt 0 hd_e).const_mul (s₁ ‖z‖)
          have h2 : HasDerivAt (fun t : ℝ ↦ t + s₁ ‖z‖ * γ_ang (z * Complex.exp ((t : ℂ) * Complex.I)))
              (1 + s₁ ‖z‖ * fderiv ℝ γ_ang z (Complex.I * z)) 0 := (hasDerivAt_id (0 : ℝ)).add h1
          exact h2
        have hd_RHS : HasDerivAt
            (fun t : ℝ ↦ z * Complex.exp (((t + s₁ ‖z‖ * γ_ang (z * Complex.exp ((t : ℂ) * Complex.I)) : ℝ) : ℂ) * Complex.I))
            (Complex.I * B_fun z * (((1 + s₁ ‖z‖ * fderiv ℝ γ_ang z (Complex.I * z) : ℝ) : ℂ))) 0 := by
          have h := ((hd_ang.ofReal_comp.mul_const Complex.I).cexp).const_mul z
          have heq0 : z * (Complex.exp (((0 + s₁ ‖z‖ * γ_ang (z * Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) : ℝ) : ℂ) * Complex.I) *
              ((((1 + s₁ ‖z‖ * fderiv ℝ γ_ang z (Complex.I * z) : ℝ) : ℂ)) * Complex.I)) =
              Complex.I * B_fun z * (((1 + s₁ ‖z‖ * fderiv ℝ γ_ang z (Complex.I * z) : ℝ) : ℂ)) := by
            dsimp only [B_fun]; split_ifs with hle
            · change z * (Complex.exp (((0 + smoothRamp t₁ t₂ ‖z‖ * γ_ang (z * Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) : ℝ) : ℂ) * Complex.I) * _) = _
              rw [smoothRamp_eq_zero ht₁_lt_t₂ hle]; simp; ring
            · simp; ring
          exact h.congr_deriv heq0
        rw [hcomp_eq] at hd_LHS
        exact hd_LHS.unique hd_RHS
      have hfactor_pos : 0 < 1 + s₁ ‖z‖ * fderiv ℝ γ_ang z (Complex.I * z) := by
        have hs0 := (smoothRamp_mem_Icc t₁ t₂ ‖z‖).1
        have hs1 := (smoothRamp_mem_Icc t₁ t₂ ‖z‖).2
        have hlo := (abs_le.mp hγ_bd).1
        nlinarith
      intro v₁ v₂ h
      have hv : fderiv ℝ B_fun z (v₁ - v₂) = 0 := by rw [map_sub, h, sub_self]
      suffices v₁ - v₂ = 0 from sub_eq_zero.mp this
      set v := v₁ - v₂
      have hnsq_fd : ∀ x : ℂ, HasFDerivAt (fun u : ℂ ↦ ‖u‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := fun x ↦ by
        have h' := ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).congr_of_eventuallyEq
          (Eventually.of_forall fun u ↦ (real_inner_self_eq_norm_sq u).symm)
        refine h'.congr_fderiv ?_
        ext u; simp [real_inner_comm]; ring
      have hnsq_eq : (fun u : ℂ ↦ ‖B_fun u‖ ^ 2) = fun u : ℂ ↦ ‖u‖ ^ 2 :=
        funext fun u ↦ by rw [hB_norm]
      have hinner_eq : inner ℝ (B_fun z) (fderiv ℝ B_fun z v) = inner ℝ z v := by
        have h1 : HasFDerivAt (fun u : ℂ ↦ ‖B_fun u‖ ^ 2)
            (((2 : ℝ) • innerSL ℝ (B_fun z)).comp (fderiv ℝ B_fun z)) z :=
          (hnsq_fd (B_fun z)).comp z (hB_at.differentiableAt (by simp)).hasFDerivAt
        have h2 : HasFDerivAt (fun u : ℂ ↦ ‖u‖ ^ 2) ((2 : ℝ) • innerSL ℝ z) z := hnsq_fd z
        rw [hnsq_eq] at h1
        have := congrFun (congrArg DFunLike.coe (h1.unique h2)) v
        simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply, smul_eq_mul] at this
        linarith
      have horth : inner ℝ z v = 0 := by rw [← hinner_eq, hv, inner_zero_right]
      obtain ⟨t, ht⟩ := eq_real_smul_I_mul_of_inner_eq_zero hnz horth
      rw [ht, map_smul, hB_ang] at hv
      have hmul_ne : Complex.I * B_fun z * (((1 + s₁ ‖z‖ * fderiv ℝ γ_ang z (Complex.I * z) : ℝ) : ℂ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero Complex.I_ne_zero hBz_ne) (by exact_mod_cast hfactor_pos.ne')
      have ht0 : t = 0 := by
        rw [Complex.real_smul] at hv
        have := (mul_eq_zero.mp hv).resolve_right hmul_ne
        exact_mod_cast this
      rw [ht, ht0, zero_smul]
  have hB_bij : BijOn B_fun (ball (0 : ℂ) (1 + ε₂)) (ball (0 : ℂ) (1 + ε₂)) := by
    refine ⟨hB_maps, ?_, ?_⟩
    · intro z₁ hz₁ z₂ hz₂ heq
      have hnorm_eq : ‖z₁‖ = ‖z₂‖ := by rw [← hB_norm z₁, heq, hB_norm z₂]
      by_cases hle : ‖z₁‖ ≤ t₁
      · dsimp only [B_fun] at heq; rwa [ite_eq_left hle, ite_eq_left (hnorm_eq ▸ hle)] at heq
      · set r := ‖z₁‖
        have hr_gt : 1 < r := by dsimp [t₁] at hle; linarith
        have hr_lt : r < 1 + ε₂ := mem_ball_zero_iff.mp hz₁
        let h_ang : ℝ → ℝ := fun t ↦ t + s₁ r * γ_ang ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
        have h_mono : StrictMono h_ang := by
          apply strictMono_of_deriv_pos
          intro t
          set u := (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
          have hun : ‖u‖ = r := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), Complex.norm_exp_ofReal_mul_I, mul_one]
          obtain ⟨_, _, hγ_sm, hγ_bd⟩ := hε₂_prop u (by linarith) (by linarith)
          have hd_u : HasDerivAt (fun s : ℝ ↦ (r : ℂ) * Complex.exp ((s : ℂ) * Complex.I)) (Complex.I * u) t := by
            have h := (((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).cexp).const_mul (r : ℂ)
            exact h.congr_deriv (by dsimp [u]; ring)
          have hd_h : HasDerivAt h_ang (1 + s₁ r * fderiv ℝ γ_ang u (Complex.I * u)) t := by
            have h1 := ((hγ_sm.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hd_u).const_mul (s₁ r)
            exact ((hasDerivAt_id t).add h1).congr_deriv (by ring)
          rw [hd_h.deriv]
          have hs0 := (smoothRamp_mem_Icc t₁ t₂ r).1
          have hs1 := (smoothRamp_mem_Icc t₁ t₂ r).2
          have hlo := (abs_le.mp hγ_bd).1
          nlinarith
        have h_per : ∀ t : ℝ, h_ang (t + 2 * Real.pi) = h_ang t + 2 * Real.pi := fun t ↦ by
          dsimp only [h_ang]
          have he : Complex.exp (((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I) = Complex.exp ((t : ℂ) * Complex.I) := by
            rw [show (((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I) = (t : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
              Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
          rw [he]; ring
        have h_int : ∀ (t : ℝ) (k : ℤ), h_ang (t + (k : ℝ) * (2 * Real.pi)) = h_ang t + (k : ℝ) * (2 * Real.pi) := by
          intro t k; induction k using Int.induction_on with
          | zero => simp
          | succ n ih =>
            rw [show t + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) = (t + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi by push_cast; ring,
              h_per, ih]; push_cast; ring
          | pred n ih =>
            have hsub : ∀ s : ℝ, h_ang (s - 2 * Real.pi) = h_ang s - 2 * Real.pi := fun s ↦ by
              have h := h_per (s - 2 * Real.pi); rw [sub_add_cancel] at h; linarith
            rw [show t + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) = (t + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi)) - 2 * Real.pi by push_cast; ring,
              hsub, ih]; push_cast; ring
        have hz₁_p : z₁ = (r : ℂ) * Complex.exp ((Complex.arg z₁ : ℂ) * Complex.I) :=
          (Complex.norm_mul_exp_arg_mul_I z₁).symm
        have hz₂_p : z₂ = (r : ℂ) * Complex.exp ((Complex.arg z₂ : ℂ) * Complex.I) := by
          have := (Complex.norm_mul_exp_arg_mul_I z₂).symm; rwa [← hnorm_eq] at this
        have hB_exp : ∀ t : ℝ, B_fun ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) =
            (r : ℂ) * Complex.exp ((h_ang t : ℂ) * Complex.I) := fun t ↦ by
          have hun : ‖(r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ = r := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), Complex.norm_exp_ofReal_mul_I, mul_one]
          dsimp only [B_fun, h_ang]; rw [hun, ite_eq_right hle, mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
        rw [hz₁_p, hz₂_p, hB_exp, hB_exp] at heq
        have hexp_eq := mul_left_cancel₀ (by exact_mod_cast (by linarith : r ≠ 0) : (r : ℂ) ≠ 0) heq
        rw [Complex.exp_eq_exp_iff_exists_int] at hexp_eq
        obtain ⟨k, hk⟩ := hexp_eq
        have h_real : h_ang (Complex.arg z₁) = h_ang (Complex.arg z₂ + (k : ℝ) * (2 * Real.pi)) := by
          rw [h_int]; have him := congrArg Complex.im hk; simpa [Complex.mul_im, mul_comm] using him
        have harg_eq := h_mono.injective h_real
        rw [hz₁_p, hz₂_p, harg_eq]; congr 1
        rw [show ((Complex.arg z₂ + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
            (Complex.arg z₂ : ℂ) * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    · intro w hw
      have hwn : ‖w‖ < 1 + ε₂ := mem_ball_zero_iff.mp hw
      by_cases hle : ‖w‖ ≤ t₁
      · exact ⟨w, hw, by dsimp only [B_fun]; exact ite_eq_left hle⟩
      · set r := ‖w‖
        have hr_gt : 1 < r := by dsimp [t₁] at hle; linarith
        let h_ang : ℝ → ℝ := fun t ↦ t + s₁ r * γ_ang ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
        have h_cont : Continuous h_ang := continuous_id.add (continuous_const.mul (by
          rw [continuous_iff_continuousAt]; intro t
          set u := (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
          have hun : ‖u‖ = r := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), Complex.norm_exp_ofReal_mul_I, mul_one]
          obtain ⟨_, _, hγ_sm, _⟩ := hε₂_prop u (by linarith) (by linarith)
          have hc_curve : Continuous (fun s : ℝ ↦ (r : ℂ) * Complex.exp ((s : ℂ) * Complex.I)) :=
            continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
          exact ContinuousAt.comp (f := fun s : ℝ ↦ (r : ℂ) * Complex.exp ((s : ℂ) * Complex.I))
            hγ_sm.continuousAt hc_curve.continuousAt))
        have h_per : ∀ t : ℝ, h_ang (t + 2 * Real.pi) = h_ang t + 2 * Real.pi := fun t ↦ by
          dsimp only [h_ang]
          have he : Complex.exp (((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I) = Complex.exp ((t : ℂ) * Complex.I) := by
            rw [show (((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I) = (t : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
              Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
          rw [he]; ring
        have h_int : ∀ (t : ℝ) (k : ℤ), h_ang (t + (k : ℝ) * (2 * Real.pi)) = h_ang t + (k : ℝ) * (2 * Real.pi) := by
          intro t k; induction k using Int.induction_on with
          | zero => simp
          | succ n ih =>
            rw [show t + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) = (t + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi by push_cast; ring,
              h_per, ih]; push_cast; ring
          | pred n ih =>
            have hsub : ∀ s : ℝ, h_ang (s - 2 * Real.pi) = h_ang s - 2 * Real.pi := fun s ↦ by
              have h := h_per (s - 2 * Real.pi); rw [sub_add_cancel] at h; linarith
            rw [show t + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) = (t + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi)) - 2 * Real.pi by push_cast; ring,
              hsub, ih]; push_cast; ring
        have h_surj : Surjective h_ang := fun y ↦ by
          obtain ⟨k, hk⟩ := exists_int_gt ((y - h_ang 0) / (2 * Real.pi))
          have hhi : y ≤ h_ang ((k : ℝ) * (2 * Real.pi)) := by
            have := h_int 0 k; simp only [zero_add] at this; rw [this]
            have := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hk; linarith
          obtain ⟨m, hm⟩ := exists_int_lt ((y - h_ang 0) / (2 * Real.pi))
          have hlo : h_ang ((m : ℝ) * (2 * Real.pi)) ≤ y := by
            have := h_int 0 m; simp only [zero_add] at this; rw [this]
            have := (lt_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hm; linarith
          have hmk : (m : ℝ) * (2 * Real.pi) ≤ (k : ℝ) * (2 * Real.pi) := by
            have : (m : ℝ) ≤ (k : ℝ) := (hm.trans hk).le
            exact mul_le_mul_of_nonneg_right this (by positivity)
          obtain ⟨t, _, ht⟩ := intermediate_value_Icc hmk h_cont.continuousOn ⟨hlo, hhi⟩
          exact ⟨t, ht⟩
        obtain ⟨t, ht⟩ := h_surj (Complex.arg w)
        set z := (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
        have hzn : ‖z‖ = r := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), Complex.norm_exp_ofReal_mul_I, mul_one]
        have hz_ball : z ∈ ball (0 : ℂ) (1 + ε₂) := by rw [mem_ball_zero_iff, hzn]; exact hwn
        refine ⟨z, hz_ball, ?_⟩
        dsimp only [B_fun]; rw [hzn, ite_eq_right hle, mul_assoc, ← Complex.exp_add]
        have heq_e : (t : ℂ) * Complex.I + (((s₁ r * γ_ang z : ℝ) : ℂ) * Complex.I) =
            (Complex.arg w : ℂ) * Complex.I := by
          rw [← ht]; dsimp only [h_ang]; push_cast; ring
        rw [heq_e]; exact Complex.norm_mul_exp_arg_mul_I w
  -- Assemble the angular-aligned diffeomorphism `A := B ∘ Φ₁` on `U₂ := Φ₁_fun ⁻¹' ball 0 (1 + ε₂)`.
  let U₂ : Set ↥C.U := {x ∈ U₀ | ‖Φ₁_fun x‖ < 1 + ε₂}
  have hU₂_open : IsOpen U₂ := by
    let sub_ball : Set ↥(ball (0 : ℂ) (1 + ε₁)) := {z | ‖z.val‖ < 1 + ε₂}
    have heq : U₂ = Subtype.val '' (Φ₁.symm '' sub_ball) := by
      ext x; constructor
      · rintro ⟨hx0, hxlt⟩
        exact ⟨⟨x, hx0⟩, ⟨Φ₁ ⟨x, hx0⟩, hxlt, Φ₁.symm_apply_apply _⟩, rfl⟩
      · rintro ⟨y, ⟨z, hz, hy⟩, rfl⟩
        have hΦy : Φ₁ y = z := by rw [← hy, Φ₁.apply_symm_apply]
        exact ⟨y.2, by rw [← hΦ₁_eq_fun, hΦy]; exact hz⟩
    rw [heq]; exact hU₀_open.isOpenMap_subtype_val _ (Φ₁.symm.toHomeomorph.isOpenMap _
      (isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const))
  let A_fun : ↥C.U → ℂ := fun x ↦ B_fun (Φ₁_fun x)
  have hB_align : ∀ w : ℂ, r_a ≤ ‖w‖ → ‖w‖ ≤ r_b →
      A_fun (ψ_sub w) = ((f_rad w : ℝ) : ℂ) * (w / ((‖w‖ : ℝ) : ℂ)) := by
    intro w hw1 hw2
    obtain ⟨hwc, hwU, hflt, _⟩ := hrb_prop w (by linarith) hw2
    have hfm : m_ab ≤ f_rad w := hw_min ⟨hw1, hw2⟩
    set z := Φ₁_fun (ψ_sub w)
    have hzn : ‖z‖ = f_rad w := rfl
    have hge_t2 : t₂ ≤ ‖z‖ := by linarith
    have hle_e2 : ‖z‖ ≤ 1 + ε₂ := hflt.le
    obtain ⟨_, hre_pos, _, _⟩ := hε₂_prop z (by linarith) hle_e2
    have hginv_z : g_inv_fn z = w := by
      have hzm : z ∈ ball (0 : ℂ) (1 + ε₁) := mem_ball_zero_iff.mpr (by linarith)
      have h1 : Φ₁_inv z = ψ_sub w := by
        have hsub : Φ₁ ⟨ψ_sub w, hwU⟩ = ⟨z, hzm⟩ := Subtype.ext rfl
        have := congrArg Φ₁.symm hsub
        rw [Φ₁.symm_apply_apply] at this
        exact congrArg Subtype.val this.symm
      dsimp only [g_inv_fn]; rw [h1]; simp only [ψ_sub, hwc, ↓reduceDIte, C.hψ_left w hwc]
    have hslit : w / z ∈ Complex.slitPlane := Or.inl (by rwa [hginv_z] at hre_pos)
    have harg_eq : Complex.exp (((γ_ang z : ℝ) : ℂ) * Complex.I) =
        (w / z) / ((‖w / z‖ : ℝ) : ℂ) := by
      dsimp only [γ_ang]; rw [hginv_z]
      have hwz_ne : w / z ≠ 0 := Complex.slitPlane_ne_zero hslit
      have hlog_im : (Complex.log (w / z)).im = Complex.arg (w / z) := Complex.log_im _
      rw [hlog_im]
      have hp := Complex.norm_mul_exp_arg_mul_I (w / z)
      have hnr : ((‖w / z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hwz_ne
      rw [eq_div_iff hnr, mul_comm]; exact hp
    dsimp only [A_fun, B_fun]
    rw [ite_eq_right (by linarith : ¬ ‖z‖ ≤ t₁)]
    change z * Complex.exp (((smoothRamp t₁ t₂ ‖z‖ * γ_ang z : ℝ) : ℂ) * Complex.I) = _
    rw [smoothRamp_eq_one ht₁_lt_t₂ hge_t2, one_mul, harg_eq]
    have hzn_ne : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (by linarith : ‖z‖ ≠ 0)
    have hwn_ne : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast (by linarith : ‖w‖ ≠ 0)
    have hz_ne : z ≠ 0 := norm_pos_iff.mp (by linarith)
    rw [norm_div]; push_cast; field_simp [hz_ne, hzn_ne, hwn_ne]; ring
  refine ⟨{
    ε₁ := ε₁
    hε₁_pos := hε₁_pos
    ε₂ := ε₂
    hε₂_pos := hε₂_pos
    hε₂_lt := hε₂_lt
    r_b := r_b
    hrb_lo := hrb_lo
    hrb_hi := hrb_hi
    r_a := r_a
    hra_lo := hra_lo
    hra_lt_rb := hra_lt_rb
    U₀ := U₀
    hU₀_open := hU₀_open
    Φ₁_fun := Φ₁_fun
    Φ₁_inv := Φ₁_inv
    hΦ₁_sm := fun x hx ↦ by
      have hsub : ContMDiffAt IP IP ∞ (fun y : ↥C.U ↦ (⟨if hy : y ∈ U₀ then y else x,
          by split_ifs with hy; exact hy; exact hx⟩ : ↥U₀)) x := by
        rw [← ContMDiffAt.subtypeVal_comp_iff u₀Open]
        exact contMDiffAt_id.congr_of_eventuallyEq (by
          filter_upwards [hU₀_open.mem_nhds hx] with y hy
          dsimp only [Function.comp_apply, id_eq]; simp only [hy, ↓reduceDIte])
      have hcomp := (contMDiff_subtype_val (U := ball1Open)).contMDiffAt.comp x
        ((Φ₁.contMDiff.contMDiffAt (x := ⟨x, hx⟩)).comp_of_eq hsub (Subtype.ext (by simp only [hx, ↓reduceDIte])))
      exact hcomp.congr_of_eventuallyEq (by
        filter_upwards [hU₀_open.mem_nhds hx] with y hy
        dsimp only [Function.comp_apply]; simp only [dite_eq_left hy]; rfl)
    hΦ₁_inv_sm := fun z hz ↦ by
      have hzm : z ∈ ball (0 : ℂ) (1 + ε₁) := mem_ball_zero_iff.mpr hz
      have hsub : ContMDiffAt IC IC ∞ (fun u : ℂ ↦ (⟨if hu : u ∈ ball (0 : ℂ) (1 + ε₁) then u else z,
          by split_ifs with hu; exact hu; exact hzm⟩ : ↥(ball (0 : ℂ) (1 + ε₁)))) z := by
        rw [← ContMDiffAt.subtypeVal_comp_iff ball1Open]
        exact contMDiffAt_id.congr_of_eventuallyEq (by
          filter_upwards [isOpen_ball.mem_nhds hzm] with u hu
          dsimp only [Function.comp_apply, id_eq]; simp only [hu, ↓reduceDIte])
      have hcomp := (contMDiff_subtype_val (U := u₀Open)).contMDiffAt.comp z
        ((Φ₁.symm.contMDiff.contMDiffAt (x := ⟨z, hzm⟩)).comp_of_eq hsub (Subtype.ext (by simp only [hzm, ↓reduceDIte])))
      exact hcomp.congr_of_eventuallyEq (by
        filter_upwards [isOpen_ball.mem_nhds hzm] with u hu
        simp only [Function.comp_apply, hu, ↓reduceDIte]; rfl)
    hΦ₁_left := fun x hx ↦ congrArg Subtype.val (Φ₁.left_inv ⟨x, hx⟩)
    hΦ₁_injOn := fun x₁ hx₁ x₂ hx₂ heq ↦ congrArg Subtype.val (Φ₁.injective (Subtype.ext heq : Φ₁ ⟨x₁, hx₁⟩ = Φ₁ ⟨x₂, hx₂⟩))
    ψ_sub := ψ_sub
    hψ_sub_eq := fun w hw ↦ Subtype.ext (by dsimp only [ψ_sub]; rw [dite_eq_left hw])
    hψ_sub_sm := hψ_sub_sm
    hψ_sub_inv_sm := hψ_sub_inv_sm
    f_rad := f_rad
    M_f := f_rad w_max
    hfrad_ab := fun w hw1 hw2 ↦ by
      obtain ⟨hwc, hwU, hflt, hder_f⟩ := hrb_prop w (by linarith) hw2
      have hfm : m_ab ≤ f_rad w := hw_min ⟨hw1, hw2⟩
      have hfp : 0 < f_rad w := by linarith
      have hsm_f : ContDiffAt ℝ ∞ f_rad w := by
        have hsm_Φ1 : ContDiffAt ℝ ∞ (fun z : ℂ ↦ Φ₁_fun (ψ_sub z)) w :=
          (H_twist.symm.contMDiff.contMDiffAt.comp _ (conjD.contMDiff.contMDiffAt.comp _
            (hΦ₀_ψ_sm w hwc hwU).contMDiffAt)).contDiffAt
        exact (contDiffAt_norm (n := ∞) ℝ (norm_pos_iff.mp hfp)).comp w hsm_Φ1
      exact ⟨hfp, hw_max ⟨hw1, hw2⟩, hflt, hsm_f, hder_f⟩
    B_fun := B_fun
    hB_norm := hB_norm
    hB_sm := hB_sm
    hB_inj_d := hB_inj_d
    hB_injOn := hB_bij.injOn
    hSigma_U₂ := fun x hsig ↦ by
      have hhp : doubleSheetPos x ∈ doubleHpos C := ⟨x, hsig, rfl⟩
      have hΩm := hHpos_sub_Ω hhp
      have hle1 : ‖(Ψ.symm ⟨doubleSheetPos x, hΩm⟩).val‖ ≤ 1 := by
        by_cases hf : doubleSheetPos x ∈ doubleFixSet C
        · exact ((hΨ_eq1 ⟨doubleSheetPos x, hΩm⟩).mpr hf).le
        · exact ((hΨ_lt1 ⟨doubleSheetPos x, hΩm⟩).mpr ⟨hhp, hf⟩).le
      have hx0 : x ∈ U₀ := ⟨⟨doubleSheetPos x, hΩm⟩,
        ⟨Ψ.symm ⟨doubleSheetPos x, hΩm⟩, lt_of_le_of_lt hle1 (by linarith [hε₁_pos]), Ψ.apply_symm_apply _⟩, rfl⟩
      have hn := hΦ₁_norm ⟨x, hx0⟩
      have hΦ0 : (Φ₀ ⟨x, hx0⟩).val = (Ψ.symm ⟨doubleSheetPos x, hΩm⟩).val := dite_eq_left hΩm
      exact ⟨hx0, by change ‖(Φ₁ ⟨x, hx0⟩).val‖ < 1 + ε₂; rw [hn, hΦ0]; linarith⟩
    hcollar_U₂ := fun w hw hwle ↦ by
      by_cases h32 : ‖w‖ ≤ 3 / 2
      · have hsig : C.ψ w ∈ C.SigmaBar :=
          (show C.ψ w ∈ C.SigmaBar ∩ C.ψ '' collarAnnulus by
            rw [C.hψ_inter]; exact ⟨w, ⟨hw.1, h32⟩, rfl⟩).1
        have hhp : doubleSheetPos ⟨C.ψ w, C.hψ_maps hw⟩ ∈ doubleHpos C := ⟨⟨C.ψ w, C.hψ_maps hw⟩, hsig, rfl⟩
        have hΩm := hHpos_sub_Ω hhp
        have hle1 : ‖(Ψ.symm ⟨doubleSheetPos ⟨C.ψ w, C.hψ_maps hw⟩, hΩm⟩).val‖ ≤ 1 := by
          by_cases hf : doubleSheetPos ⟨C.ψ w, C.hψ_maps hw⟩ ∈ doubleFixSet C
          · exact ((hΨ_eq1 ⟨doubleSheetPos ⟨C.ψ w, C.hψ_maps hw⟩, hΩm⟩).mpr hf).le
          · exact ((hΨ_lt1 ⟨doubleSheetPos ⟨C.ψ w, C.hψ_maps hw⟩, hΩm⟩).mpr ⟨hhp, hf⟩).le
        have hx0 : (⟨C.ψ w, C.hψ_maps hw⟩ : ↥C.U) ∈ U₀ := ⟨⟨doubleSheetPos ⟨C.ψ w, C.hψ_maps hw⟩, hΩm⟩,
          ⟨Ψ.symm ⟨doubleSheetPos ⟨C.ψ w, C.hψ_maps hw⟩, hΩm⟩, lt_of_le_of_lt hle1 (by linarith [hε₁_pos]), Ψ.apply_symm_apply _⟩, rfl⟩
        have hn := hΦ₁_norm ⟨⟨C.ψ w, C.hψ_maps hw⟩, hx0⟩
        have hΦ0 : (Φ₀ ⟨⟨C.ψ w, C.hψ_maps hw⟩, hx0⟩).val = (Ψ.symm ⟨doubleSheetPos ⟨C.ψ w, C.hψ_maps hw⟩, hΩm⟩).val := dite_eq_left hΩm
        have heq_ψ : ψ_sub w = ⟨C.ψ w, C.hψ_maps hw⟩ := Subtype.ext (by dsimp only [ψ_sub]; rw [dite_eq_left hw])
        rw [heq_ψ]; exact ⟨hx0, by change ‖(Φ₁ ⟨⟨C.ψ w, C.hψ_maps hw⟩, hx0⟩).val‖ < 1 + ε₂; rw [hn, hΦ0]; linarith⟩
      · obtain ⟨_, hwU, hflt, _⟩ := hrb_prop w (by linarith) hwle
        exact ⟨hwU, hflt⟩
    hB_align := hB_align
    h0_in_core := by
      have hxp_U : ¬ ∃ w ∈ collarAnnulus, r_a ≤ ‖w‖ ∧ (doubleSheetPos_inv S.xPos).val = C.ψ w := fun ⟨w, hw, _, hwx⟩ ↦ by
        have hdp : doubleSheetPos (doubleSheetPos_inv S.xPos) = S.xPos :=
          doubleSheetPos_doubleSheetPos_inv (hHpos_sub_range (xPos_mem_doubleHpos_diff_fix S).1)
        exact S.hxPos_not_collar w hw (by
          have hsub : doubleSheetPos_inv S.xPos = ⟨C.ψ w, C.hψ_maps hw⟩ := Subtype.ext hwx
          rw [← hdp, hsub]; rfl)
      have hxp_val : Φ₁_fun (doubleSheetPos_inv S.xPos) = 0 := by
        have hdp : doubleSheetPos (doubleSheetPos_inv S.xPos) = S.xPos :=
          doubleSheetPos_doubleSheetPos_inv (hHpos_sub_range (xPos_mem_doubleHpos_diff_fix S).1)
        have h0 : Φ₀_fun (doubleSheetPos_inv S.xPos) = 0 := by
          have hxΩ : doubleSheetPos (doubleSheetPos_inv S.xPos) ∈ Ω := by
            rw [hdp]; exact hHpos_sub_Ω (xPos_mem_doubleHpos_diff_fix S).1
          dsimp only [Φ₀_fun]; rw [dite_eq_left hxΩ]
          have hsub : (⟨doubleSheetPos (doubleSheetPos_inv S.xPos), hxΩ⟩ : ↥Ω) = Ψ ⟨0, by simp [Real.exp_pos]⟩ :=
            Subtype.ext (hdp.trans hΨ_zero.symm)
          have h1 := congrArg (fun p : ↥Ω ↦ (Ψ.symm p).val) hsub
          exact h1.trans (congrArg Subtype.val (Ψ.symm_apply_apply _))
        have hconj0 : conjD 0 = 0 := by
          dsimp only [conjD]; cases rev
          · rfl
          · exact map_zero Complex.conjCLE
        dsimp only [Φ₁_fun]; rw [h0, hconj0]
        have hH0 : H_twist 0 = 0 := by
          have := hH_norm 0; rw [norm_zero] at this; exact norm_eq_zero.mp this
        exact H_twist.injective (by
          change H_twist (H_twist.symm 0) = H_twist 0
          rw [H_twist.apply_symm_apply, hH0])
      refine ⟨doubleSheetPos_inv S.xPos, hxp_U, ?_⟩
      dsimp only [B_fun]; rw [hxp_val, ite_eq_left (by simp; dsimp [t₁]; linarith)]
  }⟩

private noncomputable def radialGlueFn (f_rad : ℂ → ℝ) (lam_sc r_a r_b : ℝ) (w : ℂ) : ℝ :=
  let r_c : ℝ := r_a + (r_b - r_a) / 4
  let r_d : ℝ := r_a + 3 * (r_b - r_a) / 4
  if ‖w‖ ≤ r_c then lam_sc * f_rad w
  else if r_d ≤ ‖w‖ then ‖w‖
  else (1 - smoothRamp r_c r_d ‖w‖) * (lam_sc * f_rad w) + smoothRamp r_c r_d ‖w‖ * ‖w‖

private theorem radialGlueFn_eq_of_le (f_rad : ℂ → ℝ) (lam_sc r_a r_b : ℝ) {w : ℂ}
    (hw : ‖w‖ ≤ r_a + (r_b - r_a) / 4) :
    radialGlueFn f_rad lam_sc r_a r_b w = lam_sc * f_rad w := by
  dsimp only [radialGlueFn]; exact ite_eq_left hw

private theorem radialGlueFn_eq_norm_of_ge (f_rad : ℂ → ℝ) (lam_sc r_a r_b : ℝ)
    (hab : r_a < r_b) {w : ℂ} (hw : r_a + 3 * (r_b - r_a) / 4 ≤ ‖w‖) :
    radialGlueFn f_rad lam_sc r_a r_b w = ‖w‖ := by
  dsimp only [radialGlueFn]
  rw [ite_eq_right (by linarith), ite_eq_left hw]

private theorem radialGlueFn_eq_norm_eventually (f_rad : ℂ → ℝ) (lam_sc r_a r_b : ℝ)
    (hab : r_a < r_b) {w : ℂ} (hw : r_a + 3 * (r_b - r_a) / 4 < ‖w‖) :
    radialGlueFn f_rad lam_sc r_a r_b =ᶠ[𝓝 w] fun z : ℂ ↦ ‖z‖ := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hw] with z hz
  exact radialGlueFn_eq_norm_of_ge f_rad lam_sc r_a r_b hab hz.le

private theorem radialGlueFn_on_collar
    {f_rad : ℂ → ℝ} {lam_sc r_a r_b : ℝ}
    (hlam_pos : 0 < lam_sc) (hra_lo : 3 / 2 < r_a) (hra_lt_rb : r_a < r_b) (hrb_hi : r_b < 7 / 4)
    {w : ℂ} (hw1 : r_a ≤ ‖w‖) (hw2 : ‖w‖ ≤ r_b)
    (hfp : 0 < f_rad w) (hlam_lt_w : lam_sc * f_rad w < ‖w‖)
    (hsm_f : ContDiffAt ℝ ∞ f_rad w)
    (hder_f : 0 < fderiv ℝ f_rad w (((1 / ‖w‖ : ℝ) : ℂ) * w)) :
    let R := radialGlueFn f_rad lam_sc r_a r_b
    0 < R w ∧ R w < 9 / 4 ∧ ContDiffAt ℝ ∞ R w ∧
    0 < fderiv ℝ R w (((1 / ‖w‖ : ℝ) : ℂ) * w) := by
  set r_c : ℝ := r_a + (r_b - r_a) / 4
  set r_d : ℝ := r_a + 3 * (r_b - r_a) / 4
  have hrc_lt_rd : r_c < r_d := by dsimp [r_c, r_d]; linarith
  set s₂ : ℝ → ℝ := smoothRamp r_c r_d
  have hR_eq_all : ∀ z : ℂ, radialGlueFn f_rad lam_sc r_a r_b z =
      (1 - s₂ ‖z‖) * (lam_sc * f_rad z) + s₂ ‖z‖ * ‖z‖ := fun z ↦ by
    dsimp only [radialGlueFn]; split_ifs with h1 h2
    · change _ = (1 - smoothRamp r_c r_d ‖z‖) * _ + smoothRamp r_c r_d ‖z‖ * _
      rw [smoothRamp_eq_zero hrc_lt_rd h1]; ring
    · change _ = (1 - smoothRamp r_c r_d ‖z‖) * _ + smoothRamp r_c r_d ‖z‖ * _
      rw [smoothRamp_eq_one hrc_lt_rd h2]; ring
    · rfl
  have hs0 := (smoothRamp_mem_Icc r_c r_d ‖w‖).1
  have hs1 := (smoothRamp_mem_Icc r_c r_d ‖w‖).2
  have hR_pos : 0 < radialGlueFn f_rad lam_sc r_a r_b w := by
    rw [hR_eq_all w]; nlinarith [mul_pos hlam_pos hfp]
  have hR_lt : radialGlueFn f_rad lam_sc r_a r_b w < 9 / 4 := by
    rw [hR_eq_all w]; nlinarith
  have hnw_ne : w ≠ 0 := norm_pos_iff.mp (by linarith)
  have hsm_n : ContDiffAt ℝ ∞ (fun z : ℂ ↦ ‖z‖) w := contDiffAt_norm (n := ∞) ℝ hnw_ne
  have hsm_s : ContDiffAt ℝ ∞ (fun z : ℂ ↦ s₂ ‖z‖) w := (contDiff_smoothRamp r_c r_d).contDiffAt.comp w hsm_n
  have hsm_R : ContDiffAt ℝ ∞ (radialGlueFn f_rad lam_sc r_a r_b) w :=
    (((contDiffAt_const.sub hsm_s).mul (contDiffAt_const.mul hsm_f)).add (hsm_s.mul hsm_n)).congr_of_eventuallyEq
      (Eventually.of_forall hR_eq_all)
  have hder_R : 0 < fderiv ℝ (radialGlueFn f_rad lam_sc r_a r_b) w (((1 / ‖w‖ : ℝ) : ℂ) * w) := by
    have hlin : HasDerivAt (fun t : ℝ ↦ w + ((t / ‖w‖ : ℝ) : ℂ) * w) (((1 / ‖w‖ : ℝ) : ℂ) * w) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).div_const ‖w‖).ofReal_comp.mul_const w).const_add w
      simpa using this
    have hn_line : ∀ᶠ t in 𝓝 (0 : ℝ), ‖w + ((t / ‖w‖ : ℝ) : ℂ) * w‖ = ‖w‖ + t := by
      filter_upwards [isOpen_Ioi.mem_nhds (show (0 : ℝ) ∈ Set.Ioi (-‖w‖) by show -‖w‖ < 0; linarith [hra_lo])] with t ht
      have ht_nn : 0 ≤ 1 + t / ‖w‖ := by
        have hsum : 0 < ‖w‖ + t := by linarith [Set.mem_Ioi.mp ht]
        have hpos_w : 0 < ‖w‖ := by linarith
        rw [show 1 + t / ‖w‖ = (‖w‖ + t) / ‖w‖ by field_simp [hpos_w.ne']]
        exact div_nonneg hsum.le hpos_w.le
      rw [show w + ((t / ‖w‖ : ℝ) : ℂ) * w = ((1 + t / ‖w‖ : ℝ) : ℂ) * w by push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_nn]
      field_simp [(by linarith : ‖w‖ ≠ 0)]
    have hd_R_line : HasDerivAt (fun t : ℝ ↦ radialGlueFn f_rad lam_sc r_a r_b (w + ((t / ‖w‖ : ℝ) : ℂ) * w))
        (fderiv ℝ (radialGlueFn f_rad lam_sc r_a r_b) w (((1 / ‖w‖ : ℝ) : ℂ) * w)) 0 := by
      have hfd : HasFDerivAt (radialGlueFn f_rad lam_sc r_a r_b)
          (fderiv ℝ (radialGlueFn f_rad lam_sc r_a r_b) w) (w + (((0 : ℝ) / ‖w‖ : ℝ) : ℂ) * w) := by
        simpa using (hsm_R.differentiableAt (by simp)).hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt (l := radialGlueFn f_rad lam_sc r_a r_b) 0 hfd hlin
    have hd_f_line : HasDerivAt (fun t : ℝ ↦ f_rad (w + ((t / ‖w‖ : ℝ) : ℂ) * w))
        (fderiv ℝ f_rad w (((1 / ‖w‖ : ℝ) : ℂ) * w)) 0 := by
      have hfd : HasFDerivAt f_rad (fderiv ℝ f_rad w) (w + (((0 : ℝ) / ‖w‖ : ℝ) : ℂ) * w) := by
        simpa using (hsm_f.differentiableAt (by simp)).hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt (l := f_rad) 0 hfd hlin
    have hd_s_line : HasDerivAt (fun t : ℝ ↦ s₂ (‖w‖ + t)) (deriv s₂ ‖w‖) 0 := by
      have hds : HasDerivAt s₂ (deriv s₂ ‖w‖) (‖w‖ + id (0 : ℝ)) := by
        simpa using ((contDiff_smoothRamp r_c r_d).differentiable (by simp) ‖w‖).hasDerivAt
      have h1 := hds.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add ‖w‖)
      rwa [mul_one] at h1
    have hev_line : (fun t : ℝ ↦ radialGlueFn f_rad lam_sc r_a r_b (w + ((t / ‖w‖ : ℝ) : ℂ) * w)) =ᶠ[𝓝 (0 : ℝ)]
        fun t ↦ (1 - s₂ (‖w‖ + t)) * (lam_sc * f_rad (w + ((t / ‖w‖ : ℝ) : ℂ) * w)) +
          s₂ (‖w‖ + t) * (‖w‖ + t) := by
      filter_upwards [hn_line] with t ht
      rw [hR_eq_all, ht]
    have hd_expr := ((hasDerivAt_const 0 1 |>.sub hd_s_line).mul (hd_f_line.const_mul lam_sc)).add
      (hd_s_line.mul ((hasDerivAt_id 0).const_add ‖w‖))
    rw [(hd_R_line.congr_of_eventuallyEq hev_line.symm).unique hd_expr]
    have hsd_nn : 0 ≤ deriv s₂ ‖w‖ := deriv_smoothRamp_nonneg hrc_lt_rd ‖w‖
    simp only [id_eq, add_zero, mul_one, zero_sub]
    have hs0' : 0 ≤ s₂ ‖w‖ := hs0
    have hs1' : s₂ ‖w‖ ≤ 1 := hs1
    have hterm1 : 0 < (1 - s₂ ‖w‖) * (lam_sc * fderiv ℝ f_rad w (((1 / ‖w‖ : ℝ) : ℂ) * w)) + s₂ ‖w‖ := by
      by_cases hs : s₂ ‖w‖ = 0
      · rw [hs]; linarith [mul_pos hlam_pos hder_f]
      · have hsp : 0 < s₂ ‖w‖ := lt_of_le_of_ne hs0' (Ne.symm hs)
        have hnn : 0 ≤ (1 - s₂ ‖w‖) * (lam_sc * fderiv ℝ f_rad w (((1 / ‖w‖ : ℝ) : ℂ) * w)) :=
          mul_nonneg (sub_nonneg.mpr hs1') (mul_pos hlam_pos hder_f).le
        linarith
    have hterm2 : 0 ≤ deriv s₂ ‖w‖ * (‖w‖ - lam_sc * f_rad w) :=
      mul_nonneg hsd_nn (sub_nonneg.mpr hlam_lt_w.le)
    have hsum : -deriv s₂ ‖w‖ * (lam_sc * f_rad w) +
        (1 - s₂ ‖w‖) * (lam_sc * fderiv ℝ f_rad w (((1 / ‖w‖ : ℝ) : ℂ) * w)) +
        (deriv s₂ ‖w‖ * ‖w‖ + s₂ ‖w‖) =
        ((1 - s₂ ‖w‖) * (lam_sc * fderiv ℝ f_rad w (((1 / ‖w‖ : ℝ) : ℂ) * w)) + s₂ ‖w‖) +
        deriv s₂ ‖w‖ * (‖w‖ - lam_sc * f_rad w) := by ring
    have hpos_rhs : 0 < -deriv s₂ ‖w‖ * (lam_sc * f_rad w) +
        (1 - s₂ ‖w‖) * (lam_sc * fderiv ℝ f_rad w (((1 / ‖w‖ : ℝ) : ℂ) * w)) +
        (deriv s₂ ‖w‖ * ‖w‖ + s₂ ‖w‖) := lt_of_lt_of_le (add_pos_of_pos_of_nonneg hterm1 hterm2) hsum.symm.le
    convert hpos_rhs using 1
    dsimp only [Pi.sub_apply]
    simp only [zero_div, Complex.ofReal_zero, zero_mul, add_zero]
  exact ⟨hR_pos, hR_lt, hsm_R, hder_R⟩

private theorem radialGlueFn_norm_deriv_pos {w : ℂ} (hw : 0 < ‖w‖) :
    0 < fderiv ℝ (fun z : ℂ ↦ ‖z‖) w (((1 / ‖w‖ : ℝ) : ℂ) * w) := by
  have hlin : HasDerivAt (fun t : ℝ ↦ w + ((t / ‖w‖ : ℝ) : ℂ) * w) (((1 / ‖w‖ : ℝ) : ℂ) * w) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).div_const ‖w‖).ofReal_comp.mul_const w).const_add w
  have hev_t : (fun t : ℝ ↦ ‖w + ((t / ‖w‖ : ℝ) : ℂ) * w‖) =ᶠ[𝓝 (0 : ℝ)] fun t ↦ ‖w‖ + t := by
    filter_upwards [isOpen_Ioi.mem_nhds (show (0 : ℝ) ∈ Set.Ioi (-‖w‖) by show -‖w‖ < 0; linarith)] with t ht
    have ht_nn : 0 ≤ 1 + t / ‖w‖ := by
      have hsum : 0 < ‖w‖ + t := by linarith [Set.mem_Ioi.mp ht]
      rw [show 1 + t / ‖w‖ = (‖w‖ + t) / ‖w‖ by field_simp [hw.ne']]
      exact div_nonneg hsum.le hw.le
    rw [show w + ((t / ‖w‖ : ℝ) : ℂ) * w = ((1 + t / ‖w‖ : ℝ) : ℂ) * w by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_nn]
    field_simp [hw.ne']
  have hd : HasDerivAt (fun t : ℝ ↦ ‖w + ((t / ‖w‖ : ℝ) : ℂ) * w‖) 1 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_add ‖w‖).congr_of_eventuallyEq hev_t
  have hfd_n : HasFDerivAt (fun z : ℂ ↦ ‖z‖) (fderiv ℝ (fun z : ℂ ↦ ‖z‖) w)
      (w + (((0 : ℝ) / ‖w‖ : ℝ) : ℂ) * w) := by
    have h0_eq : w + (((0 : ℝ) / ‖w‖ : ℝ) : ℂ) * w = w := by simp
    rw [h0_eq]
    exact ((contDiffAt_norm (n := ∞) ℝ (norm_pos_iff.mp hw)).differentiableAt (by simp)).hasFDerivAt
  rw [(HasFDerivAt.comp_hasDerivAt (l := fun z : ℂ ↦ ‖z‖) 0 hfd_n hlin).unique hd]
  exact one_pos

private theorem radialGlueMap_inj_fderiv
    {R : ℂ → ℝ} {w : ℂ} (hw_pos : 0 < ‖w‖) (hR_pos : 0 < R w)
    (hR_sm : ContDiffAt ℝ ∞ R w)
    (hR_der : 0 < fderiv ℝ R w (((1 / ‖w‖ : ℝ) : ℂ) * w)) :
    Injective (fderiv ℝ (fun z : ℂ ↦ ((R z : ℝ) : ℂ) * (z / ((‖z‖ : ℝ) : ℂ))) w) := by
  let G : ℂ → ℂ := fun z ↦ ((R z : ℝ) : ℂ) * (z / ((‖z‖ : ℝ) : ℂ))
  intro u₁ u₂ h
  have hv₀ : fderiv ℝ G w (u₁ - u₂) = 0 := by rw [map_sub, h, sub_self]
  have hv := hv₀
  suffices u₁ - u₂ = 0 from sub_eq_zero.mp this
  set u := u₁ - u₂
  have hnw_ne : w ≠ 0 := norm_pos_iff.mp hw_pos
  have hwn_ne : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast hw_pos.ne'
  have hα_sm : ContDiffAt ℝ ∞ (fun z : ℂ ↦ R z / ‖z‖) w := by
    have hinv_sm : ContDiffAt ℝ ∞ (fun z : ℂ ↦ ‖z‖⁻¹) w :=
      (contDiffAt_inv ℝ hw_pos.ne').comp w (contDiffAt_norm (n := ∞) ℝ hnw_ne)
    simpa only [div_eq_mul_inv] using hR_sm.mul hinv_sm
  have hG_eq : G = fun z : ℂ ↦ ((R z / ‖z‖ : ℝ) : ℂ) * z := funext fun z ↦ by
    dsimp only [G]; push_cast; ring
  have hfd_G : fderiv ℝ G w u =
      ((fderiv ℝ (fun z : ℂ ↦ R z / ‖z‖) w u : ℝ) : ℂ) * w + ((R w / ‖w‖ : ℝ) : ℂ) * u := by
    rw [hG_eq]
    have hd : HasFDerivAt (fun z : ℂ ↦ ((R z / ‖z‖ : ℝ) : ℂ) * z) _ w :=
      (Complex.ofRealCLM.hasFDerivAt.comp w (hα_sm.differentiableAt (by simp)).hasFDerivAt).mul
        (hasFDerivAt_id w)
    rw [hd.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, Function.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul]
    ring
  rw [hfd_G] at hv
  have hα_pos : 0 < R w / ‖w‖ := div_pos hR_pos hw_pos
  have hu_par : u = (-(fderiv ℝ (fun z : ℂ ↦ R z / ‖z‖) w u) / (R w / ‖w‖)) • w := by
    have hα_ne : ((R w / ‖w‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hα_pos.ne'
    have h1 : ((R w / ‖w‖ : ℝ) : ℂ) * u =
        -(((fderiv ℝ (fun z : ℂ ↦ R z / ‖z‖) w u : ℝ) : ℂ) * w) := by
      rw [add_comm] at hv; exact eq_neg_of_add_eq_zero_left hv
    rw [Complex.real_smul]; apply mul_left_cancel₀ hα_ne
    rw [h1, ← mul_assoc]; push_cast
    have h2 : ((R w : ℝ) : ℂ) / ((‖w‖ : ℝ) : ℂ) *
        (-((fderiv ℝ (fun z : ℂ ↦ R z / ‖z‖) w u : ℝ) : ℂ) / (((R w : ℝ) : ℂ) / ((‖w‖ : ℝ) : ℂ))) =
        -((fderiv ℝ (fun z : ℂ ↦ R z / ‖z‖) w u : ℝ) : ℂ) :=
      mul_div_cancel₀ _ (by simpa [Complex.ofReal_div] using hα_ne)
    rw [h2]; ring
  set c := -(fderiv ℝ (fun z : ℂ ↦ R z / ‖z‖) w u) / (R w / ‖w‖)
  have hc_eq : c * fderiv ℝ R w (((1 / ‖w‖ : ℝ) : ℂ) * w) = 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ w + ((t / ‖w‖ : ℝ) : ℂ) * w) (((1 / ‖w‖ : ℝ) : ℂ) * w) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).div_const ‖w‖).ofReal_comp.mul_const w).const_add w
    have hGw_eq : ∀ᶠ t in 𝓝 (0 : ℝ), G (w + ((t / ‖w‖ : ℝ) : ℂ) * w) =
        ((R (w + ((t / ‖w‖ : ℝ) : ℂ) * w) : ℝ) : ℂ) * (w / ((‖w‖ : ℝ) : ℂ)) := by
      filter_upwards [isOpen_Ioi.mem_nhds (show (0 : ℝ) ∈ Set.Ioi (-‖w‖) by show -‖w‖ < 0; linarith)] with t ht
      dsimp only [G]
      have ht_pos : 0 < 1 + t / ‖w‖ := by
        have hsum : 0 < ‖w‖ + t := by linarith [Set.mem_Ioi.mp ht]
        rw [show 1 + t / ‖w‖ = (‖w‖ + t) / ‖w‖ by field_simp [hw_pos.ne']]
        exact div_pos hsum hw_pos
      have h1 : w + ((t / ‖w‖ : ℝ) : ℂ) * w = ((1 + t / ‖w‖ : ℝ) : ℂ) * w := by push_cast; ring
      have hnorm_eq : ‖w + ((t / ‖w‖ : ℝ) : ℂ) * w‖ = (1 + t / ‖w‖) * ‖w‖ := by
        rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      rw [hnorm_eq, h1]; push_cast
      have hne1 : ((1 + t / ‖w‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ht_pos.ne'
      rw [mul_div_mul_left _ _ (by simpa using hne1)]
    have hfd_Gw : HasFDerivAt (fun z : ℂ ↦ ((R z : ℝ) : ℂ) * (w / ((‖w‖ : ℝ) : ℂ)))
        ((w / ((‖w‖ : ℝ) : ℂ)) • (Complex.ofRealCLM.comp (fderiv ℝ R w)))
        (w + (((0 : ℝ) / ‖w‖ : ℝ) : ℂ) * w) := by
      have h0_eq : w + (((0 : ℝ) / ‖w‖ : ℝ) : ℂ) * w = w := by simp
      rw [h0_eq]
      exact ((Complex.ofRealCLM.hasFDerivAt.comp w (hR_sm.differentiableAt (by simp)).hasFDerivAt).mul_const
        (w / ((‖w‖ : ℝ) : ℂ))).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
    have hd_G := HasFDerivAt.comp_hasDerivAt (l := fun z : ℂ ↦ ((R z : ℝ) : ℂ) * (w / ((‖w‖ : ℝ) : ℂ))) 0 hfd_Gw hlin
    have hfd_dir : fderiv ℝ G w (((1 / ‖w‖ : ℝ) : ℂ) * w) =
        ((fderiv ℝ R w (((1 / ‖w‖ : ℝ) : ℂ) * w) : ℝ) : ℂ) * (w / ((‖w‖ : ℝ) : ℂ)) := by
      have hdG0 : HasDerivAt (fun t : ℝ ↦ G (w + ((t / ‖w‖ : ℝ) : ℂ) * w))
          (fderiv ℝ G w (((1 / ‖w‖ : ℝ) : ℂ) * w)) 0 := by
        have hG_at : DifferentiableAt ℝ G w := by
          rw [hG_eq]; exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp w hα_sm).mul contDiffAt_id).differentiableAt (by simp)
        have hfd_g : HasFDerivAt G (fderiv ℝ G w) (w + (((0 : ℝ) / ‖w‖ : ℝ) : ℂ) * w) := by
          have h0_eq : w + (((0 : ℝ) / ‖w‖ : ℝ) : ℂ) * w = w := by simp
          rw [h0_eq]; exact hG_at.hasFDerivAt
        exact HasFDerivAt.comp_hasDerivAt (l := G) 0 hfd_g hlin
      exact ((hdG0.congr_of_eventuallyEq (Filter.EventuallyEq.symm hGw_eq)).unique hd_G).trans (mul_comm _ _)
    have hsm : fderiv ℝ G w u = ((c * ‖w‖ : ℝ) : ℂ) * fderiv ℝ G w (((1 / ‖w‖ : ℝ) : ℂ) * w) := by
      rw [hu_par, ← Complex.real_smul, ← map_smul]; congr 1
      rw [Complex.real_smul, Complex.real_smul]; push_cast; field_simp [hwn_ne]
    have hv' : (((c * ‖w‖ : ℝ) : ℂ) * ((fderiv ℝ R w (((1 / ‖w‖ : ℝ) : ℂ) * w) : ℝ) : ℂ)) * (w / ((‖w‖ : ℝ) : ℂ)) = 0 := by
      rw [mul_assoc, ← hfd_dir, ← hsm]; exact hv₀
    have hmul0 := (mul_eq_zero.mp hv').resolve_right (div_ne_zero hnw_ne hwn_ne)
    have h0r : c * ‖w‖ * fderiv ℝ R w (((1 / ‖w‖ : ℝ) : ℂ) * w) = 0 := by exact_mod_cast hmul0
    have hcwn : c * ‖w‖ = 0 := (mul_eq_zero.mp h0r).resolve_right hR_der.ne'
    have hc0 : c = 0 := (mul_eq_zero.mp hcwn).resolve_right hw_pos.ne'
    rw [hc0, zero_mul]
  have hc0 : c = 0 := (mul_eq_zero.mp hc_eq).resolve_right hR_der.ne'
  rw [hu_par, hc0, zero_smul]

private theorem inj_mfderiv_const_mul_complex {c : ℝ} (hc : c ≠ 0) (z₀ : ℂ) :
    Injective (mfderiv IC IC (fun z : ℂ ↦ ((c : ℝ) : ℂ) * z) z₀) := by
  rw [mfderiv_eq_fderiv]
  have hd : HasFDerivAt (fun z : ℂ ↦ ((c : ℝ) : ℂ) * z) (c • ContinuousLinearMap.id ℝ ℂ) z₀ := by
    have heq : (fun z : ℂ ↦ ((c : ℝ) : ℂ) * z) = fun z : ℂ ↦ c • z :=
      funext fun _ ↦ (Complex.real_smul).symm
    rw [heq]; exact (hasFDerivAt_id z₀).const_smul c
  intro u₁ u₂ hu; rw [hd.fderiv] at hu; exact smul_right_injective ℂ hc hu

private theorem inj_mfderiv_comp_const_mul
    {X : Type*} [TopologicalSpace X] [ChartedSpace Plane X] [IsManifold IP ∞ X]
    {F Φ₁ : X → ℂ} {B : ℂ → ℂ} {c : ℝ} {x : X}
    (hc : c ≠ 0) (hev : F =ᶠ[𝓝 x] fun y ↦ ((c : ℝ) : ℂ) * B (Φ₁ y))
    (hΦ₁_md : MDifferentiableAt IP IC Φ₁ x) (hΦ₁_inj : Injective (mfderiv IP IC Φ₁ x))
    (hB_md : MDifferentiableAt IC IC B (Φ₁ x)) (hB_inj : Injective (fderiv ℝ B (Φ₁ x))) :
    Injective (mfderiv IP IC F x) := by
  rw [Filter.EventuallyEq.mfderiv_eq hev]
  have hmul_md : MDifferentiableAt IC IC (fun z : ℂ ↦ ((c : ℝ) : ℂ) * z) (B (Φ₁ x)) :=
    ((contDiff_const.mul contDiff_id : ContDiff ℝ ∞ (fun z : ℂ ↦ ((c : ℝ) : ℂ) * z)).contMDiff.contMDiffAt).mdifferentiableAt (by simp)
  have hmul_inj := inj_mfderiv_const_mul_complex hc (B (Φ₁ x))
  have hB_inj_m : Injective (mfderiv IC IC B (Φ₁ x)) := by rwa [mfderiv_eq_fderiv]
  have hcomp_inj : Injective (mfderiv IP IC ((fun z : ℂ ↦ ((c : ℝ) : ℂ) * z) ∘ (B ∘ Φ₁)) x) := by
    rw [mfderiv_comp x hmul_md (hB_md.comp x hΦ₁_md), mfderiv_comp x hB_md hΦ₁_md]
    exact hmul_inj.comp (hB_inj_m.comp hΦ₁_inj)
  exact (tangentSpaceCast IC (((c : ℝ) : ℂ) * B (Φ₁ x)) (F x)).injective.comp hcomp_inj

private theorem isOpen_image_of_contMDiff_inj_mfderiv
    {X : Type*} [TopologicalSpace X] [ChartedSpace Plane X] [IsManifold IP ∞ X]
    {U : Set X} {F : X → ℂ} (hU_open : IsOpen U) (hF_sm : ContMDiff IP IC ∞ F)
    (hF_inj : ∀ x ∈ U, Injective (mfderiv IP IC F x)) :
    IsOpen (F '' U) := by
  rw [isOpen_iff_mem_nhds]; rintro _ ⟨x, hx, rfl⟩
  let c := chartAt Plane x
  let e := c.trans Complex.equivRealProdCLM.symm.toHomeomorph.toOpenPartialHomeomorph
  have hxe : x ∈ e.source := ⟨mem_chart_source _ _, mem_univ _⟩
  let G := F ∘ e.symm
  have hsymm_sm : ContMDiffAt IC IP ∞ e.symm (e x) := by
    have h1 : ContMDiffAt IP IP ∞ c.symm (Complex.equivRealProdCLM (e x)) :=
      (contMDiffOn_chart_symm (I := IP) (n := ∞) (x := x)).contMDiffAt (c.open_target.mem_nhds (by
        have hce : Complex.equivRealProdCLM (e x) = c x := Complex.equivRealProdCLM.apply_symm_apply _
        rw [hce]; exact c.map_source (mem_chart_source _ _)))
    have h2 : ContMDiffAt IC IP ∞ (fun z : ℂ ↦ Complex.equivRealProdCLM z) (e x) :=
      Complex.equivRealProdCLM.contDiff.contMDiff.contMDiffAt
    exact h1.comp (e x) h2
  have hto_sm : ContMDiffAt IP IC ∞ e x := by
    have h1 : ContMDiffAt IP IP ∞ c x :=
      (contMDiffOn_chart (I := IP) (n := ∞) (x := x)).contMDiffAt (c.open_source.mem_nhds (mem_chart_source _ _))
    have h2 : ContMDiffAt IP IC ∞ (fun p : Plane ↦ Complex.equivRealProdCLM.symm p) (c x) :=
      Complex.equivRealProdCLM.symm.contDiff.contMDiff.contMDiffAt
    exact h2.comp x h1
  have hG_sm : ContDiffAt ℝ ∞ G (e x) :=
    ((hF_sm.contMDiffAt (x := e.symm (e x))).comp (e x) hsymm_sm).contDiffAt
  have hG_inj : Injective (fderiv ℝ G (e x)) := fun v₁ v₂ h ↦ by
    have hd_symm := hsymm_sm.mdifferentiableAt (by simp)
    have hx_e : e.symm (e x) = x := e.left_inv hxe
    have hd_F : MDifferentiableAt IP IC F (e.symm (e x)) := hF_sm.contMDiffAt.mdifferentiableAt (by simp)
    have hd_to : MDifferentiableAt IP IC e (e.symm (e x)) := by
      rw [hx_e]; exact hto_sm.mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp (e x) hd_F hd_symm
    have h1 : mfderiv IP IC F (e.symm (e x)) (mfderiv IC IP e.symm (e x) v₁) =
        mfderiv IP IC F (e.symm (e x)) (mfderiv IC IP e.symm (e x) v₂) := by
      have hcomp_v : ∀ v : TangentSpace IC (e x),
          mfderiv IP IC F (e.symm (e x)) (mfderiv IC IP e.symm (e x) v) = fderiv ℝ G (e x) v := fun v ↦ by
        have := congrFun (congrArg DFunLike.coe hcomp) v
        rw [mfderiv_eq_fderiv] at this
        exact this.symm
      rw [hcomp_v v₁, hcomp_v v₂]; exact h
    have h2 : mfderiv IC IP e.symm (e x) v₁ = mfderiv IC IP e.symm (e x) v₂ :=
      hF_inj (e.symm (e x)) (hx_e.symm ▸ hx) h1
    have hcomp_id := mfderiv_comp (e x) hd_to hd_symm
    have hid : e ∘ e.symm =ᶠ[𝓝 (e x)] id := by
      filter_upwards [e.open_target.mem_nhds (e.map_source hxe)] with z hz; exact e.right_inv hz
    have heq_id : ∀ v, mfderiv IP IC e (e.symm (e x)) (mfderiv IC IP e.symm (e x) v) = v := fun v ↦ by
      have := congrFun (congrArg DFunLike.coe hcomp_id) v
      rw [Filter.EventuallyEq.mfderiv_eq hid, mfderiv_id] at this; exact this.symm
    rw [← heq_id v₁, ← heq_id v₂, h2]
  let L : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective (fderiv ℝ G (e x)).toLinearMap
    ⟨hG_inj, LinearMap.injective_iff_surjective.mp hG_inj⟩).toContinuousLinearEquiv
  have hL_eq : (L : ℂ →L[ℝ] ℂ) = fderiv ℝ G (e x) := ContinuousLinearMap.ext fun _ ↦ rfl
  have hfd : HasFDerivAt G (L : ℂ →L[ℝ] ℂ) (e x) := hL_eq ▸ (hG_sm.differentiableAt (by simp)).hasFDerivAt
  have hsfd := hG_sm.hasStrictFDerivAt hfd (by simp)
  let hloc := hsfd.toOpenPartialHomeomorph G
  have hopen : IsOpen (hloc.target ∩ hloc.symm ⁻¹' (e.target ∩ e.symm ⁻¹' U)) :=
    hloc.continuousOn_symm.isOpen_inter_preimage hloc.open_target
      (e.continuousOn_symm.isOpen_inter_preimage e.open_target hU_open)
  have hx_e : e.symm (e x) = x := e.left_inv hxe
  have hFx : hloc (e x) = F x := by change F (e.symm (e x)) = F x; rw [hx_e]
  have hmem : F x ∈ hloc.target ∩ hloc.symm ⁻¹' (e.target ∩ e.symm ⁻¹' U) := by
    rw [← hFx]
    refine ⟨hloc.map_source hsfd.mem_toOpenPartialHomeomorph_source, ?_⟩
    rw [mem_preimage, show hloc.symm (hloc (e x)) = e x from hloc.left_inv hsfd.mem_toOpenPartialHomeomorph_source]
    exact ⟨e.map_source hxe, by rw [mem_preimage, hx_e]; exact hx⟩
  filter_upwards [hopen.mem_nhds hmem] with z hz
  exact ⟨e.symm (hloc.symm z), hz.2.2, hloc.right_inv hz.1⟩

private theorem mem_iff_ray_lt_of_frontier_subset
    {f_rad : ℂ → ℝ} {lam_sc r_a : ℝ} {Im_in : Set ℂ}
    (hlam_pos : 0 < lam_sc) (hra_pos : 0 < r_a)
    (hf_pos : ∀ w : ℂ, ‖w‖ = r_a → 0 < f_rad w)
    (hf_sm : ∀ w : ℂ, ‖w‖ = r_a → ContDiffAt ℝ ∞ f_rad w)
    (hIm_open : IsOpen Im_in)
    (hfront : frontier Im_in ⊆ {z : ℂ | z ≠ 0 ∧ ‖z‖ = lam_sc * f_rad (((r_a / ‖z‖ : ℝ) : ℂ) * z)})
    (h0_in : (0 : ℂ) ∈ Im_in) (h2_out : ((2 : ℝ) : ℂ) ∉ Im_in)
    (h2_gt : lam_sc * f_rad (((r_a / ‖((2 : ℝ) : ℂ)‖ : ℝ) : ℂ) * ((2 : ℝ) : ℂ)) < 2) :
    ∀ z : ℂ, z ∈ Im_in ↔ z = 0 ∨ ‖z‖ < lam_sc * f_rad (((r_a / ‖z‖ : ℝ) : ℂ) * z) := by
  let S_in : Set ℂ := {z | z = 0 ∨ ‖z‖ < lam_sc * f_rad (((r_a / ‖z‖ : ℝ) : ℂ) * z)}
  let Γ : Set ℂ := {z | z ≠ 0 ∧ ‖z‖ = lam_sc * f_rad (((r_a / ‖z‖ : ℝ) : ℂ) * z)}
  let S_out : Set ℂ := {z | z ≠ 0 ∧ lam_sc * f_rad (((r_a / ‖z‖ : ℝ) : ℂ) * z) < ‖z‖}
  have hSin_conn : IsPreconnected S_in := by
    have hstar : StarConvex ℝ (0 : ℂ) S_in := fun z hz a b ha hb hab ↦ by
      rw [smul_zero, zero_add]
      rcases eq_or_lt_of_le hb with rfl | hb_pos
      · simp [S_in]
      · rcases hz with rfl | hlt
        · simp [S_in]
        · by_cases hz0 : z = 0
          · subst hz0; simp [S_in]
          · right
            have hdir : (((r_a / ‖b • z‖ : ℝ) : ℂ) * (b • z)) = ((r_a / ‖z‖ : ℝ) : ℂ) * z := by
              rw [norm_smul, Real.norm_of_nonneg hb_pos.le, Complex.real_smul]; push_cast
              field_simp [(by exact_mod_cast hb_pos.ne' : (b : ℂ) ≠ 0),
                (by exact_mod_cast (norm_pos_iff.mpr hz0).ne' : (‖z‖ : ℂ) ≠ 0)]
            rw [hdir, norm_smul, Real.norm_of_nonneg hb_pos.le]
            have hnn : 0 ≤ lam_sc * f_rad (((r_a / ‖z‖ : ℝ) : ℂ) * z) := le_trans (norm_nonneg z) hlt.le
            have hb1 : b ≤ 1 := by linarith
            nlinarith
    exact (hstar.isPathConnected (Or.inl rfl)).isConnected.isPreconnected
  have hSout_conn : IsPreconnected S_out := by
    have hmap : S_out = (fun p : ℝ × ℂ ↦ ((lam_sc * f_rad (((r_a : ℝ) : ℂ) * p.2) + p.1 : ℝ) : ℂ) * p.2) ''
        (Ioi (0 : ℝ) ×ˢ sphere (0 : ℂ) 1) := by
      ext z; constructor
      · rintro ⟨hz0, hlt⟩
        set u := ((1 / ‖z‖ : ℝ) : ℂ) * z
        have hun : ‖u‖ = 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (norm_pos_iff.mpr hz0).ne']
        have hdir : ((r_a : ℝ) : ℂ) * u = ((r_a / ‖z‖ : ℝ) : ℂ) * z := by dsimp [u]; push_cast; ring
        refine ⟨(‖z‖ - lam_sc * f_rad (((r_a / ‖z‖ : ℝ) : ℂ) * z), u), ⟨sub_pos.mpr hlt, mem_sphere_zero_iff_norm.mpr hun⟩, ?_⟩
        dsimp only; rw [hdir]; simp only [add_sub_cancel]; dsimp [u]; push_cast
        field_simp [(by exact_mod_cast (norm_pos_iff.mpr hz0).ne' : (‖z‖ : ℂ) ≠ 0)]
      · rintro ⟨⟨s, u⟩, ⟨hs, hu⟩, rfl⟩
        have hs' : 0 < s := mem_Ioi.mp hs
        have hun : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
        have hn_u : ‖((r_a : ℝ) : ℂ) * u‖ = r_a := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hra_pos.le, hun, mul_one]
        have hfp := hf_pos _ hn_u
        have hr_pos : 0 < lam_sc * f_rad (((r_a : ℝ) : ℂ) * u) + s := add_pos (mul_pos hlam_pos hfp) hs'
        have hzn : ‖((lam_sc * f_rad (((r_a : ℝ) : ℂ) * u) + s : ℝ) : ℂ) * u‖ =
            lam_sc * f_rad (((r_a : ℝ) : ℂ) * u) + s := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, hun, mul_one]
        have hdir_eq : ((r_a / (lam_sc * f_rad (((r_a : ℝ) : ℂ) * u) + s) : ℝ) : ℂ) *
            (((lam_sc * f_rad (((r_a : ℝ) : ℂ) * u) + s : ℝ) : ℂ) * u) = ((r_a : ℝ) : ℂ) * u := by
          rw [← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hr_pos.ne']
        refine ⟨norm_pos_iff.mp (by dsimp only; rw [hzn]; exact hr_pos), ?_⟩
        dsimp only; rw [hzn, hdir_eq]; linarith
    rw [hmap]
    have hsph_conn : IsPreconnected (sphere (0 : ℂ) 1) := by
      have : sphere (0 : ℂ) 1 = (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)) '' univ := by
        ext u; simp only [mem_sphere_zero_iff_norm, mem_image, mem_univ, true_and]
        exact ⟨fun hu ↦ ⟨Complex.arg u, by have := Complex.norm_mul_exp_arg_mul_I u; rwa [hu, Complex.ofReal_one, one_mul] at this⟩,
          fun ⟨t, ht⟩ ↦ ht ▸ Complex.norm_exp_ofReal_mul_I t⟩
      rw [this]; exact isPreconnected_univ.image _ (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).continuousOn
    exact (isPreconnected_Ioi.prod hsph_conn).image _ fun p hp ↦ by
      have hn_p : ‖((r_a : ℝ) : ℂ) * p.2‖ = r_a := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hra_pos.le, mem_sphere_zero_iff_norm.mp hp.2, mul_one]
      have hcf : ContinuousAt (fun q : ℝ × ℂ ↦ f_rad (((r_a : ℝ) : ℂ) * q.2)) p :=
        ContinuousAt.comp (g := f_rad) (f := fun q : ℝ × ℂ ↦ ((r_a : ℝ) : ℂ) * q.2)
          (hf_sm _ hn_p).continuousAt (continuous_const.mul continuous_snd).continuousAt
      exact ((Complex.continuous_ofReal.continuousAt.comp
        ((continuousAt_const.mul hcf).add continuous_fst.continuousAt)).mul
        continuous_snd.continuousAt).continuousWithinAt
  have h2_Sout : ((2 : ℝ) : ℂ) ∈ S_out :=
    ⟨by norm_num, by rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; simpa using h2_gt⟩
  have hdisj_in : Disjoint S_in Γ := Set.disjoint_left.mpr fun z h1 h2 ↦ by
    rcases h1 with rfl | hlt
    · exact h2.1 rfl
    · linarith [h2.2]
  have hdisj_out : Disjoint S_out Γ := Set.disjoint_left.mpr fun z h1 h2 ↦ by linarith [h1.2, h2.2]
  have hsub_Sin : S_in ⊆ Im_in :=
    hSin_conn.subset_left_of_subset_union hIm_open isClosed_closure.isOpen_compl
      (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 (subset_closure h1))
      (fun z hz ↦ by
        by_cases hm : z ∈ Im_in
        · exact Or.inl hm
        · right; intro hcl
          exact hdisj_in.le_bot ⟨hz, hfront ⟨hcl, by rwa [hIm_open.interior_eq]⟩⟩)
      ⟨0, Or.inl rfl, h0_in⟩
  have hdisj_Sout : Disjoint S_out Im_in := by
    have hsub_compl : S_out ⊆ (closure Im_in)ᶜ :=
      hSout_conn.subset_left_of_subset_union isClosed_closure.isOpen_compl hIm_open
        (Set.disjoint_left.mpr fun _ h1 h2 ↦ h1 (subset_closure h2))
        (fun z hz ↦ by
          by_cases hm : z ∈ Im_in
          · exact Or.inr hm
          · left; intro hcl
            exact hdisj_out.le_bot ⟨hz, hfront ⟨hcl, by rwa [hIm_open.interior_eq]⟩⟩)
        ⟨((2 : ℝ) : ℂ), h2_Sout, fun hcl ↦ by
          by_cases hm : ((2 : ℝ) : ℂ) ∈ Im_in
          · exact h2_out hm
          · exact hdisj_out.le_bot ⟨h2_Sout, hfront ⟨hcl, by rwa [hIm_open.interior_eq]⟩⟩⟩
    exact Set.disjoint_left.mpr fun z hz hm ↦ hsub_compl hz (subset_closure hm)
  intro z; constructor
  · intro hz; by_contra hns
    have hz0 : z ≠ 0 := fun h0 ↦ hns (Or.inl h0)
    have hge : lam_sc * f_rad (((r_a / ‖z‖ : ℝ) : ℂ) * z) ≤ ‖z‖ := not_lt.mp (fun h ↦ hns (Or.inr h))
    rcases hge.lt_or_eq with hgt | heq
    · exact hdisj_Sout.le_bot ⟨⟨hz0, hgt⟩, hz⟩
    · obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hIm_open z hz
      set w := (((‖z‖ + δ / 2) / ‖z‖ : ℝ) : ℂ) * z
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hwn : ‖w‖ = ‖z‖ + δ / 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hz_pos.ne']
      have hw_dist : dist w z < δ := by
        rw [dist_eq_norm, show w - z = ((δ / 2 / ‖z‖ : ℝ) : ℂ) * z by
          dsimp [w]; push_cast
          field_simp [(by exact_mod_cast hz_pos.ne' : (‖z‖ : ℂ) ≠ 0)]; ring,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ hz_pos.ne']
        linarith
      have hdir : ((r_a / (‖z‖ + δ / 2) : ℝ) : ℂ) * w = ((r_a / ‖z‖ : ℝ) : ℂ) * z := by
        dsimp [w]; rw [← mul_assoc, ← Complex.ofReal_mul]
        congr 1; congr 1; field_simp [(by linarith : ‖z‖ + δ / 2 ≠ 0), hz_pos.ne']
      exact hdisj_Sout.le_bot ⟨⟨norm_pos_iff.mp (by linarith), by show _ < ‖w‖; rw [hwn, hdir]; linarith⟩, hball hw_dist⟩
  · exact fun hz ↦ hsub_Sin hz

private structure GluedCollarMap (C : CollaredRegion M) (D : AlignedCollarData C) where
  M_b : ℝ
  hMb_pos : 0 < M_b
  hMf_le : D.M_f ≤ M_b
  h1ε₂_le : 1 + D.ε₂ ≤ M_b
  lam_sc : ℝ
  hlam_eq : lam_sc = D.r_a / (2 * M_b)
  hlam_sc_pos : 0 < lam_sc
  r_c : ℝ
  r_d : ℝ
  hrc_gt : D.r_a < r_c
  hrc_lt_rd : r_c < r_d
  hrd_lt_rb : r_d < D.r_b
  R_rad : ℂ → ℝ
  hR_le : ∀ {w : ℂ}, ‖w‖ ≤ r_c → R_rad w = lam_sc * D.f_rad w
  hR_ge : ∀ {w : ℂ}, r_d ≤ ‖w‖ → R_rad w = ‖w‖
  hR_eq_norm_of_gt : ∀ w : ℂ, r_d < ‖w‖ → R_rad =ᶠ[𝓝 w] fun z : ℂ ↦ ‖z‖
  hR_on_collar : ∀ w : ℂ, D.r_a ≤ ‖w‖ → ‖w‖ ≤ D.r_b →
    0 < R_rad w ∧ R_rad w < 9 / 4 ∧ ContDiffAt ℝ ∞ R_rad w ∧
    0 < fderiv ℝ R_rad w (((1 / ‖w‖ : ℝ) : ℂ) * w)
  F_final : ↥C.U → ℂ
  hF_of_collar : ∀ (x : ↥C.U) (w : ℂ), w ∈ collarAnnulus → D.r_a ≤ ‖w‖ → x.val = C.ψ w →
    F_final x = ((R_rad w : ℝ) : ℂ) * (w / ((‖w‖ : ℝ) : ℂ))
  hF_outer : ∀ (w : ℂ) (hw1 : r_d ≤ ‖w‖) (hw2 : ‖w‖ < 9 / 4),
    F_final ⟨C.ψ w, C.hψ_maps ⟨by linarith [D.hra_lo, hrc_gt, hrc_lt_rd, hw1], hw2⟩⟩ = w
  hF_inner_eq : ∀ x : ↥C.U, (¬ ∃ w ∈ collarAnnulus, r_c < ‖w‖ ∧ x.val = C.ψ w) →
    (x ∈ D.U₀ ∧ ‖D.Φ₁_fun x‖ < 1 + D.ε₂) ∧ F_final x = ((lam_sc : ℝ) : ℂ) * D.B_fun (D.Φ₁_fun x)
  hF_maps : ∀ x : ↥C.U, F_final x ∈ ball (0 : ℂ) (9 / 4)
  hopen_in_of : ∀ r_cut : ℝ, 1 < r_cut → r_cut < 9 / 4 →
    IsOpen {y : ↥C.U | ¬ ∃ z ∈ collarAnnulus, r_cut ≤ ‖z‖ ∧ y.val = C.ψ z}
  hF_sm :
    letI : IsManifold IP ∞ ↥C.U := inferInstanceAs (IsManifold IP ∞ ↥C.uOpen)
    ContMDiff IP IC ∞ F_final
  hF_inj_d :
    letI : IsManifold IP ∞ ↥C.U := inferInstanceAs (IsManifold IP ∞ ↥C.uOpen)
    ∀ x : ↥C.U, Injective (mfderiv IP IC F_final x)

set_option maxHeartbeats 800000 in
private theorem exists_glued_collar_map
    (C : CollaredRegion M) (D : AlignedCollarData C) :
    Nonempty (GluedCollarMap C D) := by
  classical
  let _ : IsManifold IP ∞ ↥C.U := inferInstanceAs (IsManifold IP ∞ ↥C.uOpen)
  let _ : Nonempty ↥C.U := nonempty_collaredRegion_U C
  let ε₁ := D.ε₁; let hε₁_pos := D.hε₁_pos
  let ε₂ := D.ε₂; let hε₂_pos := D.hε₂_pos; let hε₂_lt := D.hε₂_lt
  let r_b := D.r_b; let hrb_lo := D.hrb_lo; let hrb_hi := D.hrb_hi
  let r_a := D.r_a; let hra_lo := D.hra_lo; let hra_lt_rb := D.hra_lt_rb
  let U₀ := D.U₀; let hU₀_open := D.hU₀_open
  let Φ₁_fun := D.Φ₁_fun; let Φ₁_inv := D.Φ₁_inv
  let ψ_sub := D.ψ_sub; let hψ_sub_sm := D.hψ_sub_sm; let hψ_sub_inv_sm := D.hψ_sub_inv_sm
  let f_rad := D.f_rad
  let B_fun := D.B_fun; let hB_norm := D.hB_norm; let hB_sm := D.hB_sm; let hB_inj_d := D.hB_inj_d
  let U₂ : Set ↥C.U := {x ∈ U₀ | ‖Φ₁_fun x‖ < 1 + ε₂}
  let A_fun : ↥C.U → ℂ := fun x ↦ B_fun (Φ₁_fun x)
  have hB_align := D.hB_align
  let M_b : ℝ := max D.M_f (1 + ε₂)
  have hMb_pos : 0 < M_b := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  let lam_sc : ℝ := r_a / (2 * M_b)
  have hlam_sc_pos : 0 < lam_sc := by positivity
  let r_c : ℝ := r_a + (r_b - r_a) / 4
  let r_d : ℝ := r_a + 3 * (r_b - r_a) / 4
  have hrc_gt : r_a < r_c := by dsimp [r_c]; linarith
  have hrc_lt_rd : r_c < r_d := by dsimp [r_c, r_d]; linarith
  have hrd_lt_rb : r_d < r_b := by dsimp [r_d]; linarith
  let R_rad : ℂ → ℝ := radialGlueFn f_rad lam_sc r_a r_b
  have hR_le : ∀ {w : ℂ}, ‖w‖ ≤ r_c → R_rad w = lam_sc * f_rad w := fun hw ↦
    radialGlueFn_eq_of_le f_rad lam_sc r_a r_b hw
  have hR_ge : ∀ {w : ℂ}, r_d ≤ ‖w‖ → R_rad w = ‖w‖ := fun hw ↦
    radialGlueFn_eq_norm_of_ge f_rad lam_sc r_a r_b hra_lt_rb hw
  have hR_eq_norm_of_gt : ∀ w : ℂ, r_d < ‖w‖ → R_rad =ᶠ[𝓝 w] fun z : ℂ ↦ ‖z‖ := fun _ hw ↦
    radialGlueFn_eq_norm_eventually f_rad lam_sc r_a r_b hra_lt_rb hw
  let F_final : ↥C.U → ℂ := fun x ↦
    if h : ∃ w ∈ collarAnnulus, r_a ≤ ‖w‖ ∧ x.val = C.ψ w then
      let w := C.ψ_inv x.val
      ((R_rad w : ℝ) : ℂ) * (w / ((‖w‖ : ℝ) : ℂ))
    else
      ((lam_sc : ℝ) : ℂ) * A_fun x
  have hR_on_collar : ∀ w : ℂ, r_a ≤ ‖w‖ → ‖w‖ ≤ r_b →
      0 < R_rad w ∧
      R_rad w < 9 / 4 ∧
      ContDiffAt ℝ ∞ R_rad w ∧
      0 < fderiv ℝ R_rad w (((1 / ‖w‖ : ℝ) : ℂ) * w) := by
    intro w hw1 hw2
    obtain ⟨hfp, hf_M, _, hsm_f, hder_f⟩ := D.hfrad_ab w hw1 hw2
    have hlam_lt_w : lam_sc * f_rad w < ‖w‖ := by
      have : lam_sc * f_rad w ≤ lam_sc * M_b :=
        mul_le_mul_of_nonneg_left (hf_M.trans (le_max_left _ _)) hlam_sc_pos.le
      have hval : lam_sc * M_b = r_a / 2 := by dsimp [lam_sc]; field_simp [hMb_pos.ne']
      linarith
    exact radialGlueFn_on_collar hlam_sc_pos hra_lo hra_lt_rb hrb_hi hw1 hw2 hfp hlam_lt_w hsm_f hder_f
  have hF_of_collar : ∀ (x : ↥C.U) (w : ℂ), w ∈ collarAnnulus → r_a ≤ ‖w‖ → x.val = C.ψ w →
      F_final x = ((R_rad w : ℝ) : ℂ) * (w / ((‖w‖ : ℝ) : ℂ)) := fun x w hw hge hwx ↦ by
    have hex : ∃ z ∈ collarAnnulus, r_a ≤ ‖z‖ ∧ x.val = C.ψ z := ⟨w, hw, hge, hwx⟩
    dsimp only [F_final]; rw [dite_eq_left hex, hwx, C.hψ_left w hw]
  have hF_outer : ∀ (w : ℂ) (hw1 : r_d ≤ ‖w‖) (hw2 : ‖w‖ < 9 / 4),
      F_final ⟨C.ψ w, C.hψ_maps ⟨by linarith, hw2⟩⟩ = w := by
    intro w hw1 hw2
    have hwc : w ∈ collarAnnulus := ⟨by linarith, hw2⟩
    rw [hF_of_collar _ w hwc (by linarith) rfl, hR_ge hw1,
      mul_div_cancel₀ _ (by exact_mod_cast (by linarith : ‖w‖ ≠ 0))]
  have hF_overlap : ∀ w : ℂ, r_a ≤ ‖w‖ → ‖w‖ ≤ r_c →
      ((R_rad w : ℝ) : ℂ) * (w / ((‖w‖ : ℝ) : ℂ)) = ((lam_sc : ℝ) : ℂ) * A_fun (ψ_sub w) := by
    intro w hw1 hw2
    dsimp only [A_fun, B_fun, Φ₁_fun, ψ_sub]
    rw [hB_align w hw1 (by linarith), hR_le hw2]; push_cast; ring
  have hF_inner_eq : ∀ x : ↥C.U, (¬ ∃ w ∈ collarAnnulus, r_c < ‖w‖ ∧ x.val = C.ψ w) →
      x ∈ U₂ ∧ F_final x = ((lam_sc : ℝ) : ℂ) * A_fun x := by
    intro x hnot
    have hxU₂ : x ∈ U₂ := by
      by_cases hcol : x.val ∈ C.ψ '' collarAnnulus
      · obtain ⟨w, hw, hwx⟩ := hcol
        have hle : ‖w‖ ≤ r_c := by by_contra hgt; exact hnot ⟨w, hw, not_le.mp hgt, hwx.symm⟩
        have hsub : ψ_sub w = x := (D.hψ_sub_eq w hw).trans (Subtype.ext hwx)
        rw [← hsub]; exact D.hcollar_U₂ w hw (by linarith)
      · have hsig : x.val ∈ C.SigmaBar :=
          (show x.val ∈ C.SigmaBar ∪ C.ψ '' collarAnnulus by rw [← C.hψ_cover]; exact x.2).resolve_right hcol
        exact D.hSigma_U₂ x hsig
    refine ⟨hxU₂, ?_⟩
    by_cases h : ∃ w ∈ collarAnnulus, r_a ≤ ‖w‖ ∧ x.val = C.ψ w
    · obtain ⟨w, hw, hw1, hwx⟩ := h
      have hle : ‖w‖ ≤ r_c := by by_contra hgt; exact hnot ⟨w, hw, not_le.mp hgt, hwx⟩
      have hsub : ψ_sub w = x := (D.hψ_sub_eq w hw).trans (Subtype.ext hwx.symm)
      rw [hF_of_collar x w hw hw1 hwx, ← hsub]; exact hF_overlap w hw1 hle
    · dsimp only [F_final]; exact dite_eq_right h
  have hF_maps : ∀ x : ↥C.U, F_final x ∈ ball (0 : ℂ) (9 / 4) := fun x ↦ by
    by_cases h : ∃ w ∈ collarAnnulus, r_a ≤ ‖w‖ ∧ x.val = C.ψ w
    · obtain ⟨w, hw, hw1, hwx⟩ := h
      have hFx := hF_of_collar x w hw hw1 hwx
      rw [mem_ball_zero_iff, hFx, norm_mul, Complex.norm_real, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (by linarith : 0 ≤ ‖w‖), div_self (by linarith : ‖w‖ ≠ 0), mul_one]
      by_cases hle : ‖w‖ ≤ r_b
      · obtain ⟨hRp, hRl, _, _⟩ := hR_on_collar w hw1 hle
        rw [Real.norm_of_nonneg hRp.le]; exact hRl
      · rw [hR_ge (by linarith), Real.norm_of_nonneg (by linarith)]; exact hw.2
    · obtain ⟨hxU₂, hFeq⟩ := hF_inner_eq x (fun ⟨w, hw, hw1, hwx⟩ ↦ h ⟨w, hw, by linarith, hwx⟩)
      rw [mem_ball_zero_iff, hFeq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_sc_pos.le,
        hB_norm]
      have : lam_sc * ‖Φ₁_fun x‖ < lam_sc * (1 + ε₂) := mul_lt_mul_of_pos_left hxU₂.2 hlam_sc_pos
      have : lam_sc * (1 + ε₂) ≤ lam_sc * M_b := mul_le_mul_of_nonneg_left (le_max_right _ _) hlam_sc_pos.le
      have hval : lam_sc * M_b = r_a / 2 := by dsimp [lam_sc]; field_simp [hMb_pos.ne']
      linarith
  -- Smoothness and injectivity of `mfderiv F_final`!
  -- Openness of `{y : ↥C.U | ¬ ∃ z ∈ collarAnnulus, r_cut ≤ ‖z‖ ∧ y.val = C.ψ z}` for any `r_cut ∈ (1, 9/4)`.
  have hopen_in_of : ∀ r_cut : ℝ, 1 < r_cut → r_cut < 9 / 4 →
      IsOpen {y : ↥C.U | ¬ ∃ z ∈ collarAnnulus, r_cut ≤ ‖z‖ ∧ y.val = C.ψ z} := by
    intro r_cut hrc1 hrc2
    rw [isOpen_iff_mem_nhds]
    intro y hy
    by_cases hcol : y.val ∈ C.ψ '' collarAnnulus
    · obtain ⟨z, hz, hyz⟩ := hcol
      have hlt : ‖z‖ < r_cut := by by_contra hge; exact hy ⟨z, hz, not_lt.mp hge, hyz.symm⟩
      have hopen_sub : IsOpen ((fun u : ↥collarAnnulus ↦ (⟨C.ψ u.val, C.hψ_maps u.2⟩ : ↥C.U)) ''
          {u : ↥collarAnnulus | ‖u.val‖ < r_cut}) :=
        C.hψ_emb.isOpenMap _ (isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const)
      refine Filter.mem_of_superset (hopen_sub.mem_nhds ⟨⟨z, hz⟩, hlt, Subtype.ext hyz⟩) ?_
      rintro y' ⟨⟨u, hu⟩, hult, huy'⟩ ⟨u', hu', hge, heq'⟩
      have heq_u : u = u' := congrArg Subtype.val (C.hψ_emb.injective (a₁ := ⟨u, hu⟩) (a₂ := ⟨u', hu'⟩)
        (Subtype.ext ((congrArg Subtype.val huy').trans heq')))
      have hnu : ‖u‖ = ‖u'‖ := congrArg norm heq_u
      change ‖u‖ < r_cut at hult
      linarith
    · let _ : LocallyCompactSpace ↥C.U := ChartedSpace.locallyCompactSpace Plane ↥C.U
      obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds y
      obtain ⟨R, hR_lt, hR_out⟩ := C.hψ_proper (Subtype.val '' K) (hK_comp.image continuous_subtype_val)
        (by rintro _ ⟨u, _, rfl⟩; exact u.2)
      let K_col : Set ℂ := {z : ℂ | r_cut ≤ ‖z‖ ∧ ‖z‖ ≤ max R r_cut}
      have hKc_comp : IsCompact K_col :=
        (isCompact_closedBall (0 : ℂ) (max R r_cut)).of_isClosed_subset
          ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
          (fun _ hz ↦ mem_closedBall_zero_iff.mpr hz.2)
      have hKc_sub : K_col ⊆ collarAnnulus := fun z hz ↦ ⟨by linarith [hz.1], lt_of_le_of_lt hz.2 (max_lt hR_lt hrc2)⟩
      have hcl_im : IsClosed ((fun u : ↥collarAnnulus ↦ (⟨C.ψ u.val, C.hψ_maps u.2⟩ : ↥C.U)) ''
          (Subtype.val ⁻¹' K_col)) :=
        (Topology.IsInducing.subtypeVal.isCompact_iff.mpr (by
          convert hKc_comp; ext z; constructor
          · rintro ⟨⟨u, _⟩, hu, rfl⟩; exact hu
          · intro hz; exact ⟨⟨z, hKc_sub hz⟩, hz, rfl⟩)).image C.hψ_emb.continuous |>.isClosed
      refine Filter.mem_of_superset
        ((isOpen_interior.inter hcl_im.isOpen_compl).mem_nhds
          ⟨mem_interior_iff_mem_nhds.mpr hK_nhds, fun ⟨u, hu, heq⟩ ↦ hy ⟨u.val, u.2, hu.1, (congrArg Subtype.val heq).symm⟩⟩) ?_
      rintro y' ⟨hy'K, hy'nc⟩ ⟨z, hz, hge, heq'⟩
      by_cases hzR : ‖z‖ ≤ max R r_cut
      · exact hy'nc ⟨⟨z, hz⟩, ⟨hge, hzR⟩, Subtype.ext heq'.symm⟩
      · exact hR_out z (by linarith [le_max_left R r_cut]) hz.2 ⟨y', interior_subset hy'K, heq'⟩
  have hF_sm : ContMDiff IP IC ∞ F_final := fun x ↦ by
    by_cases h : ∃ w ∈ collarAnnulus, r_a < ‖w‖ ∧ x.val = C.ψ w
    · obtain ⟨w, hw, hw1, hwx⟩ := h
      have hsub : ψ_sub w = x := (D.hψ_sub_eq w hw).trans (Subtype.ext hwx.symm)
      have hopen_out : IsOpen {y : ↥C.U | ∃ z ∈ collarAnnulus, r_a < ‖z‖ ∧ y.val = C.ψ z} := by
        let A' : Set ↥collarAnnulus := {z | r_a < ‖z.val‖}
        have heq : {y : ↥C.U | ∃ z ∈ collarAnnulus, r_a < ‖z‖ ∧ y.val = C.ψ z} =
            (fun z : ↥collarAnnulus ↦ (⟨C.ψ z.val, C.hψ_maps z.2⟩ : ↥C.U)) '' A' := by
          ext y; simp only [A', mem_image, mem_ofPred_eq, Subtype.exists]
          exact ⟨fun ⟨z, hz, hgt, heq⟩ ↦ ⟨z, hz, hgt, Subtype.ext heq.symm⟩,
            fun ⟨z, hz, hgt, heq⟩ ↦ ⟨z, hz, hgt, (congrArg Subtype.val heq).symm⟩⟩
        rw [heq]; exact C.hψ_emb.isOpenMap _ (isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val))
      have hev : F_final =ᶠ[𝓝 x] fun y ↦ ((R_rad (C.ψ_inv y.val) : ℝ) : ℂ) *
          (C.ψ_inv y.val / ((‖C.ψ_inv y.val‖ : ℝ) : ℂ)) := by
        filter_upwards [hopen_out.mem_nhds ⟨w, hw, hw1, hwx⟩] with y ⟨z, hz, hz1, hyz⟩
        have hex : ∃ u ∈ collarAnnulus, r_a ≤ ‖u‖ ∧ y.val = C.ψ u := ⟨z, hz, hz1.le, hyz⟩
        dsimp only [F_final]; exact dite_eq_left hex
      have hsm_ψi : ContMDiffAt IP IC ∞ (fun y : ↥C.U ↦ C.ψ_inv y.val) x := by
        rw [← hsub]; exact hψ_sub_inv_sm w hw
      have hnw_ne : w ≠ 0 := norm_pos_iff.mp (by linarith)
      have hwn : ‖w‖ ≠ 0 := (by linarith : 0 < ‖w‖).ne'
      have hsm_R : ContDiffAt ℝ ∞ R_rad w := by
        by_cases hle : ‖w‖ ≤ r_b
        · exact (hR_on_collar w hw1.le hle).2.2.1
        · exact (contDiffAt_norm (n := ∞) ℝ hnw_ne).congr_of_eventuallyEq (hR_eq_norm_of_gt w (by linarith))
      have hsm_g : ContDiffAt ℝ ∞ (fun z : ℂ ↦ ((R_rad z : ℝ) : ℂ) * (z / ((‖z‖ : ℝ) : ℂ))) w := by
        have hinv_sm : ContDiffAt ℝ ∞ (fun z : ℂ ↦ (‖z‖ : ℝ)⁻¹) w :=
          (contDiffAt_inv ℝ hwn).comp w (contDiffAt_norm (n := ∞) ℝ hnw_ne)
        have h1 : ContDiffAt ℝ ∞ (fun z : ℂ ↦ ((R_rad z : ℝ) : ℂ) * ((((‖z‖ : ℝ)⁻¹ : ℝ) : ℂ) * z)) w :=
          (Complex.ofRealCLM.contDiff.contDiffAt.comp w hsm_R).mul
            ((Complex.ofRealCLM.contDiff.contDiffAt.comp w hinv_sm).mul contDiffAt_id)
        exact h1.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
          dsimp only; rw [div_eq_inv_mul]; push_cast; ring)
      have hwc_eq : C.ψ_inv x.val = w := by rw [hwx, C.hψ_left w hw]
      exact (hsm_g.contMDiffAt.comp_of_eq hsm_ψi hwc_eq).congr_of_eventuallyEq hev
    · have hopen_in : IsOpen {y : ↥C.U | ¬ ∃ z ∈ collarAnnulus, r_c ≤ ‖z‖ ∧ y.val = C.ψ z} :=
        hopen_in_of r_c (by linarith) (by linarith)
      have hxin : x ∈ {y : ↥C.U | ¬ ∃ z ∈ collarAnnulus, r_c ≤ ‖z‖ ∧ y.val = C.ψ z} := by
        rintro ⟨z, hz, hge, hxz⟩
        by_cases hgt : r_c < ‖z‖
        · exact h ⟨z, hz, by linarith, hxz⟩
        · have heq_rc : ‖z‖ = r_c := le_antisymm (not_lt.mp hgt) hge
          exact h ⟨z, hz, by linarith, hxz⟩
      have hev : F_final =ᶠ[𝓝 x] fun y ↦ ((lam_sc : ℝ) : ℂ) * A_fun y := by
        filter_upwards [hopen_in.mem_nhds hxin] with y hy
        exact (hF_inner_eq y (fun ⟨z, hz, hgt, hyz⟩ ↦ hy ⟨z, hz, hgt.le, hyz⟩)).2
      have hxU₂ := (hF_inner_eq x (fun ⟨z, hz, hgt, hxz⟩ ↦ h ⟨z, hz, by linarith, hxz⟩)).1
      have hsm_Φ1 : ContMDiffAt IP IC ∞ Φ₁_fun x := D.hΦ₁_sm x hxU₂.1
      have hsm_A : ContMDiffAt IP IC ∞ A_fun x :=
        ((hB_sm.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hxU₂.2))).contMDiffAt).comp x hsm_Φ1
      exact (((contDiff_const.mul contDiff_id).contMDiff.contMDiffAt.comp x hsm_A).congr_of_eventuallyEq hev)
  have hF_inj_d : ∀ x : ↥C.U, Injective (mfderiv IP IC F_final x) := by
    intro x
    by_cases h : ∃ w ∈ collarAnnulus, r_a < ‖w‖ ∧ x.val = C.ψ w
    · obtain ⟨w, hw, hw1, hwx⟩ := h
      have hsub : ψ_sub w = x := (D.hψ_sub_eq w hw).trans (Subtype.ext hwx.symm)
      have hnw_ne : w ≠ 0 := norm_pos_iff.mp (by linarith)
      have hR_sm : ContDiffAt ℝ ∞ R_rad w := by
        by_cases hle : ‖w‖ ≤ r_b
        · exact (hR_on_collar w hw1.le hle).2.2.1
        · exact (contDiffAt_norm (n := ∞) ℝ hnw_ne).congr_of_eventuallyEq (hR_eq_norm_of_gt w (by linarith))
      have hR_pos : 0 < R_rad w := by
        by_cases hle : ‖w‖ ≤ r_b
        · exact (hR_on_collar w hw1.le hle).1
        · rw [hR_ge (by linarith)]; linarith
      have hR_der : 0 < fderiv ℝ R_rad w (((1 / ‖w‖ : ℝ) : ℂ) * w) := by
        by_cases hle : ‖w‖ ≤ r_b
        · exact (hR_on_collar w hw1.le hle).2.2.2
        · rw [Filter.EventuallyEq.fderiv_eq (hR_eq_norm_of_gt w (by linarith))]
          exact radialGlueFn_norm_deriv_pos (by linarith)
      let G : ℂ → ℂ := fun z ↦ ((R_rad z : ℝ) : ℂ) * (z / ((‖z‖ : ℝ) : ℂ))
      have hG_inj : Injective (fderiv ℝ G w) :=
        radialGlueMap_inj_fderiv (by linarith) hR_pos hR_sm hR_der
      have hopen_out : IsOpen {y : ↥C.U | ∃ z ∈ collarAnnulus, r_a < ‖z‖ ∧ y.val = C.ψ z} := by
        let A' : Set ↥collarAnnulus := {z | r_a < ‖z.val‖}
        have heq : {y : ↥C.U | ∃ z ∈ collarAnnulus, r_a < ‖z‖ ∧ y.val = C.ψ z} =
            (fun z : ↥collarAnnulus ↦ (⟨C.ψ z.val, C.hψ_maps z.2⟩ : ↥C.U)) '' A' := by
          ext y; simp only [A', mem_image, mem_ofPred_eq, Subtype.exists]
          exact ⟨fun ⟨z, hz, hgt, heq⟩ ↦ ⟨z, hz, hgt, Subtype.ext heq.symm⟩,
            fun ⟨z, hz, hgt, heq⟩ ↦ ⟨z, hz, hgt, (congrArg Subtype.val heq).symm⟩⟩
        rw [heq]; exact C.hψ_emb.isOpenMap _ (isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val))
      have hev : F_final =ᶠ[𝓝 x] G ∘ (fun y : ↥C.U ↦ C.ψ_inv y.val) := by
        filter_upwards [hopen_out.mem_nhds ⟨w, hw, hw1, hwx⟩] with y ⟨z, hz, hz1, hyz⟩
        have hex : ∃ u ∈ collarAnnulus, r_a ≤ ‖u‖ ∧ y.val = C.ψ u := ⟨z, hz, hz1.le, hyz⟩
        dsimp only [F_final, Function.comp_apply, G]; exact dite_eq_left hex
      have hwc_eq : C.ψ_inv x.val = w := by rw [hwx, C.hψ_left w hw]
      have hd_ψi : MDifferentiableAt IP IC (fun y : ↥C.U ↦ C.ψ_inv y.val) x :=
        (by rw [← hsub]; exact hψ_sub_inv_sm w hw : ContMDiffAt IP IC ∞ (fun y : ↥C.U ↦ C.ψ_inv y.val) x).mdifferentiableAt (by simp)
      have hG_sm : MDifferentiableAt IC IC G w := by
        have hα_sm : ContDiffAt ℝ ∞ (fun z : ℂ ↦ R_rad z / ‖z‖) w := by
          have hinv_sm : ContDiffAt ℝ ∞ (fun z : ℂ ↦ ‖z‖⁻¹) w :=
            (contDiffAt_inv ℝ (by linarith : ‖w‖ ≠ 0)).comp w (contDiffAt_norm (n := ∞) ℝ hnw_ne)
          simpa only [div_eq_mul_inv] using hR_sm.mul hinv_sm
        have hG_eq : G = fun z : ℂ ↦ ((R_rad z / ‖z‖ : ℝ) : ℂ) * z := funext fun z ↦ by dsimp [G]; push_cast; ring
        rw [hG_eq]; exact (((Complex.ofRealCLM.contDiff.contDiffAt.comp w hα_sm).mul contDiffAt_id).contMDiffAt).mdifferentiableAt (by simp)
      have hψi_inj : Injective (mfderiv IP IC (fun y : ↥C.U ↦ C.ψ_inv y.val) x) := by
        intro v₁ v₂ h
        have hcomp_id : (ψ_sub ∘ (fun y : ↥C.U ↦ C.ψ_inv y.val)) =ᶠ[𝓝 x] id := by
          filter_upwards [hopen_out.mem_nhds ⟨w, hw, hw1, hwx⟩] with y ⟨z, hz, _, hyz⟩
          dsimp only [Function.comp_apply, ψ_sub, id_eq]
          rw [hyz, C.hψ_left z hz]; exact (D.hψ_sub_eq z hz).trans (Subtype.ext hyz.symm)
        have hc := mfderiv_comp x (by rw [hwc_eq]; exact (hψ_sub_sm.contMDiffAt (isOpen_collarAnnulus.mem_nhds hw)).mdifferentiableAt (by simp)) hd_ψi
        rw [Filter.EventuallyEq.mfderiv_eq hcomp_id, mfderiv_id] at hc
        have h1 := congrFun (congrArg DFunLike.coe hc) v₁
        have h2 := congrFun (congrArg DFunLike.coe hc) v₂
        have hc1 : ∀ v, (mfderiv IC IP ψ_sub (C.ψ_inv x.val) ∘SL mfderiv IP IC (fun x : ↥C.U ↦ C.ψ_inv x.val) x) v =
            mfderiv IC IP ψ_sub (C.ψ_inv x.val) (mfderiv IP IC (fun x : ↥C.U ↦ C.ψ_inv x.val) x v) := fun _ ↦ rfl
        rw [hc1, h, ← hc1] at h1
        exact h1.trans h2.symm
      rw [Filter.EventuallyEq.mfderiv_eq hev, mfderiv_comp x (by rwa [hwc_eq]) hd_ψi, hwc_eq, mfderiv_eq_fderiv]
      exact hG_inj.comp hψi_inj
    · have hnot : ¬ ∃ z ∈ collarAnnulus, r_c < ‖z‖ ∧ x.val = C.ψ z := fun ⟨z, hz, hgt, hxz⟩ ↦
        h ⟨z, hz, by linarith, hxz⟩
      have hxU₂ := (hF_inner_eq x hnot).1
      have hopen_in : IsOpen {y : ↥C.U | ¬ ∃ z ∈ collarAnnulus, r_c ≤ ‖z‖ ∧ y.val = C.ψ z} :=
        hopen_in_of r_c (by linarith) (by linarith)
      have hxin : x ∈ {y : ↥C.U | ¬ ∃ z ∈ collarAnnulus, r_c ≤ ‖z‖ ∧ y.val = C.ψ z} := fun ⟨z, hz, hge, hxz⟩ ↦
        h ⟨z, hz, by linarith, hxz⟩
      have hev : F_final =ᶠ[𝓝 x] fun y ↦ ((lam_sc : ℝ) : ℂ) * B_fun (Φ₁_fun y) := by
        filter_upwards [hopen_in.mem_nhds hxin] with y hy
        exact (hF_inner_eq y (fun ⟨z, hz, hgt, hyz⟩ ↦ hy ⟨z, hz, hgt.le, hyz⟩)).2
      have hΦ1_sm : MDifferentiableAt IP IC Φ₁_fun x := (D.hΦ₁_sm x hxU₂.1).mdifferentiableAt (by simp)
      have hB_md : MDifferentiableAt IC IC B_fun (Φ₁_fun x) :=
        ((hB_sm.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hxU₂.2))).contMDiffAt).mdifferentiableAt (by simp)
      have hΦ1_inj : Injective (mfderiv IP IC Φ₁_fun x) := by
        intro v₁ v₂ h_eq
        have hcomp_id : (Φ₁_inv ∘ Φ₁_fun) =ᶠ[𝓝 x] id := by
          filter_upwards [hU₀_open.mem_nhds hxU₂.1] with y hy
          exact D.hΦ₁_left y hy
        have hinv_md : MDifferentiableAt IC IP Φ₁_inv (Φ₁_fun x) :=
          (D.hΦ₁_inv_sm (Φ₁_fun x) (by linarith [hxU₂.2])).mdifferentiableAt (by simp)
        have hc := mfderiv_comp x hinv_md hΦ1_sm
        rw [Filter.EventuallyEq.mfderiv_eq hcomp_id, mfderiv_id] at hc
        have h1 := congrFun (congrArg DFunLike.coe hc) v₁
        have h2 := congrFun (congrArg DFunLike.coe hc) v₂
        have hc1 : ∀ v, (mfderiv IC IP Φ₁_inv (Φ₁_fun x) ∘SL mfderiv IP IC Φ₁_fun x) v =
            mfderiv IC IP Φ₁_inv (Φ₁_fun x) (mfderiv IP IC Φ₁_fun x v) := fun _ ↦ rfl
        rw [hc1, h_eq, ← hc1] at h1
        exact h1.trans h2.symm
      exact inj_mfderiv_comp_const_mul hlam_sc_pos.ne' hev hΦ1_sm hΦ1_inj hB_md
        (hB_inj_d (Φ₁_fun x) (mem_ball_zero_iff.mpr hxU₂.2))
  exact ⟨{
    M_b := M_b
    hMb_pos := hMb_pos
    hMf_le := le_max_left _ _
    h1ε₂_le := le_max_right _ _
    lam_sc := lam_sc
    hlam_eq := rfl
    hlam_sc_pos := hlam_sc_pos
    r_c := r_c
    r_d := r_d
    hrc_gt := hrc_gt
    hrc_lt_rd := hrc_lt_rd
    hrd_lt_rb := hrd_lt_rb
    R_rad := R_rad
    hR_le := hR_le
    hR_ge := hR_ge
    hR_eq_norm_of_gt := hR_eq_norm_of_gt
    hR_on_collar := hR_on_collar
    F_final := F_final
    hF_of_collar := hF_of_collar
    hF_outer := hF_outer
    hF_inner_eq := hF_inner_eq
    hF_maps := hF_maps
    hopen_in_of := hopen_in_of
    hF_sm := hF_sm
    hF_inj_d := hF_inj_d
  }⟩

set_option maxHeartbeats 800000 in
private theorem exists_glued_ball_diffeomorph_of_map
    (C : CollaredRegion M) (D : AlignedCollarData C) (G : GluedCollarMap C D) :
    letI : ChartedSpace ℂ ↥(Metric.ball (0 : ℂ) (9 / 4)) :=
      TopologicalSpace.Opens.instChartedSpace (s := ⟨Metric.ball (0 : ℂ) (9 / 4), Metric.isOpen_ball⟩)
    ∃ Φ : Diffeomorph IP IC ↥C.U ↥(Metric.ball (0 : ℂ) (9 / 4)) ∞,
      ∀ (w : ℂ) (hw : 2 ≤ ‖w‖ ∧ ‖w‖ < 9 / 4),
        (Φ ⟨C.ψ w, C.hψ_maps ⟨by linarith [hw.1], hw.2⟩⟩).val = w := by
  classical
  let _ : IsManifold IP ∞ ↥C.U := inferInstanceAs (IsManifold IP ∞ ↥C.uOpen)
  let _ : Nonempty ↥C.U := nonempty_collaredRegion_U C
  let _ : ChartedSpace ℂ ↥(Metric.ball (0 : ℂ) (9 / 4)) :=
    TopologicalSpace.Opens.instChartedSpace (s := ⟨Metric.ball (0 : ℂ) (9 / 4), Metric.isOpen_ball⟩)
  let r_a := D.r_a; let r_b := D.r_b; let r_c := G.r_c; let r_d := G.r_d
  let M_b := G.M_b; let lam_sc := G.lam_sc
  let f_rad := D.f_rad; let ψ_sub := D.ψ_sub; let B_fun := D.B_fun; let Φ₁_fun := D.Φ₁_fun
  let A_fun : ↥C.U → ℂ := fun x ↦ B_fun (Φ₁_fun x)
  let R_rad := G.R_rad; let F_final := G.F_final
  have hra_lo := D.hra_lo; have hra_lt_rb := D.hra_lt_rb; have hrb_hi := D.hrb_hi
  have hrc_gt := G.hrc_gt; have hrc_lt_rd := G.hrc_lt_rd; have hrd_lt_rb := G.hrd_lt_rb
  have hMb_pos := G.hMb_pos; have hlam_sc_pos := G.hlam_sc_pos
  have hR_le : ∀ {w : ℂ}, ‖w‖ ≤ r_c → R_rad w = lam_sc * f_rad w := G.hR_le
  have hR_ge : ∀ {w : ℂ}, r_d ≤ ‖w‖ → R_rad w = ‖w‖ := G.hR_ge
  have hR_eq_norm_of_gt := G.hR_eq_norm_of_gt; have hR_on_collar := G.hR_on_collar
  have hF_of_collar : ∀ (x : ↥C.U) (w : ℂ), w ∈ collarAnnulus → r_a ≤ ‖w‖ → x.val = C.ψ w →
      F_final x = ((R_rad w : ℝ) : ℂ) * (w / ((‖w‖ : ℝ) : ℂ)) := G.hF_of_collar
  have hF_outer := G.hF_outer
  have hF_inner_eq : ∀ x : ↥C.U, (¬ ∃ w ∈ collarAnnulus, r_c < ‖w‖ ∧ x.val = C.ψ w) →
      (x ∈ D.U₀ ∧ ‖Φ₁_fun x‖ < 1 + D.ε₂) ∧ F_final x = ((lam_sc : ℝ) : ℂ) * A_fun x := G.hF_inner_eq
  have hF_maps := G.hF_maps
  have hopen_in_of := G.hopen_in_of; have hF_sm := G.hF_sm; have hF_inj_d := G.hF_inj_d
  have hψ_sub_sm := D.hψ_sub_sm; have hB_sm := D.hB_sm; have hB_norm := D.hB_norm
  have hB_align := D.hB_align
  let U₂ : Set ↥C.U := {x ∈ D.U₀ | ‖Φ₁_fun x‖ < 1 + D.ε₂}
  -- Bijectivity of `F_final` onto `ball (0 : ℂ) (9 / 4)` via ray monotonicity and connectedness!
  let U_in_a : Set ↥C.U := {x | ¬ ∃ w ∈ collarAnnulus, r_a ≤ ‖w‖ ∧ x.val = C.ψ w}
  have hS_in_char : ∀ z : ℂ, z ∈ (fun x ↦ ((lam_sc : ℝ) : ℂ) * A_fun x) '' U_in_a ↔
      z = 0 ∨ ‖z‖ < lam_sc * f_rad (((r_a / ‖z‖ : ℝ) : ℂ) * z) := by
    let Γ : Set ℂ := {z | z ≠ 0 ∧ ‖z‖ = lam_sc * f_rad (((r_a / ‖z‖ : ℝ) : ℂ) * z)}
    let Im_in : Set ℂ := (fun x ↦ ((lam_sc : ℝ) : ℂ) * A_fun x) '' U_in_a
    have hUina_open : IsOpen U_in_a := hopen_in_of r_a (by linarith) (by linarith)
    have hIm_isOpen : IsOpen Im_in := by
      have h1 := isOpen_image_of_contMDiff_inj_mfderiv hUina_open hF_sm (fun x _ ↦ hF_inj_d x)
      have heq : F_final '' U_in_a = Im_in := image_congr fun y hy ↦
        (hF_inner_eq y (fun ⟨w, hw, hgt, hwy⟩ ↦ hy ⟨w, hw, by linarith, hwy⟩)).2
      rwa [← heq]
    have hfront : frontier Im_in ⊆ Γ := by
      -- `cl(U_in_a) = U_in_a ∪ C.ψ '' sphere 0 r_a` is compact, so `cl(Im_in) = Im_in ∪ Γ`!
      let clU : Set ↥C.U := U_in_a ∪ (fun w : ℂ ↦ ψ_sub w) '' sphere (0 : ℂ) r_a
      have hclU_comp : IsCompact clU := by
        have hsig_sub : {x : ↥C.U | x.val ∈ C.SigmaBar} ⊆ clU := fun x hx ↦ by
          by_cases h : ∃ w ∈ collarAnnulus, r_a ≤ ‖w‖ ∧ x.val = C.ψ w
          · obtain ⟨w, hw, hge, hwx⟩ := h
            have hle : ‖w‖ ≤ 3 / 2 := by
              have hmem : C.ψ w ∈ C.SigmaBar ∩ C.ψ '' collarAnnulus := ⟨hwx ▸ hx, w, hw, rfl⟩
              rw [C.hψ_inter] at hmem; obtain ⟨w', hw', heq⟩ := hmem
              have heqw : w' = w := congrArg Subtype.val (C.hψ_emb.injective (a₁ := ⟨w', ⟨hw'.1, by linarith [hw'.2]⟩⟩) (a₂ := ⟨w, hw⟩) (Subtype.ext heq))
              have : ‖w'‖ = ‖w‖ := congrArg norm heqw
              linarith [hw'.2]
            linarith
          · exact Or.inl h
        have h1 : IsCompact {x : ↥C.U | x.val ∈ C.SigmaBar} := by
          have : Subtype.val '' {x : ↥C.U | x.val ∈ C.SigmaBar} = C.SigmaBar := by
            ext m; simp only [mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right]
            exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨C.hSigma_sub h, h⟩⟩
          exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr (by rw [this]; exact C.hSigma_compact)
        let A_cl : Set ℂ := {w : ℂ | 5 / 4 ≤ ‖w‖ ∧ ‖w‖ ≤ r_a}
        have hAcl_comp : IsCompact A_cl :=
          (isCompact_closedBall (0 : ℂ) r_a).of_isClosed_subset
            ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
            (fun _ hw ↦ mem_closedBall_zero_iff.mpr hw.2)
        have h2 : IsCompact (ψ_sub '' A_cl) := hAcl_comp.image_of_continuousOn fun w hw ↦
          (hψ_sub_sm.contMDiffAt (isOpen_collarAnnulus.mem_nhds ⟨by linarith [hw.1], by linarith [hw.2]⟩)).continuousAt.continuousWithinAt
        have hclU_eq : clU = {x : ↥C.U | x.val ∈ C.SigmaBar} ∪ ψ_sub '' A_cl := by
          ext x; constructor
          · rintro (h | ⟨w, hw, rfl⟩)
            · by_cases hcol : x.val ∈ C.ψ '' collarAnnulus
              · obtain ⟨w, hw, hwx⟩ := hcol
                have hlt : ‖w‖ < r_a := by by_contra hge; exact h ⟨w, hw, not_lt.mp hge, hwx.symm⟩
                by_cases h54 : ‖w‖ ≤ 5 / 4
                · have hmem : x.val ∈ C.SigmaBar ∩ C.ψ '' collarAnnulus := by
                    rw [C.hψ_inter]; exact ⟨w, ⟨hw.1, by linarith [h54]⟩, hwx⟩
                  exact Or.inl hmem.1
                · have hge54 : 5 / 4 ≤ ‖w‖ := (not_le.mp h54).le
                  have h1 : (ψ_sub w).val = C.ψ w := congrArg Subtype.val (D.hψ_sub_eq w hw)
                  exact Or.inr ⟨w, ⟨hge54, hlt.le⟩, Subtype.ext (h1.trans hwx)⟩
              · have hcov : x.val ∈ C.SigmaBar ∪ C.ψ '' collarAnnulus := by rw [← C.hψ_cover]; exact x.2
                exact Or.inl (hcov.resolve_right hcol)
            · have hwn : ‖w‖ = r_a := mem_sphere_zero_iff_norm.mp hw
              exact Or.inr ⟨w, ⟨by linarith [hra_lo, hwn], hwn.le⟩, rfl⟩
          · rintro (hsig | ⟨w, hw, rfl⟩)
            · exact hsig_sub hsig
            · by_cases heq : ‖w‖ = r_a
              · exact Or.inr ⟨w, mem_sphere_zero_iff_norm.mpr heq, rfl⟩
              · exact Or.inl fun ⟨w', hw', hge, hweq⟩ ↦ by
                  have hwc : w ∈ collarAnnulus := ⟨by linarith [hw.1], by linarith [hw.2]⟩
                  have heq_val : C.ψ w = C.ψ w' := by
                    have h1 : (ψ_sub w).val = C.ψ w := congrArg Subtype.val (D.hψ_sub_eq w hwc)
                    exact h1.symm.trans hweq
                  have heqw : w = w' := congrArg Subtype.val (C.hψ_emb.injective (a₁ := ⟨w, hwc⟩) (a₂ := ⟨w', hw'⟩) (Subtype.ext heq_val))
                  have : ‖w‖ = ‖w'‖ := congrArg norm heqw
                  linarith [lt_of_le_of_ne hw.2 heq]
        rw [hclU_eq]; exact h1.union h2
      have hclU_sub : clU ⊆ U₂ := by
        rintro x (h | ⟨w, hw, rfl⟩)
        · exact (hF_inner_eq x (fun ⟨w, hw, hgt, hwx⟩ ↦ h ⟨w, hw, by linarith, hwx⟩)).1
        · have hwn : ‖w‖ = r_a := mem_sphere_zero_iff_norm.mp hw
          exact D.hcollar_U₂ w ⟨by linarith [hra_lo, hwn], by linarith [hra_lt_rb, hrb_hi, hwn]⟩ (by linarith [hra_lt_rb, hwn])
      have hcl_sub : closure Im_in ⊆ (fun x ↦ ((lam_sc : ℝ) : ℂ) * A_fun x) '' clU := by
        have hcont : ContinuousOn (fun x ↦ ((lam_sc : ℝ) : ℂ) * A_fun x) clU := fun x hx ↦ by
          have hxU₂ := hclU_sub hx
          have h1 : ContMDiffAt IP IC ∞ Φ₁_fun x := D.hΦ₁_sm x hxU₂.1
          exact ((contDiff_const.mul contDiff_id).contMDiff.contMDiffAt.comp x
            (((hB_sm.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hxU₂.2))).contMDiffAt).comp x h1)).continuousAt.continuousWithinAt
        exact closure_minimal (image_mono subset_union_left) (hclU_comp.image_of_continuousOn hcont).isClosed
      intro z hz
      have h1 : z ∈ (fun x ↦ ((lam_sc : ℝ) : ℂ) * A_fun x) '' clU := hcl_sub hz.1
      have h2 : z ∉ Im_in := by rw [← hIm_isOpen.interior_eq]; exact hz.2
      obtain ⟨x, hx, rfl⟩ := h1
      rcases hx with hx_in | ⟨w, hw, rfl⟩
      · exact absurd ⟨x, hx_in, rfl⟩ h2
      · have hwn : ‖w‖ = r_a := mem_sphere_zero_iff_norm.mp hw
        have hval : ((lam_sc : ℝ) : ℂ) * A_fun (ψ_sub w) = ((lam_sc * f_rad w : ℝ) : ℂ) * (w / ((‖w‖ : ℝ) : ℂ)) := by
          dsimp only [A_fun, B_fun, Φ₁_fun, ψ_sub]
          rw [hB_align w hwn.ge (by linarith)]; push_cast; ring
        have hfp : 0 < f_rad w := (D.hfrad_ab w hwn.ge (by linarith)).1
        have hnz : ((lam_sc * f_rad w : ℝ) : ℂ) * (w / ((‖w‖ : ℝ) : ℂ)) ≠ 0 := by
          refine mul_ne_zero (by exact_mod_cast (mul_pos hlam_sc_pos hfp).ne')
            (div_ne_zero (norm_pos_iff.mp (by linarith)) (by exact_mod_cast (by linarith : ‖w‖ ≠ 0)))
        have hnorm : ‖((lam_sc * f_rad w : ℝ) : ℂ) * (w / ((‖w‖ : ℝ) : ℂ))‖ = lam_sc * f_rad w := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_pos hlam_sc_pos hfp).le,
            norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ ‖w‖), div_self (by linarith : ‖w‖ ≠ 0), mul_one]
        have hdir : ((r_a / (lam_sc * f_rad w) : ℝ) : ℂ) * (((lam_sc * f_rad w : ℝ) : ℂ) * (w / ((‖w‖ : ℝ) : ℂ))) = w := by
          rw [hwn, ← mul_assoc, ← Complex.ofReal_mul]
          rw [show r_a / (lam_sc * f_rad w) * (lam_sc * f_rad w) = r_a by
            exact div_mul_cancel₀ _ (mul_pos hlam_sc_pos hfp).ne']
          exact mul_div_cancel₀ _ (by exact_mod_cast (by linarith : r_a ≠ 0))
        dsimp only; rw [hval]; exact ⟨hnz, by rw [hnorm, hdir]⟩
    have h0_in : (0 : ℂ) ∈ Im_in := by
      obtain ⟨x₀, hx₀U, hx₀0⟩ := D.h0_in_core
      exact ⟨x₀, hx₀U, by dsimp only [A_fun, B_fun, Φ₁_fun]; rw [hx₀0, mul_zero]⟩
    have hlam_val : lam_sc * M_b = r_a / 2 := by
      rw [show lam_sc = r_a / (2 * M_b) from G.hlam_eq]
      field_simp [hMb_pos.ne']
      exact mul_div_cancel_right₀ r_a hMb_pos.ne'
    have h2_out : ((2 : ℝ) : ℂ) ∉ Im_in := by
      rintro ⟨x, hx, heq⟩
      have hxU₂ := (hF_inner_eq x (fun ⟨w, hw, hgt, hwx⟩ ↦ hx ⟨w, hw, by linarith, hwx⟩)).1
      have := congrArg norm heq
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_sc_pos.le, hB_norm, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at this
      have hlt1 : lam_sc * ‖Φ₁_fun x‖ < lam_sc * M_b :=
        mul_lt_mul_of_pos_left (lt_of_lt_of_le hxU₂.2 G.h1ε₂_le) hlam_sc_pos
      linarith
    have h2_gt : lam_sc * f_rad (((r_a / ‖((2 : ℝ) : ℂ)‖ : ℝ) : ℂ) * ((2 : ℝ) : ℂ)) < 2 := by
      have hn_2 : ‖((r_a / ‖((2 : ℝ) : ℂ)‖ : ℝ) : ℂ) * ((2 : ℝ) : ℂ)‖ = r_a := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (by norm_num)]
      have hf_le : lam_sc * f_rad (((r_a / ‖((2 : ℝ) : ℂ)‖ : ℝ) : ℂ) * ((2 : ℝ) : ℂ)) ≤ lam_sc * M_b :=
        mul_le_mul_of_nonneg_left ((D.hfrad_ab _ hn_2.ge (by linarith)).2.1.trans G.hMf_le) hlam_sc_pos.le
      linarith
    exact mem_iff_ray_lt_of_frontier_subset hlam_sc_pos (by linarith)
      (fun w hw ↦ (D.hfrad_ab w hw.ge (by linarith)).1)
      (fun w hw ↦ (D.hfrad_ab w hw.ge (by linarith)).2.2.2.1)
      hIm_isOpen hfront h0_in h2_out h2_gt
  have hR_mono : ∀ u : ℂ, ‖u‖ = 1 →
      StrictMonoOn (fun r : ℝ ↦ R_rad (((r : ℝ) : ℂ) * u)) (Ico r_a (9 / 4)) := by
    intro u hun
    apply strictMonoOn_of_deriv_pos (convex_Ico r_a (9 / 4))
    · intro r hr
      have hru_n : ‖((r : ℝ) : ℂ) * u‖ = r := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hr.1]), hun, mul_one]
      have hcont_lin : ContinuousAt (fun t : ℝ ↦ ((t : ℝ) : ℂ) * u) r :=
        (Complex.continuous_ofReal.mul continuous_const).continuousAt
      by_cases hle : r ≤ r_b
      · have hsm := (hR_on_collar _ (by rw [hru_n]; exact hr.1) (by rw [hru_n]; exact hle)).2.2.1
        exact (ContinuousAt.comp (g := R_rad) (f := fun t : ℝ ↦ ((t : ℝ) : ℂ) * u) hsm.continuousAt hcont_lin).continuousWithinAt
      · have hru_pos : 0 < ‖((r : ℝ) : ℂ) * u‖ := by rw [hru_n]; linarith [hr.1]
        have hrd_lt : r_d < ‖((r : ℝ) : ℂ) * u‖ := by rw [hru_n]; linarith [hrd_lt_rb, hle]
        have hsm : ContDiffAt ℝ ∞ R_rad (((r : ℝ) : ℂ) * u) :=
          (contDiffAt_norm (n := ∞) ℝ (norm_pos_iff.mp hru_pos)).congr_of_eventuallyEq (hR_eq_norm_of_gt _ hrd_lt)
        exact (ContinuousAt.comp (g := R_rad) (f := fun t : ℝ ↦ ((t : ℝ) : ℂ) * u) hsm.continuousAt hcont_lin).continuousWithinAt
    · intro r hr
      have hr_i : r ∈ Ioo r_a (9 / 4) := by rwa [interior_Ico] at hr
      have hru_n : ‖((r : ℝ) : ℂ) * u‖ = r := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hr_i.1]), hun, mul_one]
      have hlin : HasDerivAt (fun t : ℝ ↦ ((t : ℝ) : ℂ) * u) u r := by
        simpa using (hasDerivAt_id r).ofReal_comp.mul_const u
      have hu_eq : u = ((1 / ‖((r : ℝ) : ℂ) * u‖ : ℝ) : ℂ) * (((r : ℝ) : ℂ) * u) := by
        rw [hru_n]; push_cast; field_simp [(by exact_mod_cast (by linarith [hr_i.1] : r ≠ 0) : (r : ℂ) ≠ 0)]
      by_cases hle : r ≤ r_b
      · obtain ⟨_, _, hsm_R, hder_R⟩ := hR_on_collar _ (by rw [hru_n]; exact hr_i.1.le) (by rw [hru_n]; exact hle)
        have hd := HasFDerivAt.comp_hasDerivAt (l := R_rad) r (hsm_R.differentiableAt (by simp)).hasFDerivAt hlin
        change 0 < deriv (R_rad ∘ fun t : ℝ ↦ ((t : ℝ) : ℂ) * u) r
        rw [hd.deriv]; nth_rw 2 [hu_eq]; exact hder_R
      · have hev : (fun t : ℝ ↦ R_rad (((t : ℝ) : ℂ) * u)) =ᶠ[𝓝 r] id := by
          filter_upwards [isOpen_Ioi.mem_nhds (by linarith [hrd_lt_rb, hle] : r_d < r)] with t ht
          have ht_pos : 0 ≤ t := by linarith [hra_lo, hrc_gt, hrc_lt_rd, mem_Ioi.mp ht]
          have htu : ‖((t : ℝ) : ℂ) * u‖ = t := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos, hun, mul_one]
          dsimp only [id_eq]; rw [hR_ge (by rw [htu]; exact (mem_Ioi.mp ht).le), htu]
        rw [Filter.EventuallyEq.deriv_eq hev, deriv_id]; exact one_pos
  have hF_bij : BijOn F_final univ (ball (0 : ℂ) (9 / 4)) := by
    refine ⟨fun x _ ↦ hF_maps x, ?_, ?_⟩
    · intro x₁ _ x₂ _ heq
      by_cases h1 : x₁ ∈ U_in_a
      · by_cases h2 : x₂ ∈ U_in_a
        · have heq' : ((lam_sc : ℝ) : ℂ) * A_fun x₁ = ((lam_sc : ℝ) : ℂ) * A_fun x₂ := by
            rw [← (hF_inner_eq x₁ (fun ⟨w, hw, hgt, hwx⟩ ↦ h1 ⟨w, hw, by linarith, hwx⟩)).2,
                heq, (hF_inner_eq x₂ (fun ⟨w, hw, hgt, hwx⟩ ↦ h2 ⟨w, hw, by linarith, hwx⟩)).2]
          have hAeq := mul_left_cancel₀ (by exact_mod_cast hlam_sc_pos.ne' : ((lam_sc : ℝ) : ℂ) ≠ 0) heq'
          have hU1 := (hF_inner_eq x₁ (fun ⟨w, hw, hgt, hwx⟩ ↦ h1 ⟨w, hw, by linarith, hwx⟩)).1
          have hU2 := (hF_inner_eq x₂ (fun ⟨w, hw, hgt, hwx⟩ ↦ h2 ⟨w, hw, by linarith, hwx⟩)).1
          have hBeq := D.hB_injOn (mem_ball_zero_iff.mpr hU1.2) (mem_ball_zero_iff.mpr hU2.2) hAeq
          exact D.hΦ₁_injOn hU1.1 hU2.1 hBeq
        · exfalso
          obtain ⟨w, hw, hge, hwx⟩ := not_not.mp h2
          have hF2 := hF_of_collar x₂ w hw hge hwx
          have hF1_in : F_final x₁ ∈ (fun x ↦ ((lam_sc : ℝ) : ℂ) * A_fun x) '' U_in_a :=
            ⟨x₁, h1, (hF_inner_eq x₁ (fun ⟨u, hu, hgt, hux⟩ ↦ h1 ⟨u, hu, by linarith, hux⟩)).2.symm⟩
          have hsin := (hS_in_char (F_final x₁)).mp hF1_in
          rw [heq, hF2] at hsin
          have hRp : 0 < R_rad w := by
            by_cases hle : ‖w‖ ≤ r_b
            · exact (hR_on_collar w hge hle).1
            · rw [hR_ge (by linarith)]; linarith
          have hnz : ((R_rad w : ℝ) : ℂ) * (w / ((‖w‖ : ℝ) : ℂ)) ≠ 0 :=
            mul_ne_zero (by exact_mod_cast hRp.ne')
              (div_ne_zero (norm_pos_iff.mp (by linarith)) (by exact_mod_cast (by linarith : ‖w‖ ≠ 0)))
          have hlt := hsin.resolve_left hnz
          have hn2 : ‖((R_rad w : ℝ) : ℂ) * (w / ((‖w‖ : ℝ) : ℂ))‖ = R_rad w := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hRp.le, norm_div, Complex.norm_real,
              Real.norm_of_nonneg (by linarith : 0 ≤ ‖w‖), div_self (by linarith : ‖w‖ ≠ 0), mul_one]
          have hdir : ((r_a / R_rad w : ℝ) : ℂ) * (((R_rad w : ℝ) : ℂ) * (w / ((‖w‖ : ℝ) : ℂ))) =
              ((r_a / ‖w‖ : ℝ) : ℂ) * w := by
            push_cast; field_simp [(by exact_mod_cast hRp.ne' : (R_rad w : ℂ) ≠ 0), (by exact_mod_cast (by linarith : ‖w‖ ≠ 0) : (‖w‖ : ℂ) ≠ 0)]
          rw [hn2, hdir] at hlt
          -- Monotonicity of `r ↦ R_rad (r * u)` on `[r_a, 9/4)` gives `R_rad w ≥ R_rad (r_a * u) = lam_sc * f_rad (r_a * u)`!
          set u := w / ((‖w‖ : ℝ) : ℂ)
          have hmono := hR_mono u (by dsimp [u]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ ‖w‖), div_self (by linarith : ‖w‖ ≠ 0)])
          have hge_R : R_rad (((r_a : ℝ) : ℂ) * u) ≤ R_rad w := by
            have := hmono.monotoneOn ⟨le_rfl, by linarith⟩ ⟨hge, hw.2⟩ hge
            rwa [show ((‖w‖ : ℝ) : ℂ) * u = w from by dsimp [u]; exact mul_div_cancel₀ _ (by exact_mod_cast (by linarith : ‖w‖ ≠ 0))] at this
          have hRa : R_rad (((r_a : ℝ) : ℂ) * u) = lam_sc * f_rad (((r_a / ‖w‖ : ℝ) : ℂ) * w) := by
            have hn_ra : ‖((r_a : ℝ) : ℂ) * u‖ = r_a := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_div, Complex.norm_real,
                Real.norm_of_nonneg (by linarith : 0 ≤ ‖w‖), div_self (by linarith : ‖w‖ ≠ 0), mul_one]
            rw [hR_le (by rw [hn_ra]; exact hrc_gt.le)]; congr 1; dsimp [u]; push_cast; ring
          linarith
      · by_cases h2 : x₂ ∈ U_in_a
        · exfalso
          obtain ⟨w, hw, hge, hwx⟩ := not_not.mp h1
          have hF1 := hF_of_collar x₁ w hw hge hwx
          have hF2_in : F_final x₂ ∈ (fun x ↦ ((lam_sc : ℝ) : ℂ) * A_fun x) '' U_in_a :=
            ⟨x₂, h2, (hF_inner_eq x₂ (fun ⟨u, hu, hgt, hux⟩ ↦ h2 ⟨u, hu, by linarith, hux⟩)).2.symm⟩
          have hsin := (hS_in_char (F_final x₂)).mp hF2_in
          rw [← heq, hF1] at hsin
          have hRp : 0 < R_rad w := by
            by_cases hle : ‖w‖ ≤ r_b
            · exact (hR_on_collar w hge hle).1
            · rw [hR_ge (by linarith)]; linarith
          have hnz : ((R_rad w : ℝ) : ℂ) * (w / ((‖w‖ : ℝ) : ℂ)) ≠ 0 :=
            mul_ne_zero (by exact_mod_cast hRp.ne')
              (div_ne_zero (norm_pos_iff.mp (by linarith)) (by exact_mod_cast (by linarith : ‖w‖ ≠ 0)))
          have hlt := hsin.resolve_left hnz
          have hn1 : ‖((R_rad w : ℝ) : ℂ) * (w / ((‖w‖ : ℝ) : ℂ))‖ = R_rad w := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hRp.le, norm_div, Complex.norm_real,
              Real.norm_of_nonneg (by linarith : 0 ≤ ‖w‖), div_self (by linarith : ‖w‖ ≠ 0), mul_one]
          have hdir : ((r_a / R_rad w : ℝ) : ℂ) * (((R_rad w : ℝ) : ℂ) * (w / ((‖w‖ : ℝ) : ℂ))) =
              ((r_a / ‖w‖ : ℝ) : ℂ) * w := by
            push_cast; field_simp [(by exact_mod_cast hRp.ne' : (R_rad w : ℂ) ≠ 0), (by exact_mod_cast (by linarith : ‖w‖ ≠ 0) : (‖w‖ : ℂ) ≠ 0)]
          rw [hn1, hdir] at hlt
          set u := w / ((‖w‖ : ℝ) : ℂ)
          have hmono := hR_mono u (by dsimp [u]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ ‖w‖), div_self (by linarith : ‖w‖ ≠ 0)])
          have hge_R : R_rad (((r_a : ℝ) : ℂ) * u) ≤ R_rad w := by
            have := hmono.monotoneOn ⟨le_rfl, by linarith⟩ ⟨hge, hw.2⟩ hge
            rwa [show ((‖w‖ : ℝ) : ℂ) * u = w from by dsimp [u]; exact mul_div_cancel₀ _ (by exact_mod_cast (by linarith : ‖w‖ ≠ 0))] at this
          have hRa : R_rad (((r_a : ℝ) : ℂ) * u) = lam_sc * f_rad (((r_a / ‖w‖ : ℝ) : ℂ) * w) := by
            have hn_ra : ‖((r_a : ℝ) : ℂ) * u‖ = r_a := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_div, Complex.norm_real,
                Real.norm_of_nonneg (by linarith : 0 ≤ ‖w‖), div_self (by linarith : ‖w‖ ≠ 0), mul_one]
            rw [hR_le (by rw [hn_ra]; exact hrc_gt.le)]; congr 1; dsimp [u]; push_cast; ring
          linarith
        · obtain ⟨w₁, hw₁, hge₁, hwx₁⟩ := not_not.mp h1
          obtain ⟨w₂, hw₂, hge₂, hwx₂⟩ := not_not.mp h2
          have hF1 := hF_of_collar x₁ w₁ hw₁ hge₁ hwx₁
          have hF2 := hF_of_collar x₂ w₂ hw₂ hge₂ hwx₂
          rw [hF1, hF2] at heq
          have hRp1 : 0 < R_rad w₁ := by
            by_cases hle : ‖w₁‖ ≤ r_b
            · exact (hR_on_collar w₁ hge₁ hle).1
            · rw [hR_ge (by linarith)]; linarith
          have hRp2 : 0 < R_rad w₂ := by
            by_cases hle : ‖w₂‖ ≤ r_b
            · exact (hR_on_collar w₂ hge₂ hle).1
            · rw [hR_ge (by linarith)]; linarith
          have hR_eq : R_rad w₁ = R_rad w₂ := by
            have := congrArg norm heq
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg hRp1.le, Real.norm_of_nonneg hRp2.le,
              norm_div, norm_div, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (by linarith : 0 ≤ ‖w₁‖), Real.norm_of_nonneg (by linarith : 0 ≤ ‖w₂‖),
              div_self (by linarith : ‖w₁‖ ≠ 0), div_self (by linarith : ‖w₂‖ ≠ 0), mul_one, mul_one] at this
            exact this
          have hu_eq : w₁ / ((‖w₁‖ : ℝ) : ℂ) = w₂ / ((‖w₂‖ : ℝ) : ℂ) := by
            rw [hR_eq] at heq; exact mul_left_cancel₀ (by exact_mod_cast hRp2.ne' : (R_rad w₂ : ℂ) ≠ 0) heq
          set u := w₁ / ((‖w₁‖ : ℝ) : ℂ)
          have hmono := hR_mono u (by dsimp [u]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ ‖w₁‖), div_self (by linarith : ‖w₁‖ ≠ 0)])
          have hw1_eq : ((‖w₁‖ : ℝ) : ℂ) * u = w₁ := mul_div_cancel₀ _ (by exact_mod_cast (by linarith : ‖w₁‖ ≠ 0))
          have hw2_eq : ((‖w₂‖ : ℝ) : ℂ) * u = w₂ := by rw [hu_eq]; exact mul_div_cancel₀ _ (by exact_mod_cast (by linarith : ‖w₂‖ ≠ 0))
          have hn_eq : ‖w₁‖ = ‖w₂‖ := hmono.injOn ⟨hge₁, hw₁.2⟩ ⟨hge₂, hw₂.2⟩ (by rw [hw1_eq, hw2_eq, hR_eq])
          exact Subtype.ext (by rw [hwx₁, hwx₂, ← hw1_eq, ← hw2_eq, hn_eq])
    · intro z hz
      have hzn : ‖z‖ < 9 / 4 := mem_ball_zero_iff.mp hz
      by_cases hsin : z = 0 ∨ ‖z‖ < lam_sc * f_rad (((r_a / ‖z‖ : ℝ) : ℂ) * z)
      · obtain ⟨x, hx, hAx⟩ := (hS_in_char z).mpr hsin
        refine ⟨x, mem_univ x, ?_⟩
        exact (hF_inner_eq x (fun ⟨w, hw, hgt, hwx⟩ ↦ hx ⟨w, hw, by linarith, hwx⟩)).2.trans hAx
      · push Not at hsin
        obtain ⟨hz0, hge⟩ := hsin
        set u := z / ((‖z‖ : ℝ) : ℂ)
        have hun : ‖u‖ = 1 := by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z), div_self (norm_pos_iff.mpr hz0).ne']
        have hcont : ContinuousOn (fun r : ℝ ↦ R_rad (((r : ℝ) : ℂ) * u)) (Icc r_a (max r_d ((‖z‖ + 9 / 4) / 2))) := fun r hr ↦ by
          have hru_n : ‖((r : ℝ) : ℂ) * u‖ = r := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hr.1]), hun, mul_one]
          have hcont_lin : ContinuousAt (fun t : ℝ ↦ ((t : ℝ) : ℂ) * u) r :=
            (Complex.continuous_ofReal.mul continuous_const).continuousAt
          by_cases hle : r ≤ r_b
          · have hsm := (hR_on_collar _ (by rw [hru_n]; exact hr.1) (by rw [hru_n]; exact hle)).2.2.1
            exact (ContinuousAt.comp (g := R_rad) (f := fun t : ℝ ↦ ((t : ℝ) : ℂ) * u) hsm.continuousAt hcont_lin).continuousWithinAt
          · have hru_pos : 0 < ‖((r : ℝ) : ℂ) * u‖ := by rw [hru_n]; linarith [hr.1]
            have hrd_lt : r_d < ‖((r : ℝ) : ℂ) * u‖ := by rw [hru_n]; linarith [hrd_lt_rb, hle]
            have hsm : ContDiffAt ℝ ∞ R_rad (((r : ℝ) : ℂ) * u) :=
              (contDiffAt_norm (n := ∞) ℝ (norm_pos_iff.mp hru_pos)).congr_of_eventuallyEq (hR_eq_norm_of_gt _ hrd_lt)
            exact (ContinuousAt.comp (g := R_rad) (f := fun t : ℝ ↦ ((t : ℝ) : ℂ) * u) hsm.continuousAt hcont_lin).continuousWithinAt
        have hlo : R_rad (((r_a : ℝ) : ℂ) * u) ≤ ‖z‖ := by
          have hn_ra : ‖((r_a : ℝ) : ℂ) * u‖ = r_a := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hun, mul_one]
          rw [hR_le (by rw [hn_ra]; exact hrc_gt.le)]
          convert hge using 2; dsimp [u]; push_cast; ring
        set r_top := max r_d ((‖z‖ + 9 / 4) / 2)
        have hhi : ‖z‖ ≤ R_rad (((r_top : ℝ) : ℂ) * u) := by
          have hn_top : ‖((r_top : ℝ) : ℂ) * u‖ = r_top := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [le_max_left r_d ((‖z‖ + 9 / 4) / 2)]), hun, mul_one]
          rw [hR_ge (by rw [hn_top]; exact le_max_left _ _), hn_top]
          linarith [le_max_right r_d ((‖z‖ + 9 / 4) / 2)]
        obtain ⟨r, hr, hRr⟩ := intermediate_value_Icc (by linarith [le_max_left r_d ((‖z‖ + 9 / 4) / 2)]) hcont ⟨hlo, hhi⟩
        have hr_lt : r < 9 / 4 := lt_of_le_of_lt hr.2 (max_lt (by linarith) (by linarith))
        set w := ((r : ℝ) : ℂ) * u
        have hwn : ‖w‖ = r := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hr.1]), hun, mul_one]
        have hwc : w ∈ collarAnnulus := ⟨by linarith [hr.1], by linarith⟩
        refine ⟨⟨C.ψ w, C.hψ_maps hwc⟩, mem_univ _, ?_⟩
        refine (hF_of_collar ⟨C.ψ w, C.hψ_maps hwc⟩ w hwc (by linarith [hr.1]) rfl).trans ?_
        have hRr' : R_rad w = ‖z‖ := hRr
        rw [hRr']
        have hw_dir : w / ((‖w‖ : ℝ) : ℂ) = u := by
          dsimp [w]; rw [hwn]; exact mul_div_cancel_left₀ _ (by exact_mod_cast (by linarith [hr.1] : r ≠ 0))
        rw [hw_dir]; exact mul_div_cancel₀ _ (by exact_mod_cast (norm_pos_iff.mpr hz0).ne')
  have hF_inj : Injective F_final := fun a b h ↦ hF_bij.injOn (mem_univ a) (mem_univ b) h
  let ball94 : Opens ℂ := ⟨Metric.ball (0 : ℂ) (9 / 4), Metric.isOpen_ball⟩
  let Φ : Diffeomorph IP IC ↥C.U ↥(Metric.ball (0 : ℂ) (9 / 4)) ∞ :=
    { toFun := fun x ↦ ⟨F_final x, hF_maps x⟩
      invFun := fun z ↦ invFun F_final z.val
      left_inv := fun x ↦ Function.leftInverse_invFun hF_inj x
      right_inv := fun z ↦ by
        obtain ⟨x, _, hx⟩ := hF_bij.surjOn z.2
        apply Subtype.ext; change F_final (invFun F_final z.val) = z.val
        rw [← hx, Function.leftInverse_invFun hF_inj x]
      contMDiff_toFun := fun x ↦
        (ContMDiffAt.subtypeVal_comp_iff ball94 _ x).mp (hF_sm x)
      contMDiff_invFun := fun z ↦
        (contMDiffAt_invFun_surface_to_complex isOpen_ball hF_sm hF_bij hF_inj_d z.2).comp z
          ((contMDiff_subtype_val (U := ball94)).contMDiffAt) }
  refine ⟨Φ, fun w hw ↦ ?_⟩
  exact hF_outer w (by linarith [hw.1]) hw.2

/-- **Smooth Riemannian Disk Recognition (complex version)**: for a `CollaredRegion M` whose
compact connected core `C.SigmaBar` has Euler characteristic `1`, there is a smooth
diffeomorphism `Φ : ↥C.U ≃ₘ⟮IP, IC⟯ ↥(Metric.ball (0 : ℂ) (9 / 4))` agreeing identically
with `C.ψ_inv` on the outer collar `C.ψ '' {w : ℂ | 2 ≤ ‖w‖ ∧ ‖w‖ < 9 / 4}`. -/
public theorem CollaredRegion.exists_diffeomorph_ball_complex_agreeing_on_outerCollar
    (C : CollaredRegion M)
    [FiniteCWType ↥C.SigmaBar]
    (hSigma_euler : eulerChar ↥C.SigmaBar = 1) :
    letI : ChartedSpace ℂ ↥(Metric.ball (0 : ℂ) (9 / 4)) :=
      TopologicalSpace.Opens.instChartedSpace (s := ⟨Metric.ball (0 : ℂ) (9 / 4), Metric.isOpen_ball⟩)
    ∃ Φ : Diffeomorph IP IC ↥C.U ↥(Metric.ball (0 : ℂ) (9 / 4)) ∞,
      ∀ (w : ℂ) (hw : 2 ≤ ‖w‖ ∧ ‖w‖ < 9 / 4),
        (Φ ⟨C.ψ w, C.hψ_maps ⟨by linarith [hw.1], hw.2⟩⟩).val = w := by
  obtain ⟨D⟩ := exists_aligned_collar_data C hSigma_euler
  obtain ⟨G⟩ := exists_glued_collar_map C D
  exact exists_glued_ball_diffeomorph_of_map C D G

/-- **Smooth Riemannian Disk Recognition (plane version)**: transport of
`CollaredRegion.exists_diffeomorph_ball_complex_agreeing_on_outerCollar` to the Euclidean
disk `{p : Plane | ‖Complex.equivRealProdCLM.symm p‖ < 9 / 4}`. -/
public theorem CollaredRegion.exists_diffeomorph_ball_plane_agreeing_on_outerCollar
    (C : CollaredRegion M)
    [FiniteCWType ↥C.SigmaBar]
    (hSigma_euler : eulerChar ↥C.SigmaBar = 1) :
    let hD_open : IsOpen {p : Plane | ‖Complex.equivRealProdCLM.symm p‖ < 9 / 4} :=
      isOpen_lt (continuous_norm.comp Complex.equivRealProdCLM.symm.continuous) continuous_const
    letI : ChartedSpace Plane ↥{p : Plane | ‖Complex.equivRealProdCLM.symm p‖ < 9 / 4} :=
      TopologicalSpace.Opens.instChartedSpace (s := ⟨{p : Plane | ‖Complex.equivRealProdCLM.symm p‖ < 9 / 4}, hD_open⟩)
    ∃ Φ : Diffeomorph IP IP ↥C.U ↥{p : Plane | ‖Complex.equivRealProdCLM.symm p‖ < 9 / 4} ∞,
      ∀ (w : ℂ) (hw : 2 ≤ ‖w‖ ∧ ‖w‖ < 9 / 4),
        (Φ ⟨C.ψ w, C.hψ_maps ⟨by linarith [hw.1], hw.2⟩⟩).val = Complex.equivRealProdCLM w := by
  let D : Set Plane := {p : Plane | ‖Complex.equivRealProdCLM.symm p‖ < 9 / 4}
  have hD_open : IsOpen D :=
    isOpen_lt (continuous_norm.comp Complex.equivRealProdCLM.symm.continuous) continuous_const
  let _ : ChartedSpace ℂ ↥(Metric.ball (0 : ℂ) (9 / 4)) :=
    TopologicalSpace.Opens.instChartedSpace (s := ⟨Metric.ball (0 : ℂ) (9 / 4), Metric.isOpen_ball⟩)
  let _ : ChartedSpace Plane ↥D :=
    TopologicalSpace.Opens.instChartedSpace (s := ⟨D, hD_open⟩)
  obtain ⟨ΦC, hΦC⟩ := C.exists_diffeomorph_ball_complex_agreeing_on_outerCollar hSigma_euler
  let e : Diffeomorph IC IP ↥(Metric.ball (0 : ℂ) (9 / 4)) ↥D ∞ :=
    { toFun := fun z ↦ ⟨Complex.equivRealProdCLM z.val, by
        show ‖Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM z.val)‖ < 9 / 4
        rw [Complex.equivRealProdCLM.symm_apply_apply]; exact mem_ball_zero_iff.mp z.2⟩
      invFun := fun p ↦ ⟨Complex.equivRealProdCLM.symm p.val, mem_ball_zero_iff.mpr p.2⟩
      left_inv := fun z ↦ Subtype.ext (Complex.equivRealProdCLM.symm_apply_apply _)
      right_inv := fun p ↦ Subtype.ext (Complex.equivRealProdCLM.apply_symm_apply _)
      contMDiff_toFun := fun z ↦ by
        rw [contMDiffAt_iff]
        refine ⟨(Complex.equivRealProdCLM.continuous.comp continuous_subtype_val).subtype_mk _ |>.continuousAt, ?_⟩
        have hsm : ContDiffAt ℝ ∞ Complex.equivRealProdCLM z.val := Complex.equivRealProdCLM.contDiff.contDiffAt
        have htgt : (chartAt ℂ z).target ∈ 𝓝 z.val :=
          (chartAt ℂ z).open_target.mem_nhds (by
            have := (chartAt ℂ z).map_source (mem_chart_source ℂ z)
            exact this)
        exact hsm.contDiffWithinAt.congr_of_eventuallyEq
          (nhdsWithin_le_nhds (by
            filter_upwards [htgt] with y hy
            exact congrArg Complex.equivRealProdCLM ((chartAt ℂ z).right_inv hy)))
          (by exact congrArg Complex.equivRealProdCLM (congrArg Subtype.val ((chartAt ℂ z).left_inv (mem_chart_source ℂ z))))
      contMDiff_invFun := fun p ↦ by
        rw [contMDiffAt_iff]
        refine ⟨(Complex.equivRealProdCLM.symm.continuous.comp continuous_subtype_val).subtype_mk _ |>.continuousAt, ?_⟩
        have hsm : ContDiffAt ℝ ∞ Complex.equivRealProdCLM.symm p.val := Complex.equivRealProdCLM.symm.contDiff.contDiffAt
        have htgt : (chartAt Plane p).target ∈ 𝓝 p.val :=
          (chartAt Plane p).open_target.mem_nhds ((chartAt Plane p).map_source (mem_chart_source Plane p))
        exact hsm.contDiffWithinAt.congr_of_eventuallyEq
          (nhdsWithin_le_nhds (by
            filter_upwards [htgt] with y hy
            exact congrArg Complex.equivRealProdCLM.symm ((chartAt Plane p).right_inv hy)))
          (by exact congrArg Complex.equivRealProdCLM.symm (congrArg Subtype.val ((chartAt Plane p).left_inv (mem_chart_source Plane p)))) }
  refine ⟨ΦC.trans e, fun w hw ↦ ?_⟩
  change Complex.equivRealProdCLM (ΦC ⟨C.ψ w, C.hψ_maps ⟨by linarith [hw.1], hw.2⟩⟩).val = _
  rw [hΦC w hw]

end CollarGluing

end LeanGeometry.Ilmanen1995
