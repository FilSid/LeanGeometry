module

public import LeanGeometry.Ilmanen1995.EmbeddedHypersurfaceSeparation
public import TauCeti.Geometry.Manifold.Boundary.OneDimensional
public import TauCeti.Geometry.Manifold.RegularValue
public import TauCeti.Geometry.Manifold.Sard.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Connected.PathConnected

/-! # Mod-2 hypersurface separation of a 3-ball

For Ilmanen (1995), Theorem 2 (Step 1): inside an open ball `B = Metric.ball p r`
in a 3-dimensional real inner product space `E`, if `A_cl ⊆ η ⁻¹' closedBall p r`
is a compact subset of a smooth 2-manifold `M`, `η : M → E` is an injective `C²`
immersion on the connected open interior `A₀ = A_cl ∩ η ⁻¹' B`, the boundary image
`η '' (A_cl \ A₀)` misses at least one point of `sphere p r`, and a straight
segment `[z_bot, z_top] ⊆ B` with `z_bot, z_top ∉ Σ := η '' A₀` meets `Σ`
transversely at a single point, then:
1. `z_top ∉ connectedComponentIn (B \ Σ) z_bot` (mod-2 cone cobordism via Sard's
   theorem `ContMDiff.dense_isRegularValue` and parity of boundary points of
   compact 1-manifolds `TauCeti.even_ncard_of_forall_exists_homeomorph_Ico`).
2. `B ∩ frontier (connectedComponentIn (B \ Σ) z_bot) = Σ` (3-way open partition
   of the connected surface `A₀`). -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

section LocalCylinder

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Extend an injective linear map `L : Plane →L[ℝ] E` into a 3-dimensional inner
product space `E` to a continuous linear equivalence `Plane × ℝ ≃L[ℝ] E` by
appending a nonzero vector orthogonal to `range L`. -/
private theorem extendImmersionEquiv
    (hdim : Module.finrank ℝ E = 3)
    {L : Plane →L[ℝ] E} (hL : Injective L) :
    ∃ ν : E, ν ≠ 0 ∧ (∀ v : Plane, ⟪L v, ν⟫_ℝ = 0) ∧
      ∃ T : (Plane × ℝ) ≃L[ℝ] E, ∀ (u : Plane) (t : ℝ), T (u, t) = L u + t • ν := by
  let R : Submodule ℝ E := LinearMap.range L.toLinearMap
  have hfinR : Module.finrank ℝ R = 2 := by
    have := LinearMap.finrank_range_of_inj hL
    simpa [R, Module.finrank_prod, Module.finrank_self] using this
  have hfinOrth : Module.finrank ℝ Rᗮ = 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal R
    omega
  have hne_bot : Rᗮ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hfinOrth
    omega
  obtain ⟨ν, hν_mem, hν_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hν_orth : ∀ v : Plane, ⟪L v, ν⟫_ℝ = 0 := fun v ↦
    Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self L.toLinearMap v) hν_mem
  let f : Plane × ℝ →ₗ[ℝ] E :=
    { toFun := fun p ↦ L p.1 + p.2 • ν
      map_add' := fun a b ↦ by
        simp only [Prod.fst_add, Prod.snd_add, map_add, add_smul]
        abel
      map_smul' := fun c a ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, smul_smul,
          smul_eq_mul, RingHom.id_apply] }
  have hf_inj : Injective f := by
    intro a b hab
    have hsub : L (a.1 - b.1) + (a.2 - b.2) • ν = 0 := by
      have : f (a - b) = 0 := by rw [map_sub, hab, sub_self]
      exact this
    have hinner := congrArg (fun z ↦ ⟪z, ν⟫_ℝ) hsub
    simp only [inner_add_left, inner_zero_left, hν_orth, zero_add,
      real_inner_smul_left] at hinner
    have hν_sq : ⟪ν, ν⟫_ℝ ≠ 0 := (real_inner_self_pos.mpr hν_ne).ne'
    have h2 : a.2 - b.2 = 0 := (mul_eq_zero.mp hinner).resolve_right hν_sq
    rw [h2, zero_smul, add_zero] at hsub
    have h1 : a.1 - b.1 = 0 := hL (by simpa using hsub)
    exact sub_eq_zero.mp (Prod.ext h1 h2)
  have hf_bij : Bijective f := by
    have hdim_eq : Module.finrank ℝ (Plane × ℝ) = Module.finrank ℝ E := by
      simp [Module.finrank_prod, Module.finrank_self, hdim]
    exact ⟨hf_inj, LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq |>.mp hf_inj⟩
  let T : (Plane × ℝ) ≃L[ℝ] E :=
    LinearEquiv.toContinuousLinearEquiv (LinearEquiv.ofBijective f hf_bij)
  exact ⟨ν, hν_ne, hν_orth, T, fun _ _ ↦ rfl⟩


omit [T2Space M] [SecondCountableTopology M] in
/-- At any interior point `w ∈ A₀`, a `C²` immersion `η : M → E` injective on `A_cl`
(with `A_cl` compact and `A₀ = A_cl ∩ η⁻¹(B)` open) admits a local two-sided
tubular neighborhood `W_x ⊆ B` split by `S = η '' A₀` into two nonempty open
connected halves `W_x⁺, W_x⁻ ⊆ B \ S`. -/
private theorem exists_local_two_sided_cylinder
    (hdim : Module.finrank ℝ E = 3)
    {B : Set E} (hBo : IsOpen B)
    {η : M → E} (hη_smooth : ContMDiff IP 𝓘(ℝ, E) 2 η)
    {A_cl : Set M} (hη_inj : InjOn η A_cl) (hA_cl_compact : IsCompact A_cl)
    {A₀ : Set M} (hA₀_open : IsOpen A₀) (hA₀_sub : A₀ ⊆ A_cl)
    (hA₀_in_B : ∀ x ∈ A₀, η x ∈ B)
    (hη_imm : ∀ x ∈ A₀, Injective (mfderiv IP 𝓘(ℝ, E) η x))
    {w : M} (hw : w ∈ A₀) :
    ∃ (W_box W_pos W_neg : Set E),
      IsOpen W_box ∧ IsOpen W_pos ∧ IsOpen W_neg ∧
      η w ∈ W_box ∧ W_box ⊆ B ∧
      IsConnected W_pos ∧ IsConnected W_neg ∧
      W_pos ⊆ B \ (η '' A₀) ∧ W_neg ⊆ B \ (η '' A₀) ∧
      W_box ∩ (B \ (η '' A₀)) = W_pos ∪ W_neg ∧
      η w ∈ closure W_pos ∧ η w ∈ closure W_neg ∧
      ∀ w' ∈ A₀, η w' ∈ W_box → η w' ∈ closure W_pos ∧ η w' ∈ closure W_neg := by
  let c := extChartAt IP w
  have hw_src : w ∈ c.source := mem_extChartAt_source w
  have hcw_tgt : c w ∈ c.target := c.map_source hw_src
  let u₀ : Plane := c w
  let g : Plane → E := η ∘ c.symm
  have hg_cd : ContDiffAt ℝ 2 g u₀ := by
    have hcmd : ContMDiffAt IP 𝓘(ℝ, E) 2 η (c.symm u₀) := by
      simpa [u₀, c.left_inv hw_src] using hη_smooth.contMDiffAt
    have hsymm : ContMDiffAt IP IP 2 c.symm u₀ :=
      (contMDiffOn_extChartAt_symm w).contMDiffAt
        (isOpen_extChartAt_target w |>.mem_nhds hcw_tgt)
    have hcomp := hcmd.comp u₀ hsymm
    exact contMDiffAt_iff_contDiffAt.mp hcomp
  have hg_diff : DifferentiableAt ℝ g u₀ := hg_cd.differentiableAt (by norm_num)
  have hg_inj : Injective (fderiv ℝ g u₀) := by
    have hcomp : mfderiv IP 𝓘(ℝ, E) g u₀ =
        (mfderiv IP 𝓘(ℝ, E) η w).comp (mfderiv IP IP c.symm u₀) := by
      have hsymm_d : MDifferentiableAt IP IP c.symm u₀ :=
        ((contMDiffOn_extChartAt_symm (I := IP) (n := 2) w).contMDiffAt
          (isOpen_extChartAt_target w |>.mem_nhds hcw_tgt)).mdifferentiableAt (by norm_num)
      have hη_d : MDifferentiableAt IP 𝓘(ℝ, E) η (c.symm u₀) :=
        hη_smooth.contMDiffAt.mdifferentiableAt (by norm_num)
      have h := mfderiv_comp u₀ hη_d hsymm_d
      have hinv : c.symm u₀ = w := c.left_inv hw_src
      rw [hinv] at h
      exact h
    have hsymm_inj : Injective (mfderiv IP IP c.symm u₀) := by
      have h1 : MDifferentiableAt IP IP c w :=
        (contMDiffAt_extChartAt (I := IP) (n := 2) (x := w)).mdifferentiableAt (by norm_num)
      have h2 : MDifferentiableAt IP IP c.symm u₀ :=
        ((contMDiffOn_extChartAt_symm (I := IP) (n := 2) w).contMDiffAt
          (isOpen_extChartAt_target w |>.mem_nhds hcw_tgt)).mdifferentiableAt (by norm_num)
      have heq : c ∘ c.symm =ᶠ[𝓝 u₀] id :=
        Filter.Eventually.mono ((isOpen_extChartAt_target w).mem_nhds hcw_tgt)
          fun z hz ↦ c.right_inv hz
      have hinv : c.symm u₀ = w := c.left_inv hw_src
      have h1' : MDifferentiableAt IP IP c (c.symm u₀) := hinv ▸ h1
      have h := mfderiv_comp u₀ h1' h2
      rw [heq.mfderiv_eq, mfderiv_id] at h
      intro v₁ v₂ hv
      have hstep : (mfderiv IP IP c (c.symm u₀) ∘SL mfderiv IP IP c.symm u₀) v₁ =
          (mfderiv IP IP c (c.symm u₀) ∘SL mfderiv IP IP c.symm u₀) v₂ := by
        simp only [ContinuousLinearMap.comp_apply, hv]
      rw [← h] at hstep
      exact (tangentSpaceCast IP u₀ (c (c.symm u₀))).injective hstep
    have hmfd_eq : mfderiv IP 𝓘(ℝ, E) g u₀ = fderiv ℝ g u₀ := mfderiv_eq_fderiv
    rw [← hmfd_eq, hcomp]
    exact (hη_imm w hw).comp hsymm_inj
  obtain ⟨ν, _, _, T, hT⟩ := extendImmersionEquiv hdim hg_inj
  let Φ : Plane × ℝ → E := fun q ↦ g q.1 + q.2 • ν
  have hΦ_cd : ContDiffAt ℝ 2 Φ (u₀, 0) :=
    (hg_cd.comp (u₀, 0) contDiffAt_fst).add (contDiffAt_snd.smul contDiffAt_const)
  have hΦ_fd : HasFDerivAt Φ (T : Plane × ℝ →L[ℝ] E) (u₀, 0) := by
    have h1 : HasFDerivAt (fun q : Plane × ℝ ↦ g q.1)
        ((fderiv ℝ g u₀).comp (ContinuousLinearMap.fst ℝ Plane ℝ)) (u₀, 0) :=
      hg_diff.hasFDerivAt.comp (u₀, (0 : ℝ)) (hasFDerivAt_fst (𝕜 := ℝ) (E := Plane) (F := ℝ))
    have h2 : HasFDerivAt (fun q : Plane × ℝ ↦ q.2 • ν)
        ((ContinuousLinearMap.snd ℝ Plane ℝ).smulRight ν) (u₀, 0) :=
      hasFDerivAt_snd.smul_const ν
    have hsum := h1.add h2
    have hlin : (fderiv ℝ g u₀).comp (ContinuousLinearMap.fst ℝ Plane ℝ) +
        (ContinuousLinearMap.snd ℝ Plane ℝ).smulRight ν = (T : Plane × ℝ →L[ℝ] E) :=
      ContinuousLinearMap.ext fun q ↦ (hT q.1 q.2).symm
    exact hlin ▸ hsum
  have hStrict : HasStrictFDerivAt Φ (T : Plane × ℝ →L[ℝ] E) (u₀, 0) :=
    hΦ_cd.hasStrictFDerivAt hΦ_fd (by norm_num)
  let H := hStrict.toOpenPartialHomeomorph Φ
  have hH_coe : (H : Plane × ℝ → E) = Φ := hStrict.toOpenPartialHomeomorph_coe
  have hsrc : (u₀, (0 : ℝ)) ∈ H.source := hStrict.mem_toOpenPartialHomeomorph_source
  have hΦ0 : Φ (u₀, 0) = η w := by simp [Φ, g, u₀, c.left_inv hw_src]
  -- Choose a small open neighborhood `O_w ⊆ A₀` of `w` inside the chart `c.source`
  -- such that `c '' O_w × {0} ⊆ H.source`.
  let U_M : Set Plane := c.target ∩ c.symm ⁻¹' A₀ ∩ (fun u ↦ (u, (0 : ℝ))) ⁻¹' H.source
  have hUM_open : IsOpen U_M :=
    ((continuousOn_extChartAt_symm (I := IP) w).isOpen_inter_preimage
        (isOpen_extChartAt_target w) hA₀_open).inter
      (H.open_source.preimage (continuous_id.prodMk continuous_const))
  have hu₀_UM : u₀ ∈ U_M := ⟨⟨hcw_tgt, by simpa [u₀, c.left_inv hw_src] using hw⟩, hsrc⟩
  let O_w : Set M := c.source ∩ c ⁻¹' U_M
  have hOw_open : IsOpen O_w :=
    (continuousOn_extChartAt (I := IP) w).isOpen_inter_preimage (isOpen_extChartAt_source w) hUM_open
  have hw_Ow : w ∈ O_w := ⟨hw_src, hu₀_UM⟩
  have hK_rest : IsCompact (A_cl \ O_w) := hA_cl_compact.diff hOw_open
  have hηK_closed : IsClosed (η '' (A_cl \ O_w)) :=
    (hK_rest.image hη_smooth.continuous).isClosed
  have hnot_in_rest : η w ∉ η '' (A_cl \ O_w) := by
    rintro ⟨x, hx, heq⟩
    exact hx.2 ((hη_inj hx.1 (hA₀_sub hw) heq) ▸ hw_Ow)
  let V_good : Set (Plane × ℝ) :=
    H.source ∩ (Prod.fst ⁻¹' U_M) ∩ Φ ⁻¹' (B ∩ (η '' (A_cl \ O_w))ᶜ)
  -- Build a clean open box `ball u₀ ρ ×ˢ Ioo (-δ) δ ⊆ V_good`.
  have hVg_nhds : V_good ∈ 𝓝 (u₀, (0 : ℝ)) := by
    have h1 : H.source ∈ 𝓝 (u₀, (0 : ℝ)) := H.open_source.mem_nhds hsrc
    have h2 : Prod.fst ⁻¹' U_M ∈ 𝓝 (u₀, (0 : ℝ)) :=
      (hUM_open.preimage continuous_fst).mem_nhds hu₀_UM
    have h3 : Φ ⁻¹' (B ∩ (η '' (A_cl \ O_w))ᶜ) ∈ 𝓝 (u₀, (0 : ℝ)) :=
      (hΦ_cd.continuousAt).preimage_mem_nhds
        ((hBo.inter hηK_closed.isOpen_compl).mem_nhds
          (by rw [hΦ0]; exact ⟨hA₀_in_B w hw, hnot_in_rest⟩))
    exact inter_mem (inter_mem h1 h2) h3
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hVg_nhds
  obtain ⟨S₁, hS₁, S₂, hS₂, hSsub⟩ := hVg_nhds
  obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.mem_nhds_iff.mp hS₁
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp hS₂
  let Q_box : Set (Plane × ℝ) := Metric.ball u₀ ρ ×ˢ Ioo (-δ) δ
  let Q_pos : Set (Plane × ℝ) := Metric.ball u₀ ρ ×ˢ Ioo 0 δ
  let Q_neg : Set (Plane × ℝ) := Metric.ball u₀ ρ ×ˢ Ioo (-δ) 0
  have hQb_sub : Q_box ⊆ V_good := fun q hq ↦
    hSsub ⟨hρ_sub hq.1, hδ_sub (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact hq.2)⟩
  have hQp_sub : Q_pos ⊆ V_good := fun q hq ↦
    hQb_sub ⟨hq.1, by linarith [hq.2.1], hq.2.2⟩
  have hQn_sub : Q_neg ⊆ V_good := fun q hq ↦
    hQb_sub ⟨hq.1, hq.2.1, by linarith [hq.2.2]⟩
  have hH_open_img : ∀ Q : Set (Plane × ℝ), IsOpen Q → Q ⊆ H.source → IsOpen (Φ '' Q) := by
    intro Q hQo hQs
    have : Φ '' Q = H '' Q := by simp [hH_coe]
    rw [this]
    exact H.isOpen_image_of_subset_source hQo hQs
  have hH_cont_on : ∀ Q : Set (Plane × ℝ), Q ⊆ H.source → ContinuousOn Φ Q := fun Q hQs ↦
    (by simpa [hH_coe] using H.continuousOn : ContinuousOn Φ H.source).mono hQs
  have havoid : ∀ Q : Set (Plane × ℝ), Q ⊆ V_good → (∀ q ∈ Q, q.2 ≠ 0) →
      Φ '' Q ⊆ B \ (η '' A₀) := by
    intro Q hQs hne
    rintro _ ⟨q, hq, rfl⟩
    have hv := hQs hq
    refine ⟨hv.2.1, ?_⟩
    rintro ⟨x, hxA₀, hx_eq⟩
    by_cases hxO : x ∈ O_w
    · have hcx_UM : c x ∈ U_M := hxO.2
      have hcx_src : (c x, (0 : ℝ)) ∈ H.source := hcx_UM.2
      have hΦ_cx : Φ (c x, 0) = η x := by simp [Φ, g, c.left_inv hxO.1]
      have heq_H : H q = H (c x, 0) := by
        simpa [hH_coe, hΦ_cx] using hx_eq.symm
      have hq_eq : q = (c x, 0) := H.injOn hv.1.1 hcx_src heq_H
      exact hne q hq (congrArg Prod.snd hq_eq)
    · exact hv.2.2 ⟨x, ⟨hA₀_sub hxA₀, hxO⟩, hx_eq⟩
  let W_box : Set E := Φ '' Q_box
  let W_pos : Set E := Φ '' Q_pos
  let W_neg : Set E := Φ '' Q_neg
  have hWb_sub_B : W_box ⊆ B := by
    rintro _ ⟨q, hq, rfl⟩
    exact (hQb_sub hq).2.1
  have hWp_sub_avoid : W_pos ⊆ B \ (η '' A₀) := havoid Q_pos hQp_sub (fun q hq ↦ hq.2.1.ne')
  have hWn_sub_avoid : W_neg ⊆ B \ (η '' A₀) := havoid Q_neg hQn_sub (fun q hq ↦ hq.2.2.ne)
  have hWb_inter : W_box ∩ (B \ (η '' A₀)) = W_pos ∪ W_neg := by
    ext z
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, _, hnot⟩
      rcases lt_trichotomy q.2 0 with hlt | heq | hgt
      · exact Or.inr ⟨q, ⟨hq.1, hq.2.1, hlt⟩, rfl⟩
      · exfalso
        have hv := hQb_sub hq
        have hqUM : q.1 ∈ U_M := hv.1.2
        have hmemA₀ : c.symm q.1 ∈ A₀ := hqUM.1.2
        have hηeq : η (c.symm q.1) = Φ q := by
          simp [Φ, g, heq]
        exact hnot ⟨c.symm q.1, hmemA₀, hηeq⟩
      · exact Or.inl ⟨q, ⟨hq.1, hgt, hq.2.2⟩, rfl⟩
    · rintro (hz | hz)
      · exact ⟨image_mono (show Q_pos ⊆ Q_box from fun q hq ↦
            ⟨hq.1, by linarith [hq.2.1], hq.2.2⟩) hz,
          hWp_sub_avoid hz⟩
      · exact ⟨image_mono (show Q_neg ⊆ Q_box from fun q hq ↦
            ⟨hq.1, hq.2.1, by linarith [hq.2.2]⟩) hz,
          hWn_sub_avoid hz⟩
  have hWp_conn : IsConnected W_pos :=
    (((convex_ball u₀ ρ).isConnected (Metric.nonempty_ball.mpr hρ)).prod (isConnected_Ioo hδ)).image Φ
      (hH_cont_on Q_pos (hQp_sub.trans fun _ h ↦ h.1.1))
  have hWn_conn : IsConnected W_neg :=
    (((convex_ball u₀ ρ).isConnected (Metric.nonempty_ball.mpr hρ)).prod
        (isConnected_Ioo (by linarith : -δ < 0))).image Φ
      (hH_cont_on Q_neg (hQn_sub.trans fun _ h ↦ h.1.1))
  have hcl_u : ∀ u ∈ Metric.ball u₀ ρ,
      Φ (u, 0) ∈ closure W_pos ∧ Φ (u, 0) ∈ closure W_neg := by
    intro u hu
    have hΦu_cont : ContinuousAt Φ (u, (0 : ℝ)) := by
      have hsrc_u : (u, (0 : ℝ)) ∈ H.source :=
        (hQb_sub ⟨hu, by linarith, hδ⟩).1.1
      have hcH : ContinuousAt H (u, (0 : ℝ)) :=
        H.continuousOn.continuousAt (H.open_source.mem_nhds hsrc_u)
      simpa [hH_coe] using hcH
    constructor
    · have ht : Tendsto (fun n : ℕ ↦ Φ (u, δ / (n + 2 : ℝ))) atTop (𝓝 (Φ (u, 0))) := by
        have h0 : Tendsto (fun n : ℕ ↦ (u, δ / (n + 2 : ℝ))) atTop (𝓝 (u, (0 : ℝ))) :=
          tendsto_const_nhds.prodMk_nhds
            (by simpa [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
              (tendsto_const_div_atTop_nhds_zero_nat δ).comp (tendsto_add_atTop_nat 2))
        exact hΦu_cont.tendsto.comp h0
      refine mem_closure_of_tendsto ht (.of_forall fun n ↦ ?_)
      exact ⟨(u, δ / (n + 2 : ℝ)), ⟨hu, by positivity,
        div_lt_self hδ (by linarith : (1 : ℝ) < (n : ℝ) + 2)⟩, rfl⟩
    · have ht : Tendsto (fun n : ℕ ↦ Φ (u, -(δ / (n + 2 : ℝ)))) atTop (𝓝 (Φ (u, 0))) := by
        have h0 : Tendsto (fun n : ℕ ↦ (u, -(δ / (n + 2 : ℝ)))) atTop (𝓝 (u, (0 : ℝ))) :=
          tendsto_const_nhds.prodMk_nhds
            (by simpa [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
              ((tendsto_const_div_atTop_nhds_zero_nat δ).comp (tendsto_add_atTop_nat 2)).neg)
        exact hΦu_cont.tendsto.comp h0
      refine mem_closure_of_tendsto ht (.of_forall fun n ↦ ?_)
      exact ⟨(u, -(δ / (n + 2 : ℝ))), ⟨hu,
        neg_lt_neg (div_lt_self hδ (by linarith : (1 : ℝ) < (n : ℝ) + 2)),
        neg_lt_zero.mpr (by positivity)⟩, rfl⟩
  have hcl_w' : ∀ w' ∈ A₀, η w' ∈ W_box →
      η w' ∈ closure W_pos ∧ η w' ∈ closure W_neg := by
    intro w' hw' hmem
    obtain ⟨q, hq, hΦq⟩ := hmem
    have hv := hQb_sub hq
    by_cases hw'O : w' ∈ O_w
    · have hcw'_src : (c w', (0 : ℝ)) ∈ H.source := hw'O.2.2
      have hΦ_cw' : Φ (c w', 0) = η w' := by simp [Φ, g, c.left_inv hw'O.1]
      have heq_H : H q = H (c w', 0) := by simpa [hH_coe, hΦ_cw'] using hΦq
      have hq_eq : q = (c w', 0) := H.injOn hv.1.1 hcw'_src heq_H
      have hcw'_ball : c w' ∈ Metric.ball u₀ ρ := by simpa [hq_eq] using hq.1
      rw [← hΦ_cw']
      exact hcl_u (c w') hcw'_ball
    · exact (hv.2.2 ⟨w', ⟨hA₀_sub hw', hw'O⟩, hΦq.symm⟩).elim
  refine ⟨W_box, W_pos, W_neg,
    hH_open_img Q_box (Metric.isOpen_ball.prod isOpen_Ioo) (hQb_sub.trans fun _ h ↦ h.1.1),
    hH_open_img Q_pos (Metric.isOpen_ball.prod isOpen_Ioo) (hQp_sub.trans fun _ h ↦ h.1.1),
    hH_open_img Q_neg (Metric.isOpen_ball.prod isOpen_Ioo) (hQn_sub.trans fun _ h ↦ h.1.1),
    ⟨(u₀, 0), ⟨Metric.mem_ball_self hρ, by linarith, hδ⟩, hΦ0⟩,
    hWb_sub_B,
    hWp_conn, hWn_conn,
    hWp_sub_avoid, hWn_sub_avoid,
    hWb_inter,
    by rw [← hΦ0]; exact (hcl_u u₀ (Metric.mem_ball_self hρ)).1,
    by rw [← hΦ0]; exact (hcl_u u₀ (Metric.mem_ball_self hρ)).2,
    hcl_w'⟩

end LocalCylinder

section FrontierPartition

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [T2Space M] [SecondCountableTopology M] in
/-- If `z_bot, z_top ∈ B \ Σ` lie in different connected components of `B \ Σ`
(where `Σ = η '' A₀` for a connected open `A₀ = A_cl ∩ η⁻¹(B)` inside compact
`A_cl`) and some point `η w₀ ∈ Σ` lies in the closure of both
`P := connectedComponentIn (B \ Σ) z_bot` and its complement in `B \ Σ`, then
`B ∩ frontier P = Σ`. -/
public theorem ball_frontier_eq_of_not_mem_component_of_injOn
    (hdim : Module.finrank ℝ E = 3)
    {B : Set E} (hBo : IsOpen B)
    {η : M → E} (hη_smooth : ContMDiff IP 𝓘(ℝ, E) 2 η)
    {A_cl : Set M} (hη_inj : InjOn η A_cl) (hA_cl_compact : IsCompact A_cl)
    {A₀ : Set M} (hA₀_open : IsOpen A₀) (hA₀_conn : IsConnected A₀)
    (hA₀_sub : A₀ ⊆ A_cl)
    (hA₀_in_B : ∀ x ∈ A₀, η x ∈ B)
    (hA₀_eq : A₀ = A_cl ∩ η ⁻¹' B)
    (hη_imm : ∀ x ∈ A₀, Injective (mfderiv IP 𝓘(ℝ, E) η x))
    {z_bot : E}
    (htrans : ∃ w₀ ∈ A₀,
      (∀ U ∈ 𝓝 (η w₀), (U ∩ connectedComponentIn (B \ η '' A₀) z_bot).Nonempty) ∧
      (∀ U ∈ 𝓝 (η w₀),
        (U ∩ ((B \ η '' A₀) \ connectedComponentIn (B \ η '' A₀) z_bot)).Nonempty)) :
    B ∩ frontier (connectedComponentIn (B \ η '' A₀) z_bot) = η '' A₀ := by
  let S_img : Set E := η '' A₀
  let Ω : Set E := B \ S_img
  let P : Set E := connectedComponentIn Ω z_bot
  let Q : Set E := Ω \ P
  have hΩ_eq : Ω = B \ η '' A_cl := by
    ext z
    constructor
    · rintro ⟨hzB, hnot⟩
      refine ⟨hzB, ?_⟩
      rintro ⟨x, hx, rfl⟩
      exact hnot ⟨x, hA₀_eq.symm ▸ ⟨hx, hzB⟩, rfl⟩
    · rintro ⟨hzB, hnot⟩
      exact ⟨hzB, fun ⟨x, hx, hxz⟩ ↦ hnot ⟨x, hA₀_sub hx, hxz⟩⟩
  have hΩ_open : IsOpen Ω := by
    rw [hΩ_eq]
    exact hBo.sdiff (hA_cl_compact.image hη_smooth.continuous).isClosed
  have hP_open : IsOpen P := hΩ_open.connectedComponentIn
  have hQ_open : IsOpen Q := by
    rw [isOpen_iff_forall_mem_open]
    intro z hz
    refine ⟨connectedComponentIn Ω z, ?_, hΩ_open.connectedComponentIn,
      mem_connectedComponentIn hz.1⟩
    intro y hy
    refine ⟨connectedComponentIn_subset Ω z hy, ?_⟩
    intro hyP
    have heq : connectedComponentIn Ω z = P := by
      calc connectedComponentIn Ω z
          = connectedComponentIn Ω y := connectedComponentIn_eq hy
        _ = P := (connectedComponentIn_eq hyP).symm
    exact hz.2 (heq ▸ mem_connectedComponentIn hz.1)
  have hconn_dich : ∀ W : Set E, IsConnected W → W ⊆ Ω → W ⊆ P ∨ W ⊆ Q := by
    intro W hWc hWsub
    by_cases hne : (W ∩ P).Nonempty
    · left
      obtain ⟨x, hxW, hxP⟩ := hne
      calc W ⊆ connectedComponentIn Ω x := hWc.isPreconnected.subset_connectedComponentIn hxW hWsub
        _ = P := (connectedComponentIn_eq hxP).symm
    · right
      intro y hyW
      exact ⟨hWsub hyW, fun hyP ↦ hne ⟨y, hyW, hyP⟩⟩
  -- 3-way open partition of the connected surface `A₀`.
  let S₁ : Set M := {w ∈ A₀ | (∀ U ∈ 𝓝 (η w), (U ∩ P).Nonempty) ∧
    (∀ U ∈ 𝓝 (η w), (U ∩ Q).Nonempty)}
  let S₂ : Set M := {w ∈ A₀ | ∃ U ∈ 𝓝 (η w), U ∩ Ω ⊆ P}
  let S₃ : Set M := {w ∈ A₀ | ∃ U ∈ 𝓝 (η w), U ∩ Ω ⊆ Q}
  have hcover : A₀ ⊆ S₁ ∪ (S₂ ∪ S₃) := by
    intro w hw
    obtain ⟨W_box, W_pos, W_neg, hWbo, _, _, hw_box, _, hWp_c, hWn_c,
      hWp_sub, hWn_sub, hWb_inter, hw_cp, hw_cn, _⟩ :=
      exists_local_two_sided_cylinder hdim hBo hη_smooth hη_inj
        hA_cl_compact hA₀_open hA₀_sub hA₀_in_B hη_imm hw
    have hWb_nhds : W_box ∈ 𝓝 (η w) := hWbo.mem_nhds hw_box
    rcases hconn_dich W_pos hWp_c hWp_sub with hpp | hpq <;>
    rcases hconn_dich W_neg hWn_c hWn_sub with hnp | hnq
    · right; left
      refine ⟨hw, W_box, hWb_nhds, ?_⟩
      rw [hWb_inter]; exact union_subset hpp hnp
    · left
      refine ⟨hw, fun U hU ↦ ?_, fun U hU ↦ ?_⟩
      · exact (mem_closure_iff_nhds.mp hw_cp U hU).mono (inter_subset_inter_right U hpp)
      · exact (mem_closure_iff_nhds.mp hw_cn U hU).mono (inter_subset_inter_right U hnq)
    · left
      refine ⟨hw, fun U hU ↦ ?_, fun U hU ↦ ?_⟩
      · exact (mem_closure_iff_nhds.mp hw_cn U hU).mono (inter_subset_inter_right U hnp)
      · exact (mem_closure_iff_nhds.mp hw_cp U hU).mono (inter_subset_inter_right U hpq)
    · right; right
      refine ⟨hw, W_box, hWb_nhds, ?_⟩
      rw [hWb_inter]; exact union_subset hpq hnq
  have hS₁_open : IsOpen S₁ := by
    rw [isOpen_iff_forall_mem_open]
    intro w hw
    obtain ⟨W_box, W_pos, W_neg, hWbo, _, _, hw_box, _, hWp_c, hWn_c,
      hWp_sub, hWn_sub, hWb_inter, _, _, hcl_w'⟩ :=
      exists_local_two_sided_cylinder hdim hBo hη_smooth hη_inj
        hA_cl_compact hA₀_open hA₀_sub hA₀_in_B hη_imm hw.1
    refine ⟨A₀ ∩ η ⁻¹' W_box, ?_, hA₀_open.inter (hWbo.preimage hη_smooth.continuous),
      ⟨hw.1, hw_box⟩⟩
    intro w' hw'
    obtain ⟨hw'_cp, hw'_cn⟩ := hcl_w' w' hw'.1 hw'.2
    rcases hconn_dich W_pos hWp_c hWp_sub with hpp | hpq <;>
    rcases hconn_dich W_neg hWn_c hWn_sub with hnp | hnq
    · exfalso
      obtain ⟨z, hzW, hzQ⟩ := hw.2.2 W_box (hWbo.mem_nhds hw_box)
      have hzPQ : z ∈ P := by
        have : z ∈ W_box ∩ Ω := ⟨hzW, hzQ.1⟩
        rw [hWb_inter] at this
        exact this.elim (fun h ↦ hpp h) (fun h ↦ hnp h)
      exact hzQ.2 hzPQ
    · exact ⟨hw'.1,
        fun U hU ↦ (mem_closure_iff_nhds.mp hw'_cp U hU).mono (inter_subset_inter_right U hpp),
        fun U hU ↦ (mem_closure_iff_nhds.mp hw'_cn U hU).mono (inter_subset_inter_right U hnq)⟩
    · exact ⟨hw'.1,
        fun U hU ↦ (mem_closure_iff_nhds.mp hw'_cn U hU).mono (inter_subset_inter_right U hnp),
        fun U hU ↦ (mem_closure_iff_nhds.mp hw'_cp U hU).mono (inter_subset_inter_right U hpq)⟩
    · exfalso
      obtain ⟨z, hzW, hzP⟩ := hw.2.1 W_box (hWbo.mem_nhds hw_box)
      have hzPQ : z ∈ Q := by
        have : z ∈ W_box ∩ Ω := ⟨hzW, connectedComponentIn_subset Ω z_bot hzP⟩
        rw [hWb_inter] at this
        exact this.elim (fun h ↦ hpq h) (fun h ↦ hnq h)
      exact hzPQ.2 hzP
  have hS₂₃_open : IsOpen (S₂ ∪ S₃) := by
    rw [isOpen_iff_forall_mem_open]
    intro w hw
    rcases hw with ⟨hwA₀, U, hU, hsub⟩ | ⟨hwA₀, U, hU, hsub⟩
    · obtain ⟨V, hVsub, hVo, hwV⟩ := mem_nhds_iff.mp hU
      refine ⟨A₀ ∩ η ⁻¹' V, ?_, hA₀_open.inter (hVo.preimage hη_smooth.continuous), ⟨hwA₀, hwV⟩⟩
      intro w' hw'
      exact Or.inl ⟨hw'.1, V, hVo.mem_nhds hw'.2, fun z hz ↦ hsub ⟨hVsub hz.1, hz.2⟩⟩
    · obtain ⟨V, hVsub, hVo, hwV⟩ := mem_nhds_iff.mp hU
      refine ⟨A₀ ∩ η ⁻¹' V, ?_, hA₀_open.inter (hVo.preimage hη_smooth.continuous), ⟨hwA₀, hwV⟩⟩
      intro w' hw'
      exact Or.inr ⟨hw'.1, V, hVo.mem_nhds hw'.2, fun z hz ↦ hsub ⟨hVsub hz.1, hz.2⟩⟩
  have hdisj : Disjoint S₁ (S₂ ∪ S₃) := by
    rw [Set.disjoint_left]
    intro w hw1 hw23
    rcases hw23 with ⟨_, U, hU, hsub⟩ | ⟨_, U, hU, hsub⟩
    · obtain ⟨z, hzU, hzQ⟩ := hw1.2.2 U hU
      exact hzQ.2 (hsub ⟨hzU, hzQ.1⟩)
    · obtain ⟨z, hzU, hzP⟩ := hw1.2.1 U hU
      exact (hsub ⟨hzU, connectedComponentIn_subset Ω z_bot hzP⟩).2 hzP
  have hA₀_sub_S₁ : A₀ ⊆ S₁ := by
    have hne : (A₀ ∩ S₁).Nonempty := by
      obtain ⟨w₀, hw₀, h1, h2⟩ := htrans
      exact ⟨w₀, hw₀, hw₀, h1, h2⟩
    intro w hw
    by_contra hnot
    have hne23 : (A₀ ∩ (S₂ ∪ S₃)).Nonempty :=
      ⟨w, hw, (hcover hw).resolve_left hnot⟩
    have := hA₀_conn.isPreconnected S₁ (S₂ ∪ S₃) hS₁_open hS₂₃_open hcover hne hne23
    obtain ⟨x, _, hx1, hx23⟩ := this
    exact Set.disjoint_left.mp hdisj hx1 hx23
  -- Conclude `B ∩ frontier P = Σ`.
  ext z
  constructor
  · rintro ⟨hzB, hzfr⟩
    by_contra hznot
    have hzΩ : z ∈ Ω := ⟨hzB, hznot⟩
    by_cases hzP : z ∈ P
    · exact hzfr.2 (hP_open.interior_eq.symm ▸ hzP)
    · have hzQ : z ∈ Q := ⟨hzΩ, hzP⟩
      obtain ⟨y, hyQ, hyP⟩ := mem_closure_iff.mp hzfr.1 Q hQ_open hzQ
      exact hyQ.2 hyP
  · rintro ⟨w, hw, rfl⟩
    have h1 := hA₀_sub_S₁ hw
    refine ⟨hA₀_in_B w hw, ?_, ?_⟩
    · rw [mem_closure_iff_nhds]
      exact h1.2.1
    · intro hint
      have hmem : η w ∈ interior P := hint
      obtain ⟨y, hyint, hyQ⟩ := h1.2.2 (interior P) (isOpen_interior.mem_nhds hmem)
      exact hyQ.2 (interior_subset hyint)

omit [T2Space M] [SecondCountableTopology M] in
/-- If `z_bot, z_top ∈ B \ Σ` lie in different connected components of `B \ Σ`
(where `Σ = η '' A₀` for a connected open `A₀ = A_cl ∩ η⁻¹(B)` inside compact
`A_cl`) and some point `η w₀ ∈ Σ` lies in the closure of both
`P := connectedComponentIn (B \ Σ) z_bot` and its complement in `B \ Σ`, then
`B ∩ frontier P = Σ`. -/
public theorem ball_frontier_eq_of_not_mem_component
    (hdim : Module.finrank ℝ E = 3)
    {B : Set E} (hBo : IsOpen B)
    {η : M → E} (hη_smooth : ContMDiff IP 𝓘(ℝ, E) 2 η) (hη_inj : Injective η)
    {A_cl : Set M} (hA_cl_compact : IsCompact A_cl)
    {A₀ : Set M} (hA₀_open : IsOpen A₀) (hA₀_conn : IsConnected A₀)
    (hA₀_sub : A₀ ⊆ A_cl)
    (hA₀_in_B : ∀ x ∈ A₀, η x ∈ B)
    (hA₀_eq : A₀ = A_cl ∩ η ⁻¹' B)
    (hη_imm : ∀ x ∈ A₀, Injective (mfderiv IP 𝓘(ℝ, E) η x))
    {z_bot : E}
    (htrans : ∃ w₀ ∈ A₀,
      (∀ U ∈ 𝓝 (η w₀), (U ∩ connectedComponentIn (B \ η '' A₀) z_bot).Nonempty) ∧
      (∀ U ∈ 𝓝 (η w₀),
        (U ∩ ((B \ η '' A₀) \ connectedComponentIn (B \ η '' A₀) z_bot)).Nonempty)) :
    B ∩ frontier (connectedComponentIn (B \ η '' A₀) z_bot) = η '' A₀ := by
  exact ball_frontier_eq_of_not_mem_component_of_injOn hdim hBo hη_smooth hη_inj.injOn
    hA_cl_compact hA₀_open hA₀_conn hA₀_sub hA₀_in_B hA₀_eq hη_imm htrans

end FrontierPartition

section ConeCobordism

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a 4-dimensional domain `Plane × ℝ × ℝ`, a `C²` map `G : Plane × ℝ × ℝ → E`
into a 3-dimensional space whose derivative at `q₀` is surjective cuts out a
local 1-manifold homeomorphic to an open interval `Ioo (-ε) ε` near `q₀`. -/
private theorem local_regular_fiber_homeomorph_Ioo
    (hdim : Module.finrank ℝ E = 3)
    {G : (Plane × ℝ) × ℝ → E} {q₀ : (Plane × ℝ) × ℝ}
    (hG : ContDiffAt ℝ 2 G q₀)
    (hsurj : Surjective (fderiv ℝ G q₀)) :
    ∃ (N : Set ((Plane × ℝ) × ℝ)) (ε : ℝ),
      N ∈ 𝓝 q₀ ∧ 0 < ε ∧
      Nonempty (Ioo (-ε) ε ≃ₜ ({q | q ∈ N ∧ G q = G q₀} : Set ((Plane × ℝ) × ℝ))) := by
  let L : ((Plane × ℝ) × ℝ) →L[ℝ] E := fderiv ℝ G q₀
  let K : Submodule ℝ ((Plane × ℝ) × ℝ) := LinearMap.ker L.toLinearMap
  have hfinDom : Module.finrank ℝ ((Plane × ℝ) × ℝ) = 4 := by
    simp [Module.finrank_prod, Module.finrank_self]
  have hfinRange : Module.finrank ℝ (LinearMap.range L.toLinearMap) = 3 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hdim]
  have hfinK : Module.finrank ℝ K = 1 := by
    have hsum := LinearMap.finrank_range_add_finrank_ker L.toLinearMap
    rw [hfinRange, hfinDom] at hsum
    exact Nat.add_left_cancel (show 3 + Module.finrank ℝ K = 3 + 1 from hsum)
  obtain ⟨v, hvK, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show K ≠ ⊥ from by
    intro hb; rw [hb, finrank_bot] at hfinK; omega)
  have hK_span : Submodule.span ℝ {v} = K := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_singleton_le_iff_mem]; exact hvK
    · rw [finrank_span_singleton hv_ne, hfinK]
  -- Pick a linear functional `ℓ` with `ℓ v = 1`.
  have hv_pos : v ≠ 0 := hv_ne
  obtain ⟨ℓ, hℓv⟩ : ∃ ℓ : ((Plane × ℝ) × ℝ) →L[ℝ] ℝ, ℓ v = 1 := by
    obtain ⟨f, hf⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.mpr hv_pos)
    exact ⟨(‖v‖ : ℝ)⁻¹ • f, by
      simp only [smul_apply, smul_eq_mul, hf]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_pos)⟩
  let Φ : (Plane × ℝ) × ℝ → E × ℝ := fun q ↦ (G q, ℓ q)
  let T_lin : ((Plane × ℝ) × ℝ) →ₗ[ℝ] E × ℝ :=
    { toFun := fun x ↦ (L x, ℓ x)
      map_add' := fun a b ↦ by simp [map_add]
      map_smul' := fun c a ↦ by simp [map_smul] }
  have hT_inj : Injective T_lin := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hLx : L x = 0 := congrArg Prod.fst hx
    have hℓx : ℓ x = 0 := congrArg Prod.snd hx
    have hxK : x ∈ K := hLx
    rw [← hK_span, Submodule.mem_span_singleton] at hxK
    obtain ⟨c, rfl⟩ := hxK
    simp only [map_smul, hℓv, smul_eq_mul, mul_one] at hℓx
    simp [hℓx]
  have hT_bij : Bijective T_lin := by
    have hdeq : Module.finrank ℝ ((Plane × ℝ) × ℝ) = Module.finrank ℝ (E × ℝ) := by
      simp [Module.finrank_prod, hdim, hfinDom]
    exact ⟨hT_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdeq).mp hT_inj⟩
  let T : ((Plane × ℝ) × ℝ) ≃L[ℝ] E × ℝ :=
    LinearEquiv.toContinuousLinearEquiv (LinearEquiv.ofBijective T_lin hT_bij)
  have hΦ_cd : ContDiffAt ℝ 2 Φ q₀ := hG.prodMk ℓ.contDiff.contDiffAt
  have hΦ_fd : HasFDerivAt Φ (T : ((Plane × ℝ) × ℝ) →L[ℝ] E × ℝ) q₀ :=
    (hG.differentiableAt (by norm_num)).hasFDerivAt.prodMk ℓ.hasFDerivAt
  have hStrict : HasStrictFDerivAt Φ (T : ((Plane × ℝ) × ℝ) →L[ℝ] E × ℝ) q₀ :=
    hΦ_cd.hasStrictFDerivAt hΦ_fd (by norm_num)
  let H := hStrict.toOpenPartialHomeomorph Φ
  have hH_coe : (H : ((Plane × ℝ) × ℝ) → E × ℝ) = Φ := hStrict.toOpenPartialHomeomorph_coe
  have hsrc : q₀ ∈ H.source := hStrict.mem_toOpenPartialHomeomorph_source
  have htgt : Φ q₀ ∈ H.target := by simpa [hH_coe] using H.map_source hsrc
  have hnhds : {t : ℝ | (G q₀, t) ∈ H.target} ∈ 𝓝 (ℓ q₀) := by
    have hc : Continuous (fun t : ℝ ↦ (G q₀, t)) := continuous_const.prodMk continuous_id
    exact hc.continuousAt.preimage_mem_nhds (H.open_target.mem_nhds htgt)
  obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  let N : Set ((Plane × ℝ) × ℝ) := H.source ∩ ℓ ⁻¹' Ioo (ℓ q₀ - ε) (ℓ q₀ + ε)
  have hN_nhds : N ∈ 𝓝 q₀ :=
    (H.open_source.inter (isOpen_Ioo.preimage ℓ.continuous)).mem_nhds
      ⟨hsrc, by linarith, by linarith⟩
  have hmem_tgt : ∀ t ∈ Ioo (-ε) ε, (G q₀, ℓ q₀ + t) ∈ H.target := fun t ht ↦
    hε_sub (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_lt]
      exact ht)
  let toF : Ioo (-ε) ε → {q | q ∈ N ∧ G q = G q₀} := fun t ↦
    ⟨H.symm (G q₀, ℓ q₀ + t.val), by
      have ht := hmem_tgt t.val t.property
      have hΦs : Φ (H.symm (G q₀, ℓ q₀ + t.val)) = (G q₀, ℓ q₀ + t.val) := by
        simpa [hH_coe] using H.right_inv ht
      refine ⟨⟨H.map_target ht, ?_⟩, congrArg Prod.fst hΦs⟩
      change ℓ (H.symm (G q₀, ℓ q₀ + t.val)) ∈ Ioo (ℓ q₀ - ε) (ℓ q₀ + ε)
      rw [show ℓ (H.symm (G q₀, ℓ q₀ + t.val)) = ℓ q₀ + t.val from congrArg Prod.snd hΦs]
      exact ⟨by linarith [t.property.1], by linarith [t.property.2]⟩⟩
  let invF : {q | q ∈ N ∧ G q = G q₀} → Ioo (-ε) ε := fun q ↦
    ⟨ℓ q.val - ℓ q₀, ⟨by linarith [q.property.1.2.1], by linarith [q.property.1.2.2]⟩⟩
  refine ⟨N, ε, hN_nhds, hε, ⟨{
    toFun := toF
    invFun := invF
    left_inv := fun t ↦ Subtype.ext (by
      have ht := hmem_tgt t.val t.property
      have hΦs : Φ (H.symm (G q₀, ℓ q₀ + t.val)) = (G q₀, ℓ q₀ + t.val) := by
        simpa [hH_coe] using H.right_inv ht
      change ℓ (H.symm (G q₀, ℓ q₀ + t.val)) - ℓ q₀ = t.val
      rw [show ℓ (H.symm (G q₀, ℓ q₀ + t.val)) = ℓ q₀ + t.val from congrArg Prod.snd hΦs]
      ring)
    right_inv := fun q ↦ Subtype.ext (by
      change H.symm (G q₀, ℓ q₀ + (ℓ q.val - ℓ q₀)) = q.val
      have : (G q₀, ℓ q₀ + (ℓ q.val - ℓ q₀)) = H q.val := by
        rw [hH_coe]; exact Prod.ext q.property.2.symm (by ring)
      rw [this, H.left_inv q.property.1.1])
    continuous_toFun := Continuous.subtype_mk (H.continuousOn_symm.comp_continuous
      (continuous_const.prodMk (continuous_const.add continuous_subtype_val))
      fun t ↦ hmem_tgt t.val t.property) _
    continuous_invFun := Continuous.subtype_mk
      ((ℓ.continuous.comp continuous_subtype_val).sub continuous_const) _
  }⟩⟩

omit [FiniteDimensional ℝ E] in
/-- On a 4-dimensional domain `(Plane × ℝ) × ℝ`, a `C²` map `G` into a
3-dimensional space whose partial derivative with respect to the first factor
`Plane × ℝ` at `(p₀, 0)` is bijective cuts out the half-line part
`{q | q ∈ N ∧ 0 ≤ q.2 ∧ G q = G (p₀, 0)}` as a half-open interval `[0, ε)`
sending `0 ↦ (p₀, 0)`. -/
private theorem local_boundary_fiber_homeomorph_Ico
    {G : (Plane × ℝ) × ℝ → E} {p₀ : Plane × ℝ}
    (hG : ContDiffAt ℝ 2 G (p₀, 0))
    (hbij : Bijective (fderiv ℝ (fun p ↦ G (p, 0)) p₀)) :
    ∃ (N : Set ((Plane × ℝ) × ℝ)) (ε : ℝ) (hε : 0 < ε)
      (e : Ico (0 : ℝ) ε ≃ₜ ({q | q ∈ N ∧ 0 ≤ q.2 ∧ G q = G (p₀, 0)} :
        Set ((Plane × ℝ) × ℝ))),
      N ∈ 𝓝 (p₀, (0 : ℝ)) ∧
      (e ⟨0, left_mem_Ico.2 hε⟩).val = (p₀, 0) ∧
      ∀ t : Ico (0 : ℝ) ε, (e t).val.2 = t.val := by
  let L₁ : (Plane × ℝ) →L[ℝ] E := fderiv ℝ (fun p ↦ G (p, 0)) p₀
  let T_lin : ((Plane × ℝ) × ℝ) →ₗ[ℝ] E × ℝ :=
    { toFun := fun q ↦ (fderiv ℝ G (p₀, 0) q, q.2)
      map_add' := fun a b ↦ by simp [map_add]
      map_smul' := fun c a ↦ by simp [map_smul] }
  have hG_diff : DifferentiableAt ℝ G (p₀, 0) := hG.differentiableAt (by norm_num)
  have hL₁_eq : ∀ p : Plane × ℝ, L₁ p = fderiv ℝ G (p₀, 0) (p, 0) := by
    intro p
    have hd : HasFDerivAt (fun x : Plane × ℝ ↦ G (x, (0 : ℝ)))
        ((fderiv ℝ G (p₀, 0)).comp (ContinuousLinearMap.inl ℝ (Plane × ℝ) ℝ)) p₀ :=
      hG_diff.hasFDerivAt.comp p₀ ((hasFDerivAt_id p₀).prodMk (hasFDerivAt_const (0 : ℝ) p₀))
    exact congrArg (fun f : (Plane × ℝ) →L[ℝ] E ↦ f p) hd.fderiv
  have hT_inj : Injective T_lin := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨p, t⟩ hx
    have ht : t = 0 := congrArg Prod.snd hx
    subst ht
    have hp : L₁ p = 0 := by rw [hL₁_eq]; exact congrArg Prod.fst hx
    exact Prod.ext (hbij.1 (by simpa using hp)) rfl
  have hT_surj : Surjective T_lin := by
    rintro ⟨e, t⟩
    let e' : E := e - fderiv ℝ G (p₀, 0) (0, t)
    obtain ⟨p, hp⟩ := hbij.2 e'
    refine ⟨(p, t), Prod.ext ?_ rfl⟩
    change fderiv ℝ G (p₀, 0) (p, t) = e
    have hsplit : (p, t) = (p, (0 : ℝ)) + ((0 : Plane × ℝ), t) := by ext <;> simp
    rw [hsplit, map_add, ← hL₁_eq, hp]
    simp [e']
  let T : ((Plane × ℝ) × ℝ) ≃L[ℝ] E × ℝ :=
    LinearEquiv.toContinuousLinearEquiv (LinearEquiv.ofBijective T_lin ⟨hT_inj, hT_surj⟩)
  let Φ : (Plane × ℝ) × ℝ → E × ℝ := fun q ↦ (G q, q.2)
  have hΦ_cd : ContDiffAt ℝ 2 Φ (p₀, 0) := hG.prodMk contDiffAt_snd
  have hΦ_fd : HasFDerivAt Φ (T : ((Plane × ℝ) × ℝ) →L[ℝ] E × ℝ) (p₀, 0) :=
    hG_diff.hasFDerivAt.prodMk hasFDerivAt_snd
  have hStrict : HasStrictFDerivAt Φ (T : ((Plane × ℝ) × ℝ) →L[ℝ] E × ℝ) (p₀, 0) :=
    hΦ_cd.hasStrictFDerivAt hΦ_fd (by norm_num)
  let H := hStrict.toOpenPartialHomeomorph Φ
  have hH_coe : (H : ((Plane × ℝ) × ℝ) → E × ℝ) = Φ := hStrict.toOpenPartialHomeomorph_coe
  have hsrc : (p₀, (0 : ℝ)) ∈ H.source := hStrict.mem_toOpenPartialHomeomorph_source
  have htgt : (G (p₀, 0), (0 : ℝ)) ∈ H.target := by simpa [hH_coe, Φ] using H.map_source hsrc
  have hnhds : {t : ℝ | (G (p₀, 0), t) ∈ H.target} ∈ 𝓝 (0 : ℝ) := by
    have hc : Continuous (fun t : ℝ ↦ (G (p₀, 0), t)) := continuous_const.prodMk continuous_id
    exact hc.continuousAt.preimage_mem_nhds (H.open_target.mem_nhds htgt)
  obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  let N : Set ((Plane × ℝ) × ℝ) := H.source ∩ Prod.snd ⁻¹' Iio ε
  have hN_nhds : N ∈ 𝓝 (p₀, (0 : ℝ)) :=
    (H.open_source.inter (isOpen_Iio.preimage continuous_snd)).mem_nhds ⟨hsrc, hε⟩
  have hmem_tgt : ∀ t ∈ Ico (0 : ℝ) ε, (G (p₀, 0), t) ∈ H.target := fun t ht ↦
    hε_sub (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact ht.2)
  have hto_mem : ∀ t : Ico (0 : ℝ) ε,
      H.symm (G (p₀, 0), t.val) ∈ {q | q ∈ N ∧ 0 ≤ q.2 ∧ G q = G (p₀, 0)} := fun t ↦ by
    have ht := hmem_tgt t.val t.property
    have hΦs : Φ (H.symm (G (p₀, 0), t.val)) = (G (p₀, 0), t.val) := by
      simpa [hH_coe] using H.right_inv ht
    have hsnd : (H.symm (G (p₀, 0), t.val)).2 = t.val := congrArg Prod.snd hΦs
    refine ⟨⟨H.map_target ht, ?_⟩, ?_, congrArg Prod.fst hΦs⟩
    · change (H.symm (G (p₀, 0), t.val)).2 < ε; rw [hsnd]; exact t.property.2
    · rw [hsnd]; exact t.property.1
  let e : Ico (0 : ℝ) ε ≃ₜ {q | q ∈ N ∧ 0 ≤ q.2 ∧ G q = G (p₀, 0)} :=
    { toFun := fun t ↦ ⟨H.symm (G (p₀, 0), t.val), hto_mem t⟩
      invFun := fun q ↦ ⟨q.val.2, q.property.2.1, q.property.1.2⟩
      left_inv := fun t ↦ Subtype.ext (by
        have ht := hmem_tgt t.val t.property
        have hΦs : Φ (H.symm (G (p₀, 0), t.val)) = (G (p₀, 0), t.val) := by
          simpa [hH_coe] using H.right_inv ht
        exact congrArg Prod.snd hΦs)
      right_inv := fun q ↦ Subtype.ext (by
        change H.symm (G (p₀, 0), q.val.2) = q.val
        have : (G (p₀, 0), q.val.2) = H q.val := by
          rw [hH_coe]; exact Prod.ext q.property.2.2.symm rfl
        rw [this, H.left_inv q.property.1.1])
      continuous_toFun := Continuous.subtype_mk (H.continuousOn_symm.comp_continuous
        (continuous_const.prodMk continuous_subtype_val) fun t ↦ hmem_tgt t.val t.property) hto_mem
      continuous_invFun := Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _ }
  refine ⟨N, ε, hε, e, hN_nhds, ?_, ?_⟩
  · change H.symm (G (p₀, 0), (0 : ℝ)) = (p₀, 0)
    have : (G (p₀, 0), (0 : ℝ)) = H (p₀, 0) := by simp [hH_coe, Φ]
    rw [this, H.left_inv hsrc]
  · intro t
    have ht := hmem_tgt t.val t.property
    have hΦs : Φ (H.symm (G (p₀, 0), t.val)) = (G (p₀, 0), t.val) := by
      simpa [hH_coe] using H.right_inv ht
    exact congrArg Prod.snd hΦs

/-- **No unique transverse loop in a 3-ball**: if `A_cl ⊆ η⁻¹(closedBall p r)`
is compact, `A₀ = A_cl ∩ η⁻¹(ball p r)` is open, `η : M → E` is `C²` on `M`
and an injective immersion on `A₀`, `q ∈ sphere p r \ η '' (A_cl \ A₀)`, and a
`C²` loop `Γ : Circle → ball p r` meets `η '' A₀` at a unique point `(w₀, θ₀)`
and transversely there, then `False`.

Proof: apply Sard's theorem (`ContMDiff.dense_isRegularValue`) to the 4-to-3
cone map `g(w, θ, s) = η w - (Γ θ + s • (q - Γ θ))` on the boundaryless
4-manifold `A₀ × Circle × ℝ`, and apply
`TauCeti.even_ncard_of_forall_exists_homeomorph_Ico` to the compact 1-manifold
`Z = {(w, θ, s) ∈ A_cl × Circle × [0, 1] | g(w, θ, s) = y}` for a sufficiently
small regular value `y ∈ E`. Its boundary `B_Z = {z ∈ Z | s = 0}` has
cardinality `1` by the inverse function theorem at `(w₀, θ₀)`, contradicting
`Even B_Z.ncard`. -/
public theorem no_unique_transverse_loop_of_sphere_miss
    (hdim : Module.finrank ℝ E = 3)
    {p : E} {r : ℝ} (hr : 0 < r)
    {η : M → E} (hη_smooth : ContMDiff IP 𝓘(ℝ, E) 2 η)
    {A_cl : Set M} (hA_cl_compact : IsCompact A_cl)
    {A₀ : Set M} (hA₀_open : IsOpen A₀) (hA₀_sub : A₀ ⊆ A_cl)
    (hA₀_eq : A₀ = A_cl ∩ η ⁻¹' Metric.ball p r)
    {q : E} (hq_sph : q ∈ Metric.sphere p r) (hq_miss : q ∉ η '' (A_cl \ A₀))
    {Γ : Circle → E} (hΓ_smooth : ContMDiff (𝓡 1) 𝓘(ℝ, E) 2 Γ)
    (hΓ_in_B : ∀ θ : Circle, Γ θ ∈ Metric.ball p r)
    {w₀ : M} {θ₀ : Circle} (hw₀ : w₀ ∈ A₀)
    (hcross : η w₀ = Γ θ₀)
    (huniq : ∀ w ∈ A_cl, ∀ θ : Circle, η w = Γ θ → w = w₀ ∧ θ = θ₀)
    (htrans : Bijective (fun v : Plane × ℝ ↦
      fderiv ℝ (η ∘ (extChartAt IP w₀).symm) (extChartAt IP w₀ w₀) v.1 -
      fderiv ℝ (Γ ∘ (extChartAt (𝓡 1) θ₀).symm) (extChartAt (𝓡 1) θ₀ θ₀)
        (WithLp.equiv 2 (Fin 1 → ℝ) |>.symm (fun _ ↦ v.2)))) :
    False := by
  let B : Set E := Metric.ball p r
  let g_all : M × Circle × ℝ → E := fun z ↦ η z.1 - (Γ z.2.1 + z.2.2 • (q - Γ z.2.1))
  let h_all : M × Circle → E := fun z ↦ η z.1 - Γ z.2
  have hΓ_cont : Continuous Γ := hΓ_smooth.continuous
  have hη_cont : Continuous η := hη_smooth.continuous
  have hg_cont : Continuous g_all := by
    change Continuous (fun z : M × Circle × ℝ ↦ η z.1 - (Γ z.2.1 + z.2.2 • (q - Γ z.2.1)))
    fun_prop
  -- Step 1: Compactness separation on `A_cl × Circle × [0, 1]`.
  have hq_not_cl : q ∉ η '' A_cl := by
    rintro ⟨w, hw, hηw⟩
    by_cases hw0 : w ∈ A₀
    · have hB : η w ∈ B := (hA₀_eq ▸ hw0).2
      rw [hηw, Metric.mem_ball] at hB
      rw [Metric.mem_sphere] at hq_sph
      linarith
    · exact hq_miss ⟨w, ⟨hw, hw0⟩, hηw⟩
  have hcl_closed : IsClosed (η '' A_cl) := (hA_cl_compact.image hη_cont).isClosed
  obtain ⟨δ₁, hδ₁, hδ₁_disj⟩ := Metric.isOpen_iff.mp hcl_closed.isOpen_compl q hq_not_cl
  -- Maximum distance of `Γ(θ)` from `p` is strictly less than `r`.
  have hΓ_dist_lt : ∃ r' : ℝ, r' < r ∧ ∀ θ : Circle, ‖Γ θ - p‖ ≤ r' := by
    have hcont_d : Continuous (fun θ : Circle ↦ ‖Γ θ - p‖) :=
      (hΓ_cont.sub continuous_const).norm
    obtain ⟨θ_max, _, hmax⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont_d.continuousOn
    refine ⟨‖Γ θ_max - p‖, ?_, fun θ ↦ hmax (mem_univ θ)⟩
    simpa [Metric.mem_ball, dist_eq_norm] using hΓ_in_B θ_max
  obtain ⟨r', hr'_lt, hr'_le⟩ := hΓ_dist_lt
  let ρ : ℝ := min (1 / 2) (δ₁ / (8 * r))
  have hρ_pos : 0 < ρ := by positivity
  have hρ_le_half : ρ ≤ 1 / 2 := min_le_left _ _
  have hρ_mul : 2 * r * ρ < δ₁ / 2 := by
    have : ρ ≤ δ₁ / (8 * r) := min_le_right _ _
    have h1 : 2 * r * ρ ≤ 2 * r * (δ₁ / (8 * r)) :=
      mul_le_mul_of_nonneg_left this (by positivity)
    have h2 : 2 * r * (δ₁ / (8 * r)) = δ₁ / 4 := by field_simp; ring
    linarith
  let δ_sep : ℝ := min (ρ * (r - r')) (δ₁ / 2)
  have hδ_sep_pos : 0 < δ_sep := by
    have : 0 < r - r' := by linarith
    positivity
  -- Any solution `g_all (w, θ, s) = y` with `w ∈ A_cl`, `s ∈ [0, 1]`, `‖y‖ < δ_sep`
  -- must satisfy `w ∈ A₀` and `s < 1`.
  have hZ_interior : ∀ (w : M) (θ : Circle) (s : ℝ) (y : E),
      w ∈ A_cl → s ∈ Icc (0 : ℝ) 1 → ‖y‖ < δ_sep →
      g_all (w, θ, s) = y → w ∈ A₀ ∧ s < 1 := by
    intro w θ s y hw hs hy hgy
    have hη_eq : η w = Γ θ + s • (q - Γ θ) + y := by
      dsimp only [g_all] at hgy
      exact eq_add_of_sub_eq' (by simpa [add_comm] using hgy)
    by_cases hs_le : s ≤ 1 - ρ
    · have hnorm_ray : ‖Γ θ + s • (q - Γ θ) - p‖ ≤ (1 - s) * r' + s * r := by
        have hrew : Γ θ + s • (q - Γ θ) - p = (1 - s) • (Γ θ - p) + s • (q - p) := by
          simp only [sub_smul, one_smul, smul_sub]; abel
        rw [hrew]
        calc ‖(1 - s) • (Γ θ - p) + s • (q - p)‖
            ≤ ‖(1 - s) • (Γ θ - p)‖ + ‖s • (q - p)‖ := norm_add_le _ _
          _ = |1 - s| * ‖Γ θ - p‖ + |s| * ‖q - p‖ := by simp [norm_smul]
          _ = (1 - s) * ‖Γ θ - p‖ + s * r := by
              rw [abs_of_nonneg (by linarith [hs.2]), abs_of_nonneg hs.1,
                show ‖q - p‖ = r by simpa [Metric.mem_sphere, dist_eq_norm] using hq_sph]
          _ ≤ (1 - s) * r' + s * r := by
              gcongr
              · linarith [hs.2]
              · exact hr'_le θ
      have hlt_r : ‖η w - p‖ < r := by
        have hsub : η w - p = (Γ θ + s • (q - Γ θ) - p) + y := by rw [hη_eq]; abel
        rw [hsub]
        have hy1 : ‖y‖ < ρ * (r - r') := lt_of_lt_of_le hy (min_le_left _ _)
        calc ‖(Γ θ + s • (q - Γ θ) - p) + y‖
            ≤ ‖Γ θ + s • (q - Γ θ) - p‖ + ‖y‖ := norm_add_le _ _
          _ ≤ (1 - s) * r' + s * r + ‖y‖ := by linarith
          _ < (1 - s) * r' + s * r + ρ * (r - r') := by linarith
          _ ≤ r := by nlinarith [hs_le, hr'_lt]
      refine ⟨hA₀_eq.symm ▸ ⟨hw, by simpa [Metric.mem_ball, dist_eq_norm] using hlt_r⟩,
        by linarith⟩
    · have hs_gt : 1 - ρ < s := lt_of_not_ge hs_le
      have hq_dist : ‖Γ θ - q‖ ≤ 2 * r := by
        have hsub : Γ θ - q = (Γ θ - p) - (q - p) := by abel
        rw [hsub]
        calc ‖(Γ θ - p) - (q - p)‖
            ≤ ‖Γ θ - p‖ + ‖q - p‖ := norm_sub_le _ _
          _ ≤ r' + r := add_le_add (hr'_le θ)
              (by simpa [Metric.mem_sphere, dist_eq_norm] using hq_sph.le)
          _ ≤ 2 * r := by linarith
      have hball_q : η w ∈ Metric.ball q δ₁ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hrew : η w - q = (1 - s) • (Γ θ - q) + y := by
          rw [hη_eq]; simp only [sub_smul, one_smul, smul_sub]; abel
        rw [hrew]
        have hy2 : ‖y‖ < δ₁ / 2 := lt_of_lt_of_le hy (min_le_right _ _)
        calc ‖(1 - s) • (Γ θ - q) + y‖
            ≤ ‖(1 - s) • (Γ θ - q)‖ + ‖y‖ := norm_add_le _ _
          _ = |1 - s| * ‖Γ θ - q‖ + ‖y‖ := by simp [norm_smul]
          _ = (1 - s) * ‖Γ θ - q‖ + ‖y‖ := by rw [abs_of_nonneg (by linarith [hs.2])]
          _ ≤ ρ * (2 * r) + ‖y‖ := by
              gcongr
              linarith
          _ = 2 * r * ρ + ‖y‖ := by ring
          _ < δ₁ / 2 + δ₁ / 2 := by linarith [hρ_mul, hy2]
          _ = δ₁ := by ring
      exact (hδ₁_disj hball_q ⟨w, hw, rfl⟩).elim
  -- Step 2: Inverse function theorem for `h_all (w, θ) = η w - Γ θ` at `(w₀, θ₀)`.
  let cw := extChartAt IP w₀
  let cθ := extChartAt (𝓡 1) θ₀
  let e1 : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
  let u₀ : Plane := cw w₀
  let t₀ : ℝ := e1 (cθ θ₀)
  let h_chart : Plane × ℝ → E := fun v ↦
    η (cw.symm v.1) - Γ (cθ.symm (e1.symm v.2))
  have hh_cd : ContDiffAt ℝ 2 h_chart (u₀, t₀) := by
    have h1 : ContMDiffAt IP 𝓘(ℝ, E) 2 (η ∘ cw.symm) u₀ := by
      have hsymm : ContMDiffAt IP IP 2 cw.symm u₀ :=
        (contMDiffOn_extChartAt_symm (I := IP) (n := 2) w₀).contMDiffAt
          (isOpen_extChartAt_target w₀ |>.mem_nhds (cw.map_source (mem_extChartAt_source w₀)))
      have hηa : ContMDiffAt IP 𝓘(ℝ, E) 2 η (cw.symm u₀) := hη_smooth.contMDiffAt
      exact hηa.comp u₀ hsymm
    have h2 : ContDiffAt ℝ 2 (Γ ∘ cθ.symm ∘ e1.symm) t₀ := by
      have hsymm : ContMDiffAt (𝓡 1) (𝓡 1) 2 cθ.symm (cθ θ₀) :=
        (contMDiffOn_extChartAt_symm (I := 𝓡 1) (n := 2) θ₀).contMDiffAt
          (isOpen_extChartAt_target θ₀ |>.mem_nhds (cθ.map_source (mem_extChartAt_source θ₀)))
      have hΓc : ContDiffAt ℝ 2 (Γ ∘ cθ.symm) (cθ θ₀) :=
        contMDiffAt_iff_contDiffAt.mp (hΓ_smooth.contMDiffAt.comp (cθ θ₀) hsymm)
      have hΓc' : ContDiffAt ℝ 2 (Γ ∘ cθ.symm) (e1.symm t₀) := by
        simpa [t₀] using hΓc
      exact hΓc'.comp t₀ e1.symm.contDiff.contDiffAt
    have h1' : ContDiffAt ℝ 2 (η ∘ cw.symm) u₀ := contMDiffAt_iff_contDiffAt.mp h1
    exact (h1'.comp (u₀, t₀) contDiffAt_fst).sub (h2.comp (u₀, t₀) contDiffAt_snd)
  have hh_fderiv_bij : Bijective (fderiv ℝ h_chart (u₀, t₀)) := by
    have h1c : ContDiffAt ℝ 2 (η ∘ cw.symm) u₀ :=
      contMDiffAt_iff_contDiffAt.mp (by
        have hsymm : ContMDiffAt IP IP 2 cw.symm u₀ :=
          (contMDiffOn_extChartAt_symm (I := IP) (n := 2) w₀).contMDiffAt
            (isOpen_extChartAt_target w₀ |>.mem_nhds (cw.map_source (mem_extChartAt_source w₀)))
        exact hη_smooth.contMDiffAt.comp u₀ hsymm)
    have h2c : ContDiffAt ℝ 2 (Γ ∘ cθ.symm) (cθ θ₀) :=
      contMDiffAt_iff_contDiffAt.mp (by
        have hsymm : ContMDiffAt (𝓡 1) (𝓡 1) 2 cθ.symm (cθ θ₀) :=
          (contMDiffOn_extChartAt_symm (I := 𝓡 1) (n := 2) θ₀).contMDiffAt
            (isOpen_extChartAt_target θ₀ |>.mem_nhds (cθ.map_source (mem_extChartAt_source θ₀)))
        exact hΓ_smooth.contMDiffAt.comp (cθ θ₀) hsymm)
    have h1d : DifferentiableAt ℝ (η ∘ cw.symm) u₀ := h1c.differentiableAt (by norm_num)
    have h2d₀ : DifferentiableAt ℝ (Γ ∘ cθ.symm) (e1.symm t₀) := by
      simpa [t₀] using h2c.differentiableAt (by norm_num)
    have h2d : DifferentiableAt ℝ (Γ ∘ cθ.symm ∘ e1.symm) t₀ :=
      h2d₀.comp t₀ e1.symm.differentiableAt
    have hfd : HasFDerivAt h_chart
        ((fderiv ℝ (η ∘ cw.symm) u₀).comp (ContinuousLinearMap.fst ℝ Plane ℝ) -
         (fderiv ℝ (Γ ∘ cθ.symm ∘ e1.symm) t₀).comp (ContinuousLinearMap.snd ℝ Plane ℝ))
        (u₀, t₀) :=
      (h1d.hasFDerivAt.comp (u₀, t₀) (hasFDerivAt_fst (𝕜 := ℝ) (E := Plane) (F := ℝ))).sub
      (h2d.hasFDerivAt.comp (u₀, t₀) (hasFDerivAt_snd (𝕜 := ℝ) (E := Plane) (F := ℝ)))
    rw [hfd.fderiv]
    have h2eq : ∀ v : ℝ, fderiv ℝ (Γ ∘ cθ.symm ∘ e1.symm) t₀ v =
        fderiv ℝ (Γ ∘ cθ.symm) (cθ θ₀) (e1.symm v) := by
      intro v
      have hcomp := fderiv_comp t₀ h2d₀ e1.symm.differentiableAt
      have he_eq : e1.symm t₀ = cθ θ₀ := e1.symm_apply_apply (cθ θ₀)
      have hv := congrArg (fun f : ℝ →L[ℝ] E ↦ f v) hcomp
      simp only [ContinuousLinearMap.comp_apply, e1.symm.fderiv, he_eq] at hv
      exact hv
    have hfun_eq : (⇑((fderiv ℝ (η ∘ cw.symm) u₀).comp (ContinuousLinearMap.fst ℝ Plane ℝ) -
         (fderiv ℝ (Γ ∘ cθ.symm ∘ e1.symm) t₀).comp (ContinuousLinearMap.snd ℝ Plane ℝ))) =
      (fun v : Plane × ℝ ↦
        fderiv ℝ (η ∘ cw.symm) u₀ v.1 -
        fderiv ℝ (Γ ∘ cθ.symm) (cθ θ₀)
          (WithLp.equiv 2 (Fin 1 → ℝ) |>.symm (fun _ ↦ v.2))) := by
      funext v
      simp only [sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', h2eq]
      rfl
    rw [hfun_eq]
    exact htrans
  let Lh : (Plane × ℝ) ≃L[ℝ] E :=
    LinearEquiv.toContinuousLinearEquiv (LinearEquiv.ofBijective
      (fderiv ℝ h_chart (u₀, t₀)).toLinearMap hh_fderiv_bij)
  have hStrict_h : HasStrictFDerivAt h_chart (Lh : Plane × ℝ →L[ℝ] E) (u₀, t₀) :=
    hh_cd.hasStrictFDerivAt (hh_cd.differentiableAt (by norm_num)).hasFDerivAt (by norm_num)
  let Hh := hStrict_h.toOpenPartialHomeomorph h_chart
  have hHh_coe : (Hh : Plane × ℝ → E) = h_chart := hStrict_h.toOpenPartialHomeomorph_coe
  have hHh_src : (u₀, t₀) ∈ Hh.source := hStrict_h.mem_toOpenPartialHomeomorph_source
  -- Shrink `Hh.source` so `fderiv ℝ h_chart` stays bijective and chart domains hold.
  have hbij_nhds : ∀ᶠ q in 𝓝 (u₀, t₀), Bijective (fderiv ℝ h_chart q) := by
    have hcont_fd : ContinuousAt (fderiv ℝ h_chart) (u₀, t₀) :=
      hh_cd.continuousAt_fderiv (by norm_num)
    have hopen_inv : IsOpen {L : Plane × ℝ →L[ℝ] E | Bijective L} := by
      let eL : (Plane × ℝ) ≃L[ℝ] E := Lh
      have heq_set : {L : Plane × ℝ →L[ℝ] E | Bijective L} =
          (fun L : Plane × ℝ →L[ℝ] E ↦ (eL.symm : E →L[ℝ] Plane × ℝ).comp L) ⁻¹'
            {A : Plane × ℝ →L[ℝ] Plane × ℝ | IsUnit A} := by
        ext L
        constructor
        · intro hb
          have h1 : Bijective (eL.symm.toLinearEquiv.toLinearMap.comp L.toLinearMap) :=
            eL.symm.bijective.comp hb
          let u : (Plane × ℝ) ≃L[ℝ] (Plane × ℝ) :=
            (LinearEquiv.ofBijective _ h1).toContinuousLinearEquiv
          exact ⟨⟨u.toContinuousLinearMap, u.symm.toContinuousLinearMap,
            ContinuousLinearMap.ext fun x ↦ u.apply_symm_apply x,
            ContinuousLinearMap.ext fun x ↦ u.symm_apply_apply x⟩, rfl⟩
        · rintro ⟨⟨a, b, hab, hba⟩, ha⟩
          have h1 : Bijective (eL.symm.toLinearEquiv.toLinearMap.comp L.toLinearMap) := by
            have ha' : (eL.symm : E →L[ℝ] Plane × ℝ).comp L = a := ha.symm
            exact ⟨fun x y hxy ↦ by
                have hxy' : a x = a y := by
                  have := congrArg (fun f : Plane × ℝ →L[ℝ] Plane × ℝ ↦ f) ha'
                  exact (DFunLike.congr_fun ha' x).symm.trans (hxy.trans (DFunLike.congr_fun ha' y))
                have hbxy : b (a x) = b (a y) := congrArg b hxy'
                have hbx : b (a x) = x := DFunLike.congr_fun hba x
                have hby : b (a y) = y := DFunLike.congr_fun hba y
                exact hbx.symm.trans (hbxy.trans hby),
              fun y ↦ ⟨b y, by
                have hax : a (b y) = y := DFunLike.congr_fun hab y
                exact (DFunLike.congr_fun ha' (b y)).trans hax⟩⟩
          exact (eL.symm.bijective.of_comp_iff' _).mp h1
      rw [heq_set]
      exact (Units.isOpen).preimage (ContinuousLinearMap.compL ℝ (Plane × ℝ) E (Plane × ℝ)
        eL.symm.toContinuousLinearMap).continuous
    exact hcont_fd.preimage_mem_nhds (hopen_inv.mem_nhds hh_fderiv_bij)
  let U_h : Set (Plane × ℝ) := Hh.source ∩ (cw.target ×ˢ (e1 '' cθ.target)) ∩
    (Prod.fst ⁻¹' (cw.symm ⁻¹' A₀)) ∩ {q | Bijective (fderiv ℝ h_chart q)}
  have hUh_nhds : U_h ∈ 𝓝 (u₀, t₀) := by
    have h1 : Hh.source ∈ 𝓝 (u₀, t₀) := Hh.open_source.mem_nhds hHh_src
    have h2 : cw.target ×ˢ (e1 '' cθ.target) ∈ 𝓝 (u₀, t₀) :=
      ((isOpen_extChartAt_target w₀).prod
        (e1.toHomeomorph.isOpenMap _ (isOpen_extChartAt_target θ₀))).mem_nhds
        ⟨cw.map_source (mem_extChartAt_source w₀),
         ⟨cθ θ₀, cθ.map_source (mem_extChartAt_source θ₀), rfl⟩⟩
    have h3 : Prod.fst ⁻¹' (cw.symm ⁻¹' A₀) ∈ 𝓝 (u₀, t₀) := by
      have hw_inv : cw.symm u₀ = w₀ := cw.left_inv (mem_extChartAt_source w₀)
      have hc : ContinuousAt cw.symm u₀ :=
        (continuousOn_extChartAt_symm (I := IP) w₀).continuousAt
          ((isOpen_extChartAt_target w₀).mem_nhds (cw.map_source (mem_extChartAt_source w₀)))
      exact continuousAt_fst.preimage_mem_nhds
        (hc.preimage_mem_nhds (hA₀_open.mem_nhds (hw_inv ▸ hw₀)))
    exact inter_mem (inter_mem (inter_mem h1 h2) h3) hbij_nhds
  obtain ⟨U_h₀, hUh₀_sub, hUh₀_open, hUh₀_mem⟩ := mem_nhds_iff.mp hUh_nhds
  let V_M : Set (M × Circle) :=
    (cw.source ×ˢ cθ.source) ∩ (fun p ↦ (cw p.1, e1 (cθ p.2))) ⁻¹' U_h₀
  have hVM_open : IsOpen V_M := by
    have hcont_c : ContinuousOn (fun p : M × Circle ↦ (cw p.1, e1 (cθ p.2)))
        (cw.source ×ˢ cθ.source) :=
      ((continuousOn_extChartAt (I := IP) w₀).comp continuousOn_fst
        (fun p (hp : p ∈ cw.source ×ˢ cθ.source) ↦ hp.1)).prodMk
      (e1.continuous.comp_continuousOn
        ((continuousOn_extChartAt (I := 𝓡 1) θ₀).comp continuousOn_snd
          (fun p (hp : p ∈ cw.source ×ˢ cθ.source) ↦ hp.2)))
    exact hcont_c.isOpen_inter_preimage
      ((isOpen_extChartAt_source w₀).prod (isOpen_extChartAt_source θ₀)) hUh₀_open
  have hVM_mem : (w₀, θ₀) ∈ V_M := ⟨⟨mem_extChartAt_source w₀, mem_extChartAt_source θ₀⟩, hUh₀_mem⟩
  -- Outside `V_M`, the compact set `(A_cl × univ) \ V_M` has `h_all ≠ 0`, so bounded below by `δ₂ > 0`.
  let K_out : Set (M × Circle) := (A_cl ×ˢ univ) \ V_M
  have hK_out_compact : IsCompact K_out := (hA_cl_compact.prod isCompact_univ).diff hVM_open
  have hK_out_img_closed : IsClosed (h_all '' K_out) :=
    (hK_out_compact.image ((hη_cont.comp continuous_fst).sub (hΓ_cont.comp continuous_snd))).isClosed
  have h0_not_out : (0 : E) ∉ h_all '' K_out := by
    rintro ⟨⟨w, θ⟩, ⟨⟨hw, _⟩, hnot⟩, heq⟩
    have hηΓ : η w = Γ θ := sub_eq_zero.mp heq
    obtain ⟨rfl, rfl⟩ := huniq w hw θ hηΓ
    exact hnot hVM_mem
  obtain ⟨δ₂, hδ₂, hδ₂_disj⟩ := Metric.isOpen_iff.mp hK_out_img_closed.isOpen_compl 0 h0_not_out
  -- Also require `Metric.ball 0 δ₃ ⊆ Hh '' U_h₀`.
  have hHh_img_open : IsOpen (Hh '' U_h₀) :=
    Hh.isOpen_image_of_subset_source hUh₀_open (hUh₀_sub.trans fun _ h ↦ h.1.1.1)
  have h0_mem_img : (0 : E) ∈ Hh '' U_h₀ := by
    refine ⟨(u₀, t₀), hUh₀_mem, ?_⟩
    rw [hHh_coe]
    change η (cw.symm (cw w₀)) - Γ (cθ.symm (e1.symm (e1 (cθ θ₀)))) = 0
    rw [cw.left_inv (mem_extChartAt_source w₀), e1.symm_apply_apply,
      cθ.left_inv (mem_extChartAt_source θ₀), hcross, sub_self]
  obtain ⟨δ₃, hδ₃, hδ₃_sub⟩ := Metric.isOpen_iff.mp hHh_img_open 0 h0_mem_img
  -- Step 3: Pick a small regular value `y` of `g : A₀ × Circle × ℝ → E` via Sard's theorem.
  let I_dom := ModelWithCorners.prod IP (ModelWithCorners.prod (𝓡 1) 𝓘(ℝ, ℝ))
  let g_man : ↥(⟨A₀, hA₀_open⟩ : TopologicalSpace.Opens M) × Circle × ℝ → E :=
    fun z ↦ g_all (z.1.val, z.2.1, z.2.2)
  have hg_smooth : ContMDiff I_dom 𝓘(ℝ, E) 2 g_man := by
    have hη_s : ContMDiff I_dom 𝓘(ℝ, E) 2 (fun z : ↥(⟨A₀, hA₀_open⟩ : TopologicalSpace.Opens M) × Circle × ℝ ↦ η z.1.val) :=
      hη_smooth.comp (contMDiff_subtype_val.comp contMDiff_fst)
    have hΓ_s : ContMDiff I_dom 𝓘(ℝ, E) 2 (fun z : ↥(⟨A₀, hA₀_open⟩ : TopologicalSpace.Opens M) × Circle × ℝ ↦ Γ z.2.1) :=
      hΓ_smooth.comp (contMDiff_fst.comp contMDiff_snd)
    have hs_s : ContMDiff I_dom 𝓘(ℝ, ℝ) 2 (fun z : ↥(⟨A₀, hA₀_open⟩ : TopologicalSpace.Opens M) × Circle × ℝ ↦ z.2.2) :=
      contMDiff_snd.comp contMDiff_snd
    exact hη_s.sub (hΓ_s.add (hs_s.smul (contMDiff_const.sub hΓ_s)))
  have hdense : Dense {y : E | TauCeti.IsRegularValue I_dom 𝓘(ℝ, E) g_man y} :=
    hg_smooth.dense_isRegularValue (by
      have hdom : Module.finrank ℝ (Plane × (EuclideanSpace ℝ (Fin 1) × ℝ)) = 4 := by
        simp [Module.finrank_prod, Module.finrank_self]
      rw [hdom, hdim]
      norm_num)
  let δ_min : ℝ := min δ_sep (min δ₂ δ₃)
  have hδ_min_pos : 0 < δ_min := by positivity
  obtain ⟨y, hy_ball, hy_reg⟩ := hdense.inter_open_nonempty (Metric.ball 0 δ_min)
    Metric.isOpen_ball (Metric.nonempty_ball.mpr hδ_min_pos)
  have hy_norm : ‖y‖ < δ_min := by simpa [Metric.mem_ball, dist_eq_norm] using hy_ball
  have hy_sep : ‖y‖ < δ_sep := lt_of_lt_of_le hy_norm (min_le_left _ _)
  have hy_2 : ‖y‖ < δ₂ := lt_of_lt_of_le hy_norm ((min_le_right _ _).trans (min_le_left _ _))
  have hy_3 : ‖y‖ < δ₃ := lt_of_lt_of_le hy_norm ((min_le_right _ _).trans (min_le_right _ _))
  -- Step 4: Form the compact 1-manifold `Z` and its boundary `B_Z`.
  let Z : Set (M × Circle × ℝ) :=
    {z | z.1 ∈ A_cl ∧ z.2.2 ∈ Icc (0 : ℝ) 1 ∧ g_all z = y}
  let B_Z : Set ↥Z := {z | z.val.2.2 = 0}
  have hZ_closed : IsClosed Z :=
    (hA_cl_compact.isClosed.preimage continuous_fst).inter
      ((isClosed_Icc.preimage (continuous_snd.comp continuous_snd)).inter
        (isClosed_eq hg_cont continuous_const))
  have : CompactSpace ↥Z := isCompact_iff_compactSpace.mp
    ((hA_cl_compact.prod (isCompact_univ.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))).of_isClosed_subset
      hZ_closed
      fun z hz ↦ ⟨hz.1, mem_univ _, hz.2.1⟩)
  -- `B_Z.ncard = 1` (unique boundary point coming from `Hh.symm y`).
  have hBZ_card : B_Z.ncard = 1 := by
    have hy_in_img : y ∈ Hh '' U_h₀ := hδ₃_sub (by simpa [Metric.mem_ball, dist_eq_norm] using hy_3)
    obtain ⟨q₀, hq₀_U, hq₀_y⟩ := hy_in_img
    have hq₀_props := hUh₀_sub hq₀_U
    let p_uniq : M × Circle × ℝ := (cw.symm q₀.1, cθ.symm (e1.symm q₀.2), 0)
    have hp_mem : p_uniq ∈ Z := by
      refine ⟨hA₀_sub hq₀_props.1.2, ⟨le_rfl, zero_le_one⟩, ?_⟩
      change η (cw.symm q₀.1) - (Γ (cθ.symm (e1.symm q₀.2)) + (0 : ℝ) • _) = y
      simpa [hHh_coe, h_chart] using hq₀_y
    have hp_BZ : (⟨p_uniq, hp_mem⟩ : ↥Z) ∈ B_Z := rfl
    have hBZ_eq : B_Z = {⟨p_uniq, hp_mem⟩} := by
      ext ⟨⟨w, θ, s⟩, hmemZ⟩
      constructor
      · intro hs0
        change s = 0 at hs0
        subst hs0
        have hh_y : h_all (w, θ) = y := by simpa [g_all, h_all] using hmemZ.2.2
        have hin_VM : (w, θ) ∈ V_M := by
          by_contra hnot
          have hmemK : (w, θ) ∈ K_out := ⟨⟨hmemZ.1, mem_univ _⟩, hnot⟩
          exact hδ₂_disj (by simpa [Metric.mem_ball, dist_eq_norm] using hy_2) ⟨(w, θ), hmemK, hh_y⟩
        have hq_U : (cw w, e1 (cθ θ)) ∈ U_h₀ := hin_VM.2
        have hq_y : Hh (cw w, e1 (cθ θ)) = Hh q₀ := by
          rw [hq₀_y, hHh_coe]
          change η (cw.symm (cw w)) - Γ (cθ.symm (e1.symm (e1 (cθ θ)))) = y
          rw [cw.left_inv hin_VM.1.1, e1.symm_apply_apply, cθ.left_inv hin_VM.1.2]
          exact hh_y
        have hq_eq : (cw w, e1 (cθ θ)) = q₀ :=
          Hh.injOn (hUh₀_sub hq_U).1.1.1 hq₀_props.1.1.1 hq_y
        apply Subtype.ext
        have hw_eq : w = cw.symm q₀.1 := by
          rw [← congrArg Prod.fst hq_eq, cw.left_inv hin_VM.1.1]
        have hθ_eq : θ = cθ.symm (e1.symm q₀.2) := by
          rw [← congrArg Prod.snd hq_eq, e1.symm_apply_apply, cθ.left_inv hin_VM.1.2]
        exact Prod.ext hw_eq (Prod.ext hθ_eq rfl)
      · intro heq; rw [mem_singleton_iff.mp heq]; exact hp_BZ
    rw [hBZ_eq, ncard_singleton]
  -- Step 5: Every point of `B_Z` is locally `[0, ε)` and every point of `Z \ B_Z` is locally `(-ε, ε)`.
  have hB_model : ∀ z ∈ B_Z, ∃ N ∈ 𝓝 z, ∃ (ε : ℝ) (hε : 0 < ε) (e : Ico (0 : ℝ) ε ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hε⟩ : ↥Z) = z := by
    rintro ⟨⟨w, θ, s⟩, hmemZ⟩ hs0
    change s = 0 at hs0
    subst hs0
    have hh_y : h_all (w, θ) = y := by simpa [g_all, h_all] using hmemZ.2.2
    have hin_VM : (w, θ) ∈ V_M := by
      by_contra hnot
      exact hδ₂_disj (by simpa [Metric.mem_ball, dist_eq_norm] using hy_2)
        ⟨(w, θ), ⟨⟨hmemZ.1, mem_univ _⟩, hnot⟩, hh_y⟩
    let q₀ : Plane × ℝ := (cw w, e1 (cθ θ))
    have hq₀_U : q₀ ∈ U_h₀ := hin_VM.2
    have hq₀_bij : Bijective (fderiv ℝ h_chart q₀) := (hUh₀_sub hq₀_U).2
    let G_chart : (Plane × ℝ) × ℝ → E := fun z ↦
      η (cw.symm z.1.1) - (Γ (cθ.symm (e1.symm z.1.2)) + z.2 • (q - Γ (cθ.symm (e1.symm z.1.2))))
    have hG_cd : ContDiffAt ℝ 2 G_chart (q₀, 0) := by
      have h1 : ContMDiffAt IP 𝓘(ℝ, E) 2 (η ∘ cw.symm) q₀.1 := by
        have hsymm : ContMDiffAt IP IP 2 cw.symm q₀.1 :=
          (contMDiffOn_extChartAt_symm (I := IP) (n := 2) w₀).contMDiffAt
            (isOpen_extChartAt_target w₀ |>.mem_nhds (hUh₀_sub hq₀_U).1.1.2.1)
        exact hη_smooth.contMDiffAt.comp q₀.1 hsymm
      have h2 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 2 (Γ ∘ cθ.symm ∘ e1.symm) q₀.2 := by
        have he : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 1) 2 e1.symm q₀.2 :=
          contMDiffAt_iff_contDiffAt.mpr e1.symm.contDiff.contDiffAt
        have hsymm : ContMDiffAt (𝓡 1) (𝓡 1) 2 cθ.symm (e1.symm q₀.2) :=
          (contMDiffOn_extChartAt_symm (I := 𝓡 1) (n := 2) θ₀).contMDiffAt
            (isOpen_extChartAt_target θ₀ |>.mem_nhds (by
              obtain ⟨a, ha, ha_eq⟩ := (hUh₀_sub hq₀_U).1.1.2.2
              rw [← ha_eq, e1.symm_apply_apply]; exact ha))
        exact hΓ_smooth.contMDiffAt.comp q₀.2 (hsymm.comp q₀.2 he)
      have h1c : ContDiffAt ℝ 2 (η ∘ cw.symm) q₀.1 := contMDiffAt_iff_contDiffAt.mp h1
      have h2c : ContDiffAt ℝ 2 (Γ ∘ cθ.symm ∘ e1.symm) q₀.2 := contMDiffAt_iff_contDiffAt.mp h2
      let p1 : ((Plane × ℝ) × ℝ) →L[ℝ] Plane :=
        (ContinuousLinearMap.fst ℝ Plane ℝ).comp (ContinuousLinearMap.fst ℝ (Plane × ℝ) ℝ)
      let p2 : ((Plane × ℝ) × ℝ) →L[ℝ] ℝ :=
        (ContinuousLinearMap.snd ℝ Plane ℝ).comp (ContinuousLinearMap.fst ℝ (Plane × ℝ) ℝ)
      have h1' : ContDiffAt ℝ 2 ((η ∘ cw.symm) ∘ p1) (q₀, (0 : ℝ)) :=
        h1c.comp (q₀, (0 : ℝ)) p1.contDiff.contDiffAt
      have h2' : ContDiffAt ℝ 2 ((Γ ∘ cθ.symm ∘ e1.symm) ∘ p2) (q₀, (0 : ℝ)) :=
        h2c.comp (q₀, (0 : ℝ)) p2.contDiff.contDiffAt
      exact h1'.sub (h2'.add (contDiffAt_snd.smul (contDiffAt_const.sub h2')))
    have hG_part : Bijective (fderiv ℝ (fun p ↦ G_chart (p, 0)) q₀) := by
      have : (fun p ↦ G_chart (p, 0)) = h_chart := by
        funext p; simp [G_chart, h_chart]
      rw [this]; exact hq₀_bij
    obtain ⟨N_c, ε, hε, e_c, hNc_nhds, he0, he_snd⟩ :=
      local_boundary_fiber_homeomorph_Ico hG_cd hG_part
    have hG_val : G_chart (q₀, 0) = y := by
      dsimp only [G_chart, q₀, h_all, g_all] at hh_y ⊢
      simpa only [zero_smul, add_zero, cw.left_inv hin_VM.1.1, e1.symm_apply_apply,
        cθ.left_inv hin_VM.1.2] using hh_y
    -- Restrict `N_c` to chart domains and `s < 1`.
    let N_c' : Set ((Plane × ℝ) × ℝ) :=
      N_c ∩ ((cw.target ×ˢ (e1 '' cθ.target)) ×ˢ Iio (1 : ℝ)) ∩
        ((fun z : (Plane × ℝ) × ℝ ↦ cw.symm z.1.1) ⁻¹' A₀)
    have hNc'_nhds : N_c' ∈ 𝓝 (q₀, (0 : ℝ)) := by
      refine inter_mem (inter_mem hNc_nhds ?_) ?_
      · exact (((isOpen_extChartAt_target w₀).prod
            (e1.toHomeomorph.isOpenMap _ (isOpen_extChartAt_target θ₀))).prod isOpen_Iio).mem_nhds
          ⟨(hUh₀_sub hq₀_U).1.1.2, zero_lt_one⟩
      · have hproj : ContinuousAt (fun z : (Plane × ℝ) × ℝ ↦ z.1.1) (q₀, (0 : ℝ)) :=
          continuousAt_fst.comp continuousAt_fst
        have hsymm_c : ContinuousAt cw.symm q₀.1 :=
          (continuousOn_extChartAt_symm (I := IP) w₀).continuousAt
            ((isOpen_extChartAt_target w₀).mem_nhds (hUh₀_sub hq₀_U).1.1.2.1)
        exact hproj.preimage_mem_nhds
          (hsymm_c.preimage_mem_nhds (hA₀_open.mem_nhds (hUh₀_sub hq₀_U).1.2))
    have hpre_nhds : e_c ⁻¹' {q | q.val ∈ N_c'} ∈ 𝓝 (⟨0, left_mem_Ico.2 hε⟩ : Ico (0 : ℝ) ε) := by
      have hc : Continuous (fun t : Ico (0 : ℝ) ε ↦ (e_c t).val) :=
        continuous_subtype_val.comp e_c.continuous
      exact hc.continuousAt.preimage_mem_nhds (by rwa [he0])
    obtain ⟨ε', hε', hε'_sub⟩ := Metric.mem_nhds_iff.mp hpre_nhds
    let ε₁ : ℝ := min ε ε'
    have hε₁ : 0 < ε₁ := lt_min hε hε'
    let N_Z : Set ↥Z :=
      {z | (z.val.1 ∈ cw.source ∧ z.val.2.1 ∈ cθ.source) ∧
        ((cw z.val.1, e1 (cθ z.val.2.1)), z.val.2.2) ∈
          interior N_c' ∩ (fun z : (Plane × ℝ) × ℝ ↦ z.2) ⁻¹' Iio ε₁}
    have hNZ_open : IsOpen N_Z := by
      refine isOpen_iff_forall_mem_open.mpr fun z hz ↦ ?_
      let O_amb : Set (M × Circle × ℝ) :=
        (cw.source ×ˢ (cθ.source ×ˢ univ)) ∩
        (fun x : M × Circle × ℝ ↦ ((cw x.1, e1 (cθ x.2.1)), x.2.2)) ⁻¹'
          (interior N_c' ∩ Prod.snd ⁻¹' Iio ε₁)
      have hO_open : IsOpen O_amb := by
        have hcont : ContinuousOn (fun x : M × Circle × ℝ ↦ ((cw x.1, e1 (cθ x.2.1)), x.2.2))
            (cw.source ×ˢ (cθ.source ×ˢ univ)) :=
          (((continuousOn_extChartAt (I := IP) w₀).comp continuous_fst.continuousOn
              (fun x (hx : x ∈ cw.source ×ˢ (cθ.source ×ˢ univ)) ↦ hx.1)).prodMk
            (e1.continuous.comp_continuousOn
              ((continuousOn_extChartAt (I := 𝓡 1) θ₀).comp
                (continuous_fst.comp continuous_snd).continuousOn
                (fun x (hx : x ∈ cw.source ×ˢ (cθ.source ×ˢ univ)) ↦ hx.2.1)))).prodMk
            (continuous_snd.comp continuous_snd).continuousOn
        exact hcont.isOpen_inter_preimage
          ((isOpen_extChartAt_source w₀).prod ((isOpen_extChartAt_source θ₀).prod isOpen_univ))
          (isOpen_interior.inter (isOpen_Iio.preimage continuous_snd))
      exact ⟨Subtype.val ⁻¹' O_amb, fun x hx ↦ ⟨⟨hx.1.1, hx.1.2.1⟩, hx.2⟩,
        hO_open.preimage continuous_subtype_val, ⟨⟨hz.1.1, hz.1.2, mem_univ _⟩, hz.2⟩⟩
    have hz_in_NZ : (⟨(w, θ, 0), hmemZ⟩ : ↥Z) ∈ N_Z := by
      refine ⟨hin_VM.1, ?_, hε₁⟩
      exact mem_interior_iff_mem_nhds.mpr hNc'_nhds
    -- Shrink `ε₁` so `e_c` lands inside `interior N_c'`.
    have hpre_int : e_c ⁻¹' {q | q.val ∈ interior N_c'} ∈
        𝓝 (⟨0, left_mem_Ico.2 hε⟩ : Ico (0 : ℝ) ε) :=
      (continuous_subtype_val.comp e_c.continuous).continuousAt.preimage_mem_nhds
        (by
          change interior N_c' ∈ 𝓝 (e_c ⟨0, left_mem_Ico.2 hε⟩).val
          rw [he0]
          exact isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hNc'_nhds))
    obtain ⟨ε₂, hε₂, hε₂_sub⟩ := Metric.mem_nhds_iff.mp hpre_int
    let ε₀ : ℝ := min ε₁ ε₂
    have hε₀ : 0 < ε₀ := lt_min hε₁ hε₂
    let N_Z₀ : Set ↥Z :=
      {z | (z.val.1 ∈ cw.source ∧ z.val.2.1 ∈ cθ.source) ∧
        ((cw z.val.1, e1 (cθ z.val.2.1)), z.val.2.2) ∈
          interior N_c' ∩ (fun z : (Plane × ℝ) × ℝ ↦ z.2) ⁻¹' Iio ε₀}
    have hNZ₀_open : IsOpen N_Z₀ := by
      refine isOpen_iff_forall_mem_open.mpr fun z hz ↦ ?_
      let O_amb : Set (M × Circle × ℝ) :=
        (cw.source ×ˢ (cθ.source ×ˢ univ)) ∩
        (fun x : M × Circle × ℝ ↦ ((cw x.1, e1 (cθ x.2.1)), x.2.2)) ⁻¹'
          (interior N_c' ∩ Prod.snd ⁻¹' Iio ε₀)
      have hO_open : IsOpen O_amb := by
        have hcont : ContinuousOn (fun x : M × Circle × ℝ ↦ ((cw x.1, e1 (cθ x.2.1)), x.2.2))
            (cw.source ×ˢ (cθ.source ×ˢ univ)) :=
          (((continuousOn_extChartAt (I := IP) w₀).comp continuous_fst.continuousOn
              (fun x (hx : x ∈ cw.source ×ˢ (cθ.source ×ˢ univ)) ↦ hx.1)).prodMk
            (e1.continuous.comp_continuousOn
              ((continuousOn_extChartAt (I := 𝓡 1) θ₀).comp
                (continuous_fst.comp continuous_snd).continuousOn
                (fun x (hx : x ∈ cw.source ×ˢ (cθ.source ×ˢ univ)) ↦ hx.2.1)))).prodMk
            (continuous_snd.comp continuous_snd).continuousOn
        exact hcont.isOpen_inter_preimage
          ((isOpen_extChartAt_source w₀).prod ((isOpen_extChartAt_source θ₀).prod isOpen_univ))
          (isOpen_interior.inter (isOpen_Iio.preimage continuous_snd))
      exact ⟨Subtype.val ⁻¹' O_amb, fun x hx ↦ ⟨⟨hx.1.1, hx.1.2.1⟩, hx.2⟩,
        hO_open.preimage continuous_subtype_val, ⟨⟨hz.1.1, hz.1.2, mem_univ _⟩, hz.2⟩⟩
    have hz_in_NZ₀ : (⟨(w, θ, 0), hmemZ⟩ : ↥Z) ∈ N_Z₀ :=
      ⟨hin_VM.1, mem_interior_iff_mem_nhds.mpr hNc'_nhds, hε₀⟩
    have hto_NZ₀ : ∀ t : Ico (0 : ℝ) ε₀,
        let q := (e_c ⟨t.val, t.property.1, lt_of_lt_of_le t.property.2 ((min_le_left _ _).trans (min_le_left _ _))⟩).val
        (⟨(cw.symm q.1.1, cθ.symm (e1.symm q.1.2), q.2), by
          have hmem_int : q ∈ interior N_c' := hε₂_sub (by
            change dist t.val 0 < ε₂
            rw [Real.dist_eq, sub_zero, abs_of_nonneg t.property.1]
            exact lt_of_lt_of_le t.property.2 (min_le_right _ _))
          have hq' : q ∈ N_c' := interior_subset hmem_int
          refine ⟨hA₀_sub hq'.2, ⟨(e_c ⟨t.val, t.property.1, lt_of_lt_of_le t.property.2 ((min_le_left _ _).trans (min_le_left _ _))⟩).property.2.1, hq'.1.2.2.le⟩, ?_⟩
          have hGeq : G_chart q = y := by
            rw [← hG_val]
            exact (e_c ⟨t.val, t.property.1, lt_of_lt_of_le t.property.2 ((min_le_left _ _).trans (min_le_left _ _))⟩).property.2.2
          exact hGeq⟩ : ↥Z) ∈ N_Z₀ := by
      intro t
      let t' : Ico (0 : ℝ) ε := ⟨t.val, t.property.1,
        lt_of_lt_of_le t.property.2 ((min_le_left _ _).trans (min_le_left _ _))⟩
      have hmem_int : (e_c t').val ∈ interior N_c' := hε₂_sub (by
        change dist t.val 0 < ε₂
        rw [Real.dist_eq, sub_zero, abs_of_nonneg t.property.1]
        exact lt_of_lt_of_le t.property.2 (min_le_right _ _))
      have hq' : (e_c t').val ∈ N_c' := interior_subset hmem_int
      obtain ⟨a, ha, ha_eq⟩ := hq'.1.2.1.2
      have hc1 : cw (cw.symm (e_c t').val.1.1) = (e_c t').val.1.1 :=
        cw.right_inv hq'.1.2.1.1
      have hc2 : e1 (cθ (cθ.symm (e1.symm (e_c t').val.1.2))) = (e_c t').val.1.2 := by
        rw [cθ.right_inv (by rw [← ha_eq, e1.symm_apply_apply]; exact ha), e1.apply_symm_apply]
      have hlt_ε₀ : (e_c t').val.2 < ε₀ := by
        rw [he_snd t']; exact t.property.2
      refine ⟨⟨cw.map_target hq'.1.2.1.1,
        cθ.map_target (by rw [← ha_eq, e1.symm_apply_apply]; exact ha)⟩, ?_, hlt_ε₀⟩
      change ((cw (cw.symm (e_c t').val.1.1), e1 (cθ (cθ.symm (e1.symm (e_c t').val.1.2)))), (e_c t').val.2) ∈ interior N_c'
      rw [hc1, hc2]
      exact hmem_int
    have hcont_c_to : Continuous (fun t : Ico (0 : ℝ) ε₀ ↦
        (cw.symm (e_c ⟨t.val, t.property.1,
          lt_of_lt_of_le t.property.2 ((min_le_left _ _).trans (min_le_left _ _))⟩).val.1.1,
         cθ.symm (e1.symm (e_c ⟨t.val, t.property.1,
          lt_of_lt_of_le t.property.2 ((min_le_left _ _).trans (min_le_left _ _))⟩).val.1.2),
         (e_c ⟨t.val, t.property.1,
          lt_of_lt_of_le t.property.2 ((min_le_left _ _).trans (min_le_left _ _))⟩).val.2)) := by
      let emb : Ico (0 : ℝ) ε₀ → Ico (0 : ℝ) ε := fun t ↦
        ⟨t.val, t.property.1, lt_of_lt_of_le t.property.2 ((min_le_left _ _).trans (min_le_left _ _))⟩
      have hemb : Continuous emb := Continuous.subtype_mk continuous_subtype_val _
      have heq : Continuous (fun t : Ico (0 : ℝ) ε₀ ↦ (e_c (emb t)).val) :=
        continuous_subtype_val.comp (e_c.continuous.comp hemb)
      have h1 : Continuous (fun t : Ico (0 : ℝ) ε₀ ↦ cw.symm (e_c (emb t)).val.1.1) :=
        (continuousOn_extChartAt_symm (I := IP) w₀).comp_continuous
          (continuous_fst.comp (continuous_fst.comp heq))
          fun t ↦ (interior_subset (hε₂_sub (by
            change dist t.val 0 < ε₂
            rw [Real.dist_eq, sub_zero, abs_of_nonneg t.property.1]
            exact lt_of_lt_of_le t.property.2 (min_le_right _ _)))).1.2.1.1
      have h2 : Continuous (fun t : Ico (0 : ℝ) ε₀ ↦ cθ.symm (e1.symm (e_c (emb t)).val.1.2)) :=
        (continuousOn_extChartAt_symm (I := 𝓡 1) θ₀).comp_continuous
          (e1.symm.continuous.comp (continuous_snd.comp (continuous_fst.comp heq)))
          fun t ↦ by
            have ht_ball : emb t ∈ Metric.ball (⟨0, left_mem_Ico.2 hε⟩ : Ico (0 : ℝ) ε) ε₂ := by
              change dist t.val 0 < ε₂
              rw [Real.dist_eq, sub_zero, abs_of_nonneg t.property.1]
              exact lt_of_lt_of_le t.property.2 (min_le_right _ _)
            obtain ⟨a, ha, ha_eq⟩ := (interior_subset (hε₂_sub ht_ball)).1.2.1.2
            rw [← ha_eq, e1.symm_apply_apply]; exact ha
      exact h1.prodMk (h2.prodMk (continuous_snd.comp heq))
    let e_Z : Ico (0 : ℝ) ε₀ ≃ₜ N_Z₀ :=
      { toFun := fun t ↦ ⟨⟨_, _⟩, hto_NZ₀ t⟩
        invFun := fun z ↦ ⟨z.val.val.2.2, z.val.property.2.1.1, z.property.2.2⟩
        left_inv := fun t ↦ Subtype.ext (by
          let t' : Ico (0 : ℝ) ε := ⟨t.val, t.property.1,
            lt_of_lt_of_le t.property.2 ((min_le_left _ _).trans (min_le_left _ _))⟩
          exact he_snd t')
        right_inv := fun z ↦ by
          apply Subtype.ext; apply Subtype.ext
          have hq_mem : ((cw z.val.val.1, e1 (cθ z.val.val.2.1)), z.val.val.2.2) ∈
              {q | q ∈ N_c ∧ 0 ≤ q.2 ∧ G_chart q = G_chart (q₀, 0)} := by
            refine ⟨(interior_subset z.property.2.1).1.1, z.val.property.2.1.1, ?_⟩
            rw [hG_val]
            simpa [G_chart, cw.left_inv z.property.1.1, e1.symm_apply_apply,
              cθ.left_inv z.property.1.2] using z.val.property.2.2
          let t_z : Ico (0 : ℝ) ε := ⟨z.val.val.2.2, z.val.property.2.1.1,
            lt_of_lt_of_le z.property.2.2 ((min_le_left _ _).trans (min_le_left _ _))⟩
          have ht_eq : e_c t_z = ⟨((cw z.val.val.1, e1 (cθ z.val.val.2.1)), z.val.val.2.2), hq_mem⟩ := by
            have hsymm_eq : e_c.symm ⟨((cw z.val.val.1, e1 (cθ z.val.val.2.1)), z.val.val.2.2), hq_mem⟩ = t_z := by
              apply Subtype.ext
              have := congrArg (fun x : {q | q ∈ N_c ∧ 0 ≤ q.2 ∧ G_chart q = G_chart (q₀, 0)} ↦ x.val.2)
                (e_c.right_inv ⟨_, hq_mem⟩)
              exact (he_snd _).symm.trans this
            rw [← hsymm_eq, e_c.apply_symm_apply]
          change (cw.symm (e_c t_z).val.1.1, cθ.symm (e1.symm (e_c t_z).val.1.2), (e_c t_z).val.2) = z.val.val
          rw [ht_eq]
          exact Prod.ext (cw.left_inv z.property.1.1)
            (Prod.ext (by rw [e1.symm_apply_apply, cθ.left_inv z.property.1.2]) rfl)
        continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk hcont_c_to _) _
        continuous_invFun := Continuous.subtype_mk
          (continuous_snd.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))) _ }
    refine ⟨N_Z₀, hNZ₀_open.mem_nhds hz_in_NZ₀, ε₀, hε₀, e_Z, ?_⟩
    apply Subtype.ext
    change (cw.symm (e_c ⟨0, left_mem_Ico.2 hε⟩).val.1.1,
      cθ.symm (e1.symm (e_c ⟨0, left_mem_Ico.2 hε⟩).val.1.2),
      (e_c ⟨0, left_mem_Ico.2 hε⟩).val.2) = (w, θ, 0)
    rw [he0]
    exact Prod.ext (cw.left_inv hin_VM.1.1)
      (Prod.ext (by rw [e1.symm_apply_apply, cθ.left_inv hin_VM.1.2]) rfl)
  -- Interior points `z ∈ Z \ B_Z` have `w ∈ A₀` and `s ∈ (0, 1)`.
  have hX_model : ∀ z ∉ B_Z, ∃ N ∈ 𝓝 z, ∃ V : Set ℝ, IsOpen V ∧ Nonempty (V ≃ₜ N) := by
    rintro ⟨⟨w, θ, s⟩, hmemZ⟩ hs_ne
    have hs_pos : 0 < s := lt_of_le_of_ne hmemZ.2.1.1 (Ne.symm hs_ne)
    obtain ⟨hwA₀, hs_lt⟩ := hZ_interior w θ s y hmemZ.1 hmemZ.2.1 hy_sep hmemZ.2.2
    let cw' := extChartAt IP w
    let cθ' := extChartAt (𝓡 1) θ
    let q₀ : (Plane × ℝ) × ℝ := ((cw' w, e1 (cθ' θ)), s)
    let G_c : (Plane × ℝ) × ℝ → E := fun x ↦
      η (cw'.symm x.1.1) - (Γ (cθ'.symm (e1.symm x.1.2)) + x.2 • (q - Γ (cθ'.symm (e1.symm x.1.2))))
    have hG_cd : ContDiffAt ℝ 2 G_c q₀ := by
      have h1 : ContMDiffAt IP 𝓘(ℝ, E) 2 (η ∘ cw'.symm) q₀.1.1 := by
        have hsymm : ContMDiffAt IP IP 2 cw'.symm q₀.1.1 :=
          (contMDiffOn_extChartAt_symm (I := IP) (n := 2) w).contMDiffAt
            (isOpen_extChartAt_target w |>.mem_nhds (cw'.map_source (mem_extChartAt_source w)))
        exact hη_smooth.contMDiffAt.comp q₀.1.1 hsymm
      have h2 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 2 (Γ ∘ cθ'.symm ∘ e1.symm) q₀.1.2 := by
        have he : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 1) 2 e1.symm q₀.1.2 :=
          contMDiffAt_iff_contDiffAt.mpr e1.symm.contDiff.contDiffAt
        have hsymm : ContMDiffAt (𝓡 1) (𝓡 1) 2 cθ'.symm (e1.symm q₀.1.2) :=
          (contMDiffOn_extChartAt_symm (I := 𝓡 1) (n := 2) θ).contMDiffAt
            (isOpen_extChartAt_target θ |>.mem_nhds (by
              rw [e1.symm_apply_apply]; exact cθ'.map_source (mem_extChartAt_source θ)))
        exact hΓ_smooth.contMDiffAt.comp q₀.1.2 (hsymm.comp q₀.1.2 he)
      have h1c : ContDiffAt ℝ 2 (η ∘ cw'.symm) q₀.1.1 := contMDiffAt_iff_contDiffAt.mp h1
      have h2c : ContDiffAt ℝ 2 (Γ ∘ cθ'.symm ∘ e1.symm) q₀.1.2 := contMDiffAt_iff_contDiffAt.mp h2
      let p1 : ((Plane × ℝ) × ℝ) →L[ℝ] Plane :=
        (ContinuousLinearMap.fst ℝ Plane ℝ).comp (ContinuousLinearMap.fst ℝ (Plane × ℝ) ℝ)
      let p2 : ((Plane × ℝ) × ℝ) →L[ℝ] ℝ :=
        (ContinuousLinearMap.snd ℝ Plane ℝ).comp (ContinuousLinearMap.fst ℝ (Plane × ℝ) ℝ)
      have h1' : ContDiffAt ℝ 2 ((η ∘ cw'.symm) ∘ p1) q₀ :=
        h1c.comp q₀ p1.contDiff.contDiffAt
      have h2' : ContDiffAt ℝ 2 ((Γ ∘ cθ'.symm ∘ e1.symm) ∘ p2) q₀ :=
        h2c.comp q₀ p2.contDiff.contDiffAt
      exact h1'.sub (h2'.add (contDiffAt_snd.smul (contDiffAt_const.sub h2')))
    have hG_surj : Surjective (fderiv ℝ G_c q₀) := by
      classical
      have hreg_pt : TauCeti.IsRegularPoint I_dom 𝓘(ℝ, E) g_man (⟨w, hwA₀⟩, θ, s) :=
        TauCeti.IsRegularValue.isRegularPoint hy_reg hmemZ.2.2
      rw [TauCeti.isRegularPoint_iff] at hreg_pt
      -- Transfer surjectivity of `mfderiv g_man` to `fderiv G_c` via the chart diffeomorphism.
      let ψ : (Plane × ℝ) × ℝ → ↥(⟨A₀, hA₀_open⟩ : TopologicalSpace.Opens M) × Circle × ℝ :=
        fun x ↦ (⟨if hx : cw'.symm x.1.1 ∈ A₀ then cw'.symm x.1.1 else w,
                  by split_ifs with hx; exact hx; exact hwA₀⟩,
                 cθ'.symm (e1.symm x.1.2), x.2)
      have hmem_A₀ : ∀ᶠ x : (Plane × ℝ) × ℝ in 𝓝 q₀, cw'.symm x.1.1 ∈ A₀ := by
        have hproj : ContinuousAt (fun x : (Plane × ℝ) × ℝ ↦ x.1.1) q₀ :=
          continuousAt_fst.comp continuousAt_fst
        have hsymm_c : ContinuousAt cw'.symm q₀.1.1 :=
          (continuousOn_extChartAt_symm (I := IP) w).continuousAt
            ((isOpen_extChartAt_target w).mem_nhds (cw'.map_source (mem_extChartAt_source w)))
        have hw_inv : cw'.symm q₀.1.1 = w := cw'.left_inv (mem_extChartAt_source w)
        exact hproj.preimage_mem_nhds
          (hsymm_c.preimage_mem_nhds (hA₀_open.mem_nhds (hw_inv ▸ hwA₀)))
      have hG_eq : G_c =ᶠ[𝓝 q₀] g_man ∘ ψ := by
        filter_upwards [hmem_A₀] with x hx
        simp [G_c, g_man, g_all, ψ, hx]
      have hψ_q₀ : ψ q₀ = (⟨w, hwA₀⟩, θ, s) := by
        have h1 : cw'.symm q₀.1.1 = w := cw'.left_inv (mem_extChartAt_source w)
        have h2 : cθ'.symm (e1.symm q₀.1.2) = θ := by
          simp [q₀, e1.symm_apply_apply, cθ'.left_inv (mem_extChartAt_source θ)]
        apply Prod.ext
        · apply Subtype.ext; simp [ψ, h1, hwA₀]
        · exact Prod.ext h2 rfl
      have hψ_md : MDifferentiableAt (𝓘(ℝ, (Plane × ℝ) × ℝ)) I_dom ψ q₀ := by
        have h2ne0 : (2 : WithTop ℕ∞) ≠ 0 := by decide
        have hfst1 : MDifferentiableAt 𝓘(ℝ, (Plane × ℝ) × ℝ) 𝓘(ℝ, Plane)
            (fun x : (Plane × ℝ) × ℝ ↦ x.1.1) q₀ :=
          (((contDiffAt_fst (𝕜 := ℝ) (E := Plane) (F := ℝ)).comp q₀
            (contDiffAt_fst (𝕜 := ℝ) (E := Plane × ℝ) (F := ℝ))).differentiableAt h2ne0)
            |>.mdifferentiableAt
        have hsnd1 : MDifferentiableAt 𝓘(ℝ, (Plane × ℝ) × ℝ) 𝓘(ℝ, ℝ)
            (fun x : (Plane × ℝ) × ℝ ↦ x.1.2) q₀ :=
          (((contDiffAt_snd (𝕜 := ℝ) (E := Plane) (F := ℝ)).comp q₀
            (contDiffAt_fst (𝕜 := ℝ) (E := Plane × ℝ) (F := ℝ))).differentiableAt h2ne0)
            |>.mdifferentiableAt
        have h1 : MDifferentiableAt 𝓘(ℝ, (Plane × ℝ) × ℝ) IP (fun x : (Plane × ℝ) × ℝ ↦ cw'.symm x.1.1) q₀ :=
          ((contMDiffOn_extChartAt_symm (I := IP) (n := 2) w).contMDiffAt
            (isOpen_extChartAt_target w |>.mem_nhds (cw'.map_source (mem_extChartAt_source w)))
          |>.mdifferentiableAt h2ne0).comp q₀ hfst1
        have h2 : MDifferentiableAt 𝓘(ℝ, (Plane × ℝ) × ℝ) (𝓡 1) (fun x : (Plane × ℝ) × ℝ ↦ cθ'.symm (e1.symm x.1.2)) q₀ :=
          ((contMDiffOn_extChartAt_symm (I := 𝓡 1) (n := 2) θ).contMDiffAt
            (isOpen_extChartAt_target θ |>.mem_nhds (by
              change e1.symm (e1 (cθ' θ)) ∈ cθ'.target
              rw [e1.symm_apply_apply]
              exact cθ'.map_source (mem_extChartAt_source θ)))
          |>.mdifferentiableAt h2ne0).comp q₀
            (e1.symm.differentiableAt.mdifferentiableAt.comp q₀ hsnd1)
        have h1_sub : MDifferentiableAt 𝓘(ℝ, (Plane × ℝ) × ℝ) IP (fun x ↦ (ψ x).1) q₀ := by
          have h1' : MDifferentiableAt 𝓘(ℝ, (Plane × ℝ) × ℝ) IP (fun x ↦ (ψ x).1.val) q₀ :=
            h1.congr_of_eventuallyEq (hmem_A₀.mono fun x hx ↦ by simp [ψ, hx])
          exact ⟨by rw [ContinuousWithinAt, nhds_subtype_eq_comap, Filter.tendsto_comap_iff]; exact h1'.1, h1'.2⟩
        exact h1_sub.prodMk (h2.prodMk differentiableAt_snd.mdifferentiableAt)
      have hψ_surj : Surjective (mfderiv 𝓘(ℝ, (Plane × ℝ) × ℝ) I_dom ψ q₀) := by
        have h2ne0 : (2 : WithTop ℕ∞) ≠ 0 := by decide
        let z₀ : ↥(⟨A₀, hA₀_open⟩ : TopologicalSpace.Opens M) × Circle × ℝ := (⟨w, hwA₀⟩, θ, s)
        let φ : ↥(⟨A₀, hA₀_open⟩ : TopologicalSpace.Opens M) × Circle × ℝ → (Plane × ℝ) × ℝ :=
          fun z ↦ ((cw' z.1.val, e1 (cθ' z.2.1)), z.2.2)
        have hφ_md : MDifferentiableAt I_dom 𝓘(ℝ, (Plane × ℝ) × ℝ) φ z₀ := by
          have hsub_md : MDifferentiableAt I_dom IP
              (fun z : ↥(⟨A₀, hA₀_open⟩ : TopologicalSpace.Opens M) × Circle × ℝ ↦ z.1.val) z₀ :=
            (contMDiff_subtype_val.comp contMDiff_fst).contMDiffAt.mdifferentiableAt h2ne0
          have h1 : MDifferentiableAt I_dom 𝓘(ℝ, Plane)
              (fun z : ↥(⟨A₀, hA₀_open⟩ : TopologicalSpace.Opens M) × Circle × ℝ ↦ cw' z.1.val) z₀ :=
            ((contMDiffAt_extChartAt (I := IP) (n := 2) (x := w)).mdifferentiableAt h2ne0).comp
              z₀ hsub_md
          have h2 : MDifferentiableAt I_dom 𝓘(ℝ, ℝ)
              (fun z : ↥(⟨A₀, hA₀_open⟩ : TopologicalSpace.Opens M) × Circle × ℝ ↦ e1 (cθ' z.2.1)) z₀ :=
            e1.differentiableAt.mdifferentiableAt.comp z₀
              (((contMDiffAt_extChartAt (I := 𝓡 1) (n := 2) (x := θ)).mdifferentiableAt h2ne0).comp
                z₀ (mdifferentiableAt_fst.comp z₀ mdifferentiableAt_snd))
          have h3 : MDifferentiableAt I_dom 𝓘(ℝ, ℝ)
              (fun z : ↥(⟨A₀, hA₀_open⟩ : TopologicalSpace.Opens M) × Circle × ℝ ↦ z.2.2) z₀ :=
            mdifferentiableAt_snd.comp z₀ mdifferentiableAt_snd
          exact (h1.prodMk_space h2).prodMk_space h3
        have hleft : ψ ∘ φ =ᶠ[𝓝 z₀] id := by
          have h1 : ∀ᶠ z : ↥(⟨A₀, hA₀_open⟩ : TopologicalSpace.Opens M) × Circle × ℝ in 𝓝 z₀,
              z.1.val ∈ cw'.source :=
            (continuous_subtype_val.comp continuous_fst).continuousAt.preimage_mem_nhds
              ((isOpen_extChartAt_source w).mem_nhds (mem_extChartAt_source w))
          have h2 : ∀ᶠ z : ↥(⟨A₀, hA₀_open⟩ : TopologicalSpace.Opens M) × Circle × ℝ in 𝓝 z₀,
              z.2.1 ∈ cθ'.source :=
            (continuous_fst.comp continuous_snd).continuousAt.preimage_mem_nhds
              ((isOpen_extChartAt_source θ).mem_nhds (mem_extChartAt_source θ))
          filter_upwards [h1, h2] with z hz1 hz2
          apply Prod.ext
          · apply Subtype.ext; simp [ψ, φ, cw'.left_inv hz1]
          · exact Prod.ext (by simp [ψ, φ, e1.symm_apply_apply, cθ'.left_inv hz2]) rfl
        have hφ_q : φ z₀ = q₀ := rfl
        have hcomp := mfderiv_comp z₀ (hφ_q ▸ hψ_md) hφ_md
        rw [hleft.mfderiv_eq, mfderiv_id] at hcomp
        intro v
        have hv := DFunLike.congr_fun hcomp.symm v
        exact ⟨(mfderiv I_dom 𝓘(ℝ, (Plane × ℝ) × ℝ) φ z₀) v, hv⟩
      have hg_md : MDifferentiableAt I_dom 𝓘(ℝ, E) g_man (ψ q₀) :=
        hg_smooth.contMDiffAt.mdifferentiableAt (by simp)
      have hcomp_m := mfderiv_comp q₀ hg_md hψ_md
      have hmf_eq : mfderiv 𝓘(ℝ, (Plane × ℝ) × ℝ) 𝓘(ℝ, E) G_c q₀ = fderiv ℝ G_c q₀ :=
        mfderiv_eq_fderiv
      rw [← hmf_eq, hG_eq.mfderiv_eq, hcomp_m]
      exact (hψ_q₀ ▸ hreg_pt).comp hψ_surj
    obtain ⟨N_c, ε, hNc_nhds, hε, ⟨e_c⟩⟩ :=
      local_regular_fiber_homeomorph_Ioo hdim hG_cd hG_surj
    have hG_val : G_c q₀ = y := by
      dsimp only [G_c, q₀]
      rw [cw'.left_inv (mem_extChartAt_source w), e1.symm_apply_apply,
        cθ'.left_inv (mem_extChartAt_source θ)]
      exact hmemZ.2.2
    let N_c' : Set ((Plane × ℝ) × ℝ) :=
      N_c ∩ ((cw'.target ×ˢ (e1 '' cθ'.target)) ×ˢ Ioo (0 : ℝ) 1) ∩
        ((fun z : (Plane × ℝ) × ℝ ↦ cw'.symm z.1.1) ⁻¹' A₀)
    have hNc'_nhds : N_c' ∈ 𝓝 q₀ := by
      refine inter_mem (inter_mem hNc_nhds ?_) ?_
      · exact (((isOpen_extChartAt_target w).prod
            (e1.toHomeomorph.isOpenMap _ (isOpen_extChartAt_target θ))).prod isOpen_Ioo).mem_nhds
          ⟨⟨cw'.map_source (mem_extChartAt_source w),
            ⟨cθ' θ, cθ'.map_source (mem_extChartAt_source θ), rfl⟩⟩, hs_pos, hs_lt⟩
      · have hproj : ContinuousAt (fun z : (Plane × ℝ) × ℝ ↦ z.1.1) q₀ :=
          continuousAt_fst.comp continuousAt_fst
        have hsymm_c : ContinuousAt cw'.symm q₀.1.1 :=
          (continuousOn_extChartAt_symm (I := IP) w).continuousAt
            ((isOpen_extChartAt_target w).mem_nhds (cw'.map_source (mem_extChartAt_source w)))
        have hw_inv : cw'.symm q₀.1.1 = w := cw'.left_inv (mem_extChartAt_source w)
        exact hproj.preimage_mem_nhds
          (hsymm_c.preimage_mem_nhds (hA₀_open.mem_nhds (hw_inv ▸ hwA₀)))
    have hV_open : IsOpen (e_c ⁻¹' {q | q.val ∈ interior N_c'}) :=
      isOpen_interior.preimage (continuous_subtype_val.comp e_c.continuous)
    let V : Set ℝ := Subtype.val '' (e_c ⁻¹' {q | q.val ∈ interior N_c'})
    have hV_isOpen : IsOpen V := isOpen_Ioo.isOpenMap_subtype_val _ hV_open
    let N_Z : Set ↥Z :=
      {z | (z.val.1 ∈ cw'.source ∧ z.val.2.1 ∈ cθ'.source) ∧
        ((cw' z.val.1, e1 (cθ' z.val.2.1)), z.val.2.2) ∈ interior N_c'}
    have hNZ_open : IsOpen N_Z := by
      refine isOpen_iff_forall_mem_open.mpr fun z hz ↦ ?_
      let O_amb : Set (M × Circle × ℝ) :=
        (cw'.source ×ˢ (cθ'.source ×ˢ univ)) ∩
        (fun x : M × Circle × ℝ ↦ ((cw' x.1, e1 (cθ' x.2.1)), x.2.2)) ⁻¹' interior N_c'
      have hO_open : IsOpen O_amb := by
        have hcont : ContinuousOn (fun x : M × Circle × ℝ ↦ ((cw' x.1, e1 (cθ' x.2.1)), x.2.2))
            (cw'.source ×ˢ (cθ'.source ×ˢ univ)) :=
          (((continuousOn_extChartAt (I := IP) w).comp continuous_fst.continuousOn
              (fun x (hx : x ∈ cw'.source ×ˢ (cθ'.source ×ˢ univ)) ↦ hx.1)).prodMk
            (e1.continuous.comp_continuousOn
              ((continuousOn_extChartAt (I := 𝓡 1) θ).comp
                (continuous_fst.comp continuous_snd).continuousOn
                (fun x (hx : x ∈ cw'.source ×ˢ (cθ'.source ×ˢ univ)) ↦ hx.2.1)))).prodMk
            (continuous_snd.comp continuous_snd).continuousOn
        exact hcont.isOpen_inter_preimage
          ((isOpen_extChartAt_source w).prod ((isOpen_extChartAt_source θ).prod isOpen_univ))
          isOpen_interior
      exact ⟨Subtype.val ⁻¹' O_amb, fun x hx ↦ ⟨⟨hx.1.1, hx.1.2.1⟩, hx.2⟩,
        hO_open.preimage continuous_subtype_val, ⟨⟨hz.1.1, hz.1.2, mem_univ _⟩, hz.2⟩⟩
    have hz_in_NZ : (⟨(w, θ, s), hmemZ⟩ : ↥Z) ∈ N_Z :=
      ⟨⟨mem_extChartAt_source w, mem_extChartAt_source θ⟩, mem_interior_iff_mem_nhds.mpr hNc'_nhds⟩
    have hto_NZ : ∀ v : V,
        let t : Ioo (-ε) ε := ⟨v.val, by obtain ⟨t', _, ht'⟩ := v.property; exact ht' ▸ t'.property⟩
        (⟨(cw'.symm (e_c t).val.1.1, cθ'.symm (e1.symm (e_c t).val.1.2), (e_c t).val.2), by
          obtain ⟨t', ht'mem, ht'eq⟩ := v.property
          have hmem_int : (e_c t).val ∈ interior N_c' := by
            have : t = t' := Subtype.ext ht'eq.symm
            rw [this]; exact ht'mem
          have hq' : (e_c t).val ∈ N_c' := interior_subset hmem_int
          refine ⟨hA₀_sub hq'.2, Ioo_subset_Icc_self hq'.1.2.2, ?_⟩
          have hGeq : G_c (e_c t).val = y := by rw [← hG_val]; exact (e_c t).property.2
          exact hGeq⟩ : ↥Z) ∈ N_Z := by
      intro v
      obtain ⟨t', ht'mem, ht'eq⟩ := v.property
      let t : Ioo (-ε) ε := ⟨v.val, ht'eq ▸ t'.property⟩
      have hmem_int : (e_c t).val ∈ interior N_c' := by
        have : t = t' := Subtype.ext ht'eq.symm
        rw [this]; exact ht'mem
      have hq' : (e_c t).val ∈ N_c' := interior_subset hmem_int
      obtain ⟨a, ha, ha_eq⟩ := hq'.1.2.1.2
      have hc1 : cw' (cw'.symm (e_c t).val.1.1) = (e_c t).val.1.1 :=
        cw'.right_inv hq'.1.2.1.1
      have hc2 : e1 (cθ' (cθ'.symm (e1.symm (e_c t).val.1.2))) = (e_c t).val.1.2 := by
        rw [cθ'.right_inv (by rw [← ha_eq, e1.symm_apply_apply]; exact ha), e1.apply_symm_apply]
      refine ⟨⟨cw'.map_target hq'.1.2.1.1,
        cθ'.map_target (by rw [← ha_eq, e1.symm_apply_apply]; exact ha)⟩, ?_⟩
      change ((cw' (cw'.symm (e_c t).val.1.1), e1 (cθ' (cθ'.symm (e1.symm (e_c t).val.1.2)))), (e_c t).val.2) ∈ interior N_c'
      rw [hc1, hc2]
      exact hmem_int
    have hcont_to : Continuous (fun v : V ↦
        let t : Ioo (-ε) ε := ⟨v.val, by obtain ⟨t', _, ht'⟩ := v.property; exact ht' ▸ t'.property⟩
        (cw'.symm (e_c t).val.1.1, cθ'.symm (e1.symm (e_c t).val.1.2), (e_c t).val.2)) := by
      let emb : V → Ioo (-ε) ε := fun v ↦
        ⟨v.val, by obtain ⟨t', _, ht'⟩ := v.property; exact ht' ▸ t'.property⟩
      have hemb : Continuous emb := Continuous.subtype_mk continuous_subtype_val _
      have heq : Continuous (fun v : V ↦ (e_c (emb v)).val) :=
        continuous_subtype_val.comp (e_c.continuous.comp hemb)
      have h1 : Continuous (fun v : V ↦ cw'.symm (e_c (emb v)).val.1.1) :=
        (continuousOn_extChartAt_symm (I := IP) w).comp_continuous
          (continuous_fst.comp (continuous_fst.comp heq))
          fun v ↦ by
            obtain ⟨t', ht'mem, ht'eq⟩ := v.property
            have : emb v = t' := Subtype.ext ht'eq.symm
            rw [this]; exact (interior_subset ht'mem).1.2.1.1
      have h2 : Continuous (fun v : V ↦ cθ'.symm (e1.symm (e_c (emb v)).val.1.2)) :=
        (continuousOn_extChartAt_symm (I := 𝓡 1) θ).comp_continuous
          (e1.symm.continuous.comp (continuous_snd.comp (continuous_fst.comp heq)))
          fun v ↦ by
            obtain ⟨t', ht'mem, ht'eq⟩ := v.property
            have : emb v = t' := Subtype.ext ht'eq.symm
            rw [this]
            obtain ⟨a, ha, ha_eq⟩ := (interior_subset ht'mem).1.2.1.2
            rw [← ha_eq, e1.symm_apply_apply]; exact ha
      exact h1.prodMk (h2.prodMk (continuous_snd.comp heq))
    let q_of_Z : N_Z → {q | q ∈ N_c ∧ G_c q = G_c q₀} := fun z ↦
      ⟨((cw' z.val.val.1, e1 (cθ' z.val.val.2.1)), z.val.val.2.2),
        (interior_subset z.property.2).1.1, by
          rw [hG_val]
          simpa [G_c, cw'.left_inv z.property.1.1, e1.symm_apply_apply,
            cθ'.left_inv z.property.1.2] using z.val.property.2.2⟩
    have hcont_q_of_Z : Continuous q_of_Z := by
      refine Continuous.subtype_mk ?_ _
      have h1 : Continuous (fun z : N_Z ↦ cw' z.val.val.1) :=
        (continuousOn_extChartAt (I := IP) w).comp_continuous
          (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))
          fun z ↦ z.property.1.1
      have h2 : Continuous (fun z : N_Z ↦ e1 (cθ' z.val.val.2.1)) :=
        e1.continuous.comp ((continuousOn_extChartAt (I := 𝓡 1) θ).comp_continuous
          (continuous_fst.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)))
          fun z ↦ z.property.1.2)
      have h3 : Continuous (fun z : N_Z ↦ z.val.val.2.2) :=
        continuous_snd.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
      exact (h1.prodMk h2).prodMk h3
    refine ⟨N_Z, hNZ_open.mem_nhds hz_in_NZ, V, hV_isOpen, ⟨{
      toFun := fun v ↦ ⟨⟨_, _⟩, hto_NZ v⟩
      invFun := fun z ↦ ⟨(e_c.symm (q_of_Z z)).val, ⟨e_c.symm (q_of_Z z), by
        change (e_c (e_c.symm (q_of_Z z))).val ∈ interior N_c'
        rw [e_c.apply_symm_apply]
        exact z.property.2, rfl⟩⟩
      left_inv := fun v ↦ Subtype.ext (by
        let t : Ioo (-ε) ε := ⟨v.val, by obtain ⟨t', _, ht'⟩ := v.property; exact ht' ▸ t'.property⟩
        have hq_eq : q_of_Z ⟨⟨_, _⟩, hto_NZ v⟩ = e_c t := by
          apply Subtype.ext
          obtain ⟨t', ht'mem, ht'eq⟩ := v.property
          have htt' : t = t' := Subtype.ext ht'eq.symm
          have hq' := interior_subset (htt' ▸ ht'mem)
          obtain ⟨a, ha, ha_eq⟩ := hq'.1.2.1.2
          have hc1 : cw' (cw'.symm (e_c t).val.1.1) = (e_c t).val.1.1 :=
            cw'.right_inv hq'.1.2.1.1
          have hc2 : e1 (cθ' (cθ'.symm (e1.symm (e_c t).val.1.2))) = (e_c t).val.1.2 := by
            rw [cθ'.right_inv (by rw [← ha_eq, e1.symm_apply_apply]; exact ha), e1.apply_symm_apply]
          exact Prod.ext (Prod.ext hc1 hc2) rfl
        change (e_c.symm (q_of_Z _)).val = v.val
        rw [hq_eq, e_c.symm_apply_apply])
      right_inv := fun z ↦ by
        apply Subtype.ext; apply Subtype.ext
        have heq_q : (e_c (e_c.symm (q_of_Z z))).val = (q_of_Z z).val :=
          congrArg Subtype.val (e_c.apply_symm_apply (q_of_Z z))
        change (cw'.symm (e_c (e_c.symm (q_of_Z z))).val.1.1,
          cθ'.symm (e1.symm (e_c (e_c.symm (q_of_Z z))).val.1.2),
          (e_c (e_c.symm (q_of_Z z))).val.2) = z.val.val
        rw [heq_q]
        exact Prod.ext (cw'.left_inv z.property.1.1)
          (Prod.ext (by rw [e1.symm_apply_apply, cθ'.left_inv z.property.1.2]) rfl)
      continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk hcont_to _) _
      continuous_invFun := Continuous.subtype_mk
        (continuous_subtype_val.comp (e_c.symm.continuous.comp hcont_q_of_Z)) _
    }⟩⟩
  have heven : Even B_Z.ncard :=
    TauCeti.even_ncard_of_forall_exists_homeomorph_Ico (Module.finrank_self ℝ) hB_model hX_model
  rw [hBZ_card] at heven
  exact (Nat.not_even_one heven)

end ConeCobordism

section SegmentSeparation

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- If a compact-closure connected embedded `C²` surface piece `η '' A₀` inside
an open 3-ball `B = Metric.ball p r` misses some point `q ∈ sphere p r` on its
boundary `η '' (A_cl \ A₀)`, and a straight segment `s ↦ z_bot + s • (z_top - z_bot)`
in `B` meets `η '' A_cl` transversely in a single interior point `η w₀` (`s₀ ∈ (0, 1)`),
then `z_bot` and `z_top` lie in different connected components of `B \ η '' A₀`, and
`B ∩ frontier (connectedComponentIn (B \ η '' A₀) z_bot) = η '' A₀`. -/
public theorem ball_separation_of_single_transverse_segment_of_injOn
    (hdim : Module.finrank ℝ E = 3)
    {p : E} {r : ℝ} (hr : 0 < r)
    {η : M → E} (hη_smooth : ContMDiff IP 𝓘(ℝ, E) 2 η)
    {A_cl : Set M} (hη_inj : InjOn η A_cl) (hA_cl_compact : IsCompact A_cl)
    {A₀ : Set M} (hA₀_open : IsOpen A₀) (hA₀_conn : IsConnected A₀)
    (hA₀_sub : A₀ ⊆ A_cl)
    (hA₀_in_B : ∀ x ∈ A₀, η x ∈ Metric.ball p r)
    (hA₀_eq : A₀ = A_cl ∩ η ⁻¹' Metric.ball p r)
    (hη_imm : ∀ x ∈ A₀, Injective (mfderiv IP 𝓘(ℝ, E) η x))
    {q : E} (hq_sph : q ∈ Metric.sphere p r) (hq_miss : q ∉ η '' (A_cl \ A₀))
    {z_bot z_top : E} (hz_bot_B : z_bot ∈ Metric.ball p r) (hz_top_B : z_top ∈ Metric.ball p r)
    (hz_bot_not : z_bot ∉ η '' A₀) (hz_top_not : z_top ∉ η '' A₀)
    {w₀ : M} {s₀ : ℝ} (hw₀ : w₀ ∈ A₀) (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1)
    (hcross : η w₀ = z_bot + s₀ • (z_top - z_bot))
    (huniq : ∀ w ∈ A_cl, ∀ s ∈ Icc (0 : ℝ) 1,
      η w = z_bot + s • (z_top - z_bot) → w = w₀ ∧ s = s₀)
    (htrans : Bijective (fun v : Plane × ℝ ↦
      fderiv ℝ (η ∘ (extChartAt IP w₀).symm) (extChartAt IP w₀ w₀) v.1 -
      v.2 • (z_top - z_bot))) :
    z_top ∉ connectedComponentIn (Metric.ball p r \ η '' A₀) z_bot ∧
    Metric.ball p r ∩ frontier (connectedComponentIn (Metric.ball p r \ η '' A₀) z_bot) =
      η '' A₀ := by
  let B : Set E := Metric.ball p r
  let S_img : Set E := η '' A₀
  let Ω : Set E := B \ S_img
  have hΩ_eq : Ω = B \ η '' A_cl := by
    ext z
    constructor
    · rintro ⟨hzB, hnot⟩
      refine ⟨hzB, ?_⟩
      rintro ⟨x, hx, rfl⟩
      exact hnot ⟨x, hA₀_eq.symm ▸ ⟨hx, hzB⟩, rfl⟩
    · rintro ⟨hzB, hnot⟩
      refine ⟨hzB, ?_⟩
      rintro ⟨x, hx, rfl⟩
      exact hnot ⟨x, hA₀_sub hx, rfl⟩
  have hΩ_open : IsOpen Ω := by
    rw [hΩ_eq]
    exact Metric.isOpen_ball.sdiff (hA_cl_compact.image hη_smooth.continuous).isClosed
  have hL_in_B : ∀ s ∈ Icc (0 : ℝ) 1, z_bot + s • (z_top - z_bot) ∈ B := by
    intro s hs
    have hEq : z_bot + s • (z_top - z_bot) = (1 - s) • z_bot + s • z_top := by
      module
    rw [hEq]
    exact (convex_ball p r) hz_bot_B hz_top_B (sub_nonneg.mpr hs.2) hs.1 (by ring)
  have hnot_mem : z_top ∉ connectedComponentIn Ω z_bot := by
    intro htop_mem
    let P : Set E := connectedComponentIn Ω z_bot
    have hP_open : IsOpen P := hΩ_open.connectedComponentIn
    have hz_bot_Ω : z_bot ∈ Ω := ⟨hz_bot_B, hz_bot_not⟩
    have hP_conn : IsConnected P :=
      ⟨⟨z_bot, mem_connectedComponentIn hz_bot_Ω⟩, isPreconnected_connectedComponentIn⟩
    have hP_path : IsPathConnected P :=
      (hP_open.isConnected_iff_isPathConnected).mp hP_conn
    obtain ⟨γ, hγ_sub⟩ := hP_path.joinedIn z_top htop_mem z_bot (mem_connectedComponentIn hz_bot_Ω)
    have hγ_Ω : ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1), γ ⟨t, ht⟩ ∈ Ω := by
      intro t ht
      exact connectedComponentIn_subset Ω z_bot (hγ_sub ⟨t, ht⟩)
    -- Step 1: Uniform ball margin ρ > 0 around γ([0,1]) inside open Ω.
    have hK_img : IsCompact (range γ) := isCompact_range γ.continuous
    have hK_sub : range γ ⊆ Ω := by
      rintro _ ⟨t, rfl⟩
      exact hγ_Ω t.val t.property
    have hρ_ex : ∃ ρ > 0, ∀ z ∈ range γ, Metric.ball z ρ ⊆ Ω := by
      have hdisj : IsClosed Ωᶜ := hΩ_open.isClosed_compl
      by_cases hne : Ωᶜ.Nonempty
      · obtain ⟨x₀, hx₀, hmin⟩ :=
          hK_img.exists_isMinOn ⟨γ 0, 0, rfl⟩ (Metric.continuous_infDist_pt Ωᶜ).continuousOn
        have hx₀_pos : 0 < Metric.infDist x₀ Ωᶜ :=
          (hdisj.notMem_iff_infDist_pos hne).mp (not_not.mpr (hK_sub hx₀))
        refine ⟨Metric.infDist x₀ Ωᶜ, hx₀_pos, fun z hz w hw ↦ ?_⟩
        by_contra hnot
        have hle : Metric.infDist z Ωᶜ ≤ dist z w := Metric.infDist_le_dist_of_mem hnot
        have hlt : dist z w < Metric.infDist x₀ Ωᶜ := by
          rw [dist_comm]; exact Metric.mem_ball.mp hw
        have hmin_z : Metric.infDist x₀ Ωᶜ ≤ Metric.infDist z Ωᶜ := hmin hz
        linarith
      · rw [not_nonempty_iff_eq_empty] at hne
        refine ⟨1, one_pos, fun z _ w _ ↦ ?_⟩
        by_contra hnot
        have : w ∈ Ωᶜ := hnot
        rw [hne] at this
        exact this
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := hρ_ex
    -- Step 2: Uniform continuity of γ gives N ≥ 2 with ‖γ(k+1/N) - γ(k/N)‖ < ρ/2.
    have huc : UniformContinuous γ := CompactSpace.uniformContinuous_of_continuous γ.continuous
    obtain ⟨δ_u, hδ_u_pos, hδ_u⟩ := Metric.uniformContinuous_iff.mp huc (ρ / 2) (by linarith)
    obtain ⟨N, hN_gt⟩ := exists_nat_gt (max 2 (1 / δ_u))
    have hN_pos : 0 < N := by
      have : (2 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN_gt
      exact_mod_cast (by linarith : (0 : ℝ) < (N : ℝ))
    have hN_inv : (1 : ℝ) / (N : ℝ) < δ_u := by
      have h1 : 1 / δ_u < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN_gt
      rw [div_lt_iff₀ (by exact_mod_cast hN_pos)]
      have h2 : 1 < (N : ℝ) * δ_u := by rwa [div_lt_iff₀ hδ_u_pos] at h1
      linarith
    let pt : ℕ → E := fun k ↦ γ ⟨min (max ((k : ℝ) / (N : ℝ)) 0) 1,
      ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩⟩
    have hpt_0 : pt 0 = z_top := by
      have h : (⟨min (max (((0 : ℕ) : ℝ) / (N : ℝ)) 0) 1,
          ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩⟩ : unitInterval) = 0 := by
        apply Subtype.ext; simp
      rw [show pt 0 = γ ⟨min (max (((0 : ℕ) : ℝ) / (N : ℝ)) 0) 1,
          ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩⟩ from rfl, h, γ.source]
    have hpt_N : pt N = z_bot := by
      have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hN_pos.ne'
      have h : (⟨min (max ((N : ℝ) / N) 0) 1,
          ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩⟩ : unitInterval) = 1 := by
        apply Subtype.ext; simp [div_self hNne]
      rw [show pt N = γ ⟨min (max ((N : ℝ) / N) 0) 1,
          ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩⟩ from rfl, h, γ.target]
    have hpt_step : ∀ k < N, ‖pt (k + 1) - pt k‖ < ρ / 2 := by
      intro k hk
      have hNne : (0 : ℝ) < N := by exact_mod_cast hN_pos
      have hk1 : ((k + 1 : ℕ) : ℝ) / N ≤ 1 := by
        rw [div_le_one hNne]; exact_mod_cast hk
      have hk0 : (0 : ℝ) ≤ (k : ℝ) / N := by positivity
      have hd : dist (⟨min (max (((k + 1 : ℕ) : ℝ) / N) 0) 1,
            ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩⟩ : unitInterval)
          ⟨min (max ((k : ℝ) / N) 0) 1,
            ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩⟩ < δ_u := by
        change |min (max (((k + 1 : ℕ) : ℝ) / N) 0) 1 - min (max ((k : ℝ) / N) 0) 1| < δ_u
        rw [max_eq_left (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / N), min_eq_left hk1,
            max_eq_left hk0, min_eq_left (by linarith [div_le_div_of_nonneg_right (by push_cast; linarith : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ)) hNne.le])]
        have hsub : ((k + 1 : ℕ) : ℝ) / N - (k : ℝ) / N = 1 / N := by
          push_cast; ring
        rw [hsub, abs_of_pos (by positivity)]
        exact hN_inv
      simpa [dist_eq_norm, pt] using hδ_u hd
    -- Step 3: Smooth curve γ_s : ℝ → E from z_top to z_bot in Ω using Real.smoothTransition.
    let γ_s : ℝ → E := fun t ↦
      pt 0 + ∑ k ∈ Finset.range N, Real.smoothTransition ((N : ℝ) * t - k) • (pt (k + 1) - pt k)
    have hγs_cd : ContDiff ℝ ∞ γ_s := by
      refine contDiff_const.add (ContDiff.sum fun k _ ↦ ?_)
      exact (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)).smul contDiff_const
    have hγs_le0 : ∀ t ≤ (0 : ℝ), γ_s t = z_top := by
      intro t ht
      have hsum : ∑ k ∈ Finset.range N,
          Real.smoothTransition ((N : ℝ) * t - k) • (pt (k + 1) - pt k) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        have hle : (N : ℝ) * t - k ≤ 0 := by
          have : (N : ℝ) * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg N) ht
          linarith [Nat.cast_nonneg (α := ℝ) k]
        rw [Real.smoothTransition.zero_of_nonpos hle, zero_smul]
      rw [show γ_s t = pt 0 + ∑ k ∈ Finset.range N,
          Real.smoothTransition ((N : ℝ) * t - k) • (pt (k + 1) - pt k) from rfl,
        hsum, add_zero, hpt_0]
    have hγs_ge1 : ∀ t ≥ (1 : ℝ), γ_s t = z_bot := by
      intro t ht
      have hsum : ∑ k ∈ Finset.range N,
          Real.smoothTransition ((N : ℝ) * t - k) • (pt (k + 1) - pt k) = pt N - pt 0 := by
        have h1 : ∀ k ∈ Finset.range N, Real.smoothTransition ((N : ℝ) * t - k) = 1 := by
          intro k hk
          have hk_lt : (k : ℝ) + 1 ≤ (N : ℝ) := by
            exact_mod_cast (Finset.mem_range.mp hk)
          have hge : 1 ≤ (N : ℝ) * t - k := by
            have : (N : ℝ) ≤ (N : ℝ) * t := le_mul_of_one_le_right (Nat.cast_nonneg N) ht
            linarith
          exact Real.smoothTransition.one_of_one_le hge
        calc ∑ k ∈ Finset.range N, Real.smoothTransition ((N : ℝ) * t - k) • (pt (k + 1) - pt k)
            = ∑ k ∈ Finset.range N, (pt (k + 1) - pt k) :=
              Finset.sum_congr rfl fun k hk ↦ by rw [h1 k hk, one_smul]
          _ = pt N - pt 0 := Finset.sum_range_sub pt N
      rw [show γ_s t = pt 0 + ∑ k ∈ Finset.range N,
          Real.smoothTransition ((N : ℝ) * t - k) • (pt (k + 1) - pt k) from rfl,
        hsum, add_sub_cancel, hpt_N]
    have hγs_in_Ω : ∀ t : ℝ, γ_s t ∈ Ω := by
      intro t
      by_cases h0 : t ≤ 0
      · rw [hγs_le0 t h0]; exact ⟨hz_top_B, hz_top_not⟩
      by_cases h1 : 1 ≤ t
      · rw [hγs_ge1 t h1]; exact ⟨hz_bot_B, hz_bot_not⟩
      push Not at h0 h1
      have hNne : (0 : ℝ) < N := by exact_mod_cast hN_pos
      let k : ℕ := ⌊(N : ℝ) * t⌋₊
      have hk_lt : k < N := by
        exact_mod_cast (Nat.floor_lt (by positivity : (0 : ℝ) ≤ (N : ℝ) * t)).mpr
          (by nlinarith)
      have hk_le : (k : ℝ) ≤ (N : ℝ) * t := Nat.floor_le (by positivity)
      have hk_succ : (N : ℝ) * t < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      have hsplit : ∑ j ∈ Finset.range N,
          Real.smoothTransition ((N : ℝ) * t - j) • (pt (j + 1) - pt j) =
          (pt k - pt 0) + Real.smoothTransition ((N : ℝ) * t - k) • (pt (k + 1) - pt k) := by
        have hrange : N = k + 1 + (N - (k + 1)) := by omega
        have hstep1 : ∑ j ∈ Finset.range N,
            Real.smoothTransition ((N : ℝ) * t - j) • (pt (j + 1) - pt j) =
            ∑ j ∈ Finset.range (k + 1 + (N - (k + 1))),
              Real.smoothTransition ((N : ℝ) * t - j) • (pt (j + 1) - pt j) :=
          congrArg (fun m ↦ ∑ j ∈ Finset.range m,
            Real.smoothTransition ((N : ℝ) * t - j) • (pt (j + 1) - pt j)) hrange
        rw [hstep1, Finset.sum_range_add, Finset.sum_range_succ]
        have htail : ∑ j ∈ Finset.range (N - (k + 1)),
            Real.smoothTransition ((N : ℝ) * t - ((k + 1 + j : ℕ) : ℝ)) •
              (pt (k + 1 + j + 1) - pt (k + 1 + j)) = 0 := by
          apply Finset.sum_eq_zero
          intro j _
          have hle : (N : ℝ) * t - ((k + 1 + j : ℕ) : ℝ) ≤ 0 := by
            push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
          rw [Real.smoothTransition.zero_of_nonpos hle, zero_smul]
        have hhead : ∑ j ∈ Finset.range k,
            Real.smoothTransition ((N : ℝ) * t - j) • (pt (j + 1) - pt j) = pt k - pt 0 := by
          calc ∑ j ∈ Finset.range k,
                Real.smoothTransition ((N : ℝ) * t - j) • (pt (j + 1) - pt j)
              = ∑ j ∈ Finset.range k, (pt (j + 1) - pt j) :=
                Finset.sum_congr rfl fun j hj ↦ by
                  have hj_le : (j : ℝ) + 1 ≤ (k : ℝ) := by
                    exact_mod_cast (Finset.mem_range.mp hj)
                  rw [Real.smoothTransition.one_of_one_le (by linarith), one_smul]
            _ = pt k - pt 0 := Finset.sum_range_sub pt k
        rw [htail, add_zero, hhead]
      have hval : γ_s t = pt k + Real.smoothTransition ((N : ℝ) * t - k) • (pt (k + 1) - pt k) := by
        rw [show γ_s t = pt 0 + ∑ j ∈ Finset.range N,
            Real.smoothTransition ((N : ℝ) * t - j) • (pt (j + 1) - pt j) from rfl, hsplit]
        abel
      rw [hval]
      apply hρ_sub (pt k) ⟨_, rfl⟩
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Real.smoothTransition.nonneg _)]
      calc Real.smoothTransition ((N : ℝ) * t - k) * ‖pt (k + 1) - pt k‖
          ≤ 1 * ‖pt (k + 1) - pt k‖ :=
            mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _) (norm_nonneg _)
        _ = ‖pt (k + 1) - pt k‖ := one_mul _
        _ < ρ / 2 := hpt_step k hk_lt
        _ < ρ := by linarith
    -- Step 4: Smooth reparametrization β : ℝ → ℝ for the straight segment, equal to id near s₀,
    -- equal to 0 near 0 and 1 near 1, and taking values in [0, 1].
    let ε_β : ℝ := min (min s₀ (1 - s₀) / 2) (1 / 16)
    have hεβ_pos : 0 < ε_β := by
      have : 0 < min s₀ (1 - s₀) := lt_min hs₀.1 (sub_pos.mpr hs₀.2)
      positivity
    have hεβ_s0 : ε_β < s₀ := by
      have : ε_β ≤ s₀ / 2 := (min_le_left _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
      linarith [hs₀.1]
    have hεβ_1s0 : ε_β < 1 - s₀ := by
      have : ε_β ≤ (1 - s₀) / 2 := (min_le_left _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
      linarith [hs₀.2]
    have hεβ_small : ε_β ≤ 1 / 16 := min_le_right _ _
    let φ₁ : ℝ → ℝ := fun u ↦ Real.smoothTransition ((u - ε_β / 2) / (ε_β / 2))
    let φ₂ : ℝ → ℝ := fun u ↦ Real.smoothTransition ((u - (1 - ε_β)) / (ε_β / 2))
    let β : ℝ → ℝ := fun u ↦ u * φ₁ u * (1 - φ₂ u) + φ₂ u
    have hβ_cd : ContDiff ℝ ∞ β := by
      have hφ₁ : ContDiff ℝ ∞ φ₁ := Real.smoothTransition.contDiff.comp
        ((contDiff_id.sub contDiff_const).div_const _)
      have hφ₂ : ContDiff ℝ ∞ φ₂ := Real.smoothTransition.contDiff.comp
        ((contDiff_id.sub contDiff_const).div_const _)
      exact ((contDiff_id.mul hφ₁).mul (contDiff_const.sub hφ₂)).add hφ₂
    have hβ_zero : ∀ u ≤ ε_β / 2, β u = 0 := by
      intro u hu
      have h1 : φ₁ u = 0 := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
      have h2 : φ₂ u = 0 := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
      simp [β, h1, h2]
    have hβ_one : ∀ u ≥ 1 - ε_β / 2, β u = 1 := by
      intro u hu
      have h2 : φ₂ u = 1 := Real.smoothTransition.one_of_one_le
        ((one_le_div (by linarith)).mpr (by linarith))
      simp [β, h2]
    have hβ_id : ∀ u ∈ Icc ε_β (1 - ε_β), β u = u := by
      intro u hu
      have h1 : φ₁ u = 1 := Real.smoothTransition.one_of_one_le
        ((one_le_div (by linarith)).mpr (by linarith [hu.1]))
      have h2 : φ₂ u = 0 := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith [hu.2]) (by linarith))
      simp [β, h1, h2]
    have hβ_Icc : ∀ u ∈ Icc (0 : ℝ) 1, β u ∈ Icc (0 : ℝ) 1 := by
      intro u hu
      have h1_0 : 0 ≤ φ₁ u := Real.smoothTransition.nonneg _
      have h1_1 : φ₁ u ≤ 1 := Real.smoothTransition.le_one _
      have h2_0 : 0 ≤ φ₂ u := Real.smoothTransition.nonneg _
      have h2_1 : φ₂ u ≤ 1 := Real.smoothTransition.le_one _
      have huφ_0 : 0 ≤ u * φ₁ u := mul_nonneg hu.1 h1_0
      have huφ_1 : u * φ₁ u ≤ 1 := by nlinarith [hu.2]
      exact ⟨by nlinarith, by nlinarith⟩
    have hβ_eq_s0 : ∀ u ∈ Icc (0 : ℝ) 1, β u = s₀ → u = s₀ := by
      intro u hu hbu
      by_cases hlow : u < ε_β
      · have h1_1 : φ₁ u ≤ 1 := Real.smoothTransition.le_one _
        have h2_0 : φ₂ u = 0 := Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
        have hlt : β u ≤ u := by
          simp only [β, h2_0, sub_zero, mul_one]
          nlinarith [hu.1]
        linarith
      by_cases hhigh : 1 - ε_β < u
      · have h1_1 : φ₁ u = 1 := Real.smoothTransition.one_of_one_le
          ((one_le_div (by linarith)).mpr (by linarith))
        have h2_0 : 0 ≤ φ₂ u := Real.smoothTransition.nonneg _
        have h2_1 : φ₂ u ≤ 1 := Real.smoothTransition.le_one _
        have hge : u ≤ β u := by
          simp only [β, h1_1, mul_one]
          nlinarith [hu.2]
        linarith
      push Not at hlow hhigh
      rwa [hβ_id u ⟨hlow, hhigh⟩] at hbu
    -- Step 5: Assemble smooth loop Γ : Circle → E.
    -- Upper semicircle (im ≥ 0): γ_s (3 * ((1 - re)/2) - 1) (constant z_top near 1, z_bot near -1).
    -- Lower semicircle (im ≤ 0): z_bot + β ((re + 1)/2) • (z_top - z_bot) (constant z_bot near -1, z_top near 1).
    let Γ_up : Circle → E := fun θ ↦ γ_s (3 * ((1 - (θ : ℂ).re) / 2) - 1)
    let Γ_lo : Circle → E := fun θ ↦ z_bot + β (((θ : ℂ).re + 1) / 2) • (z_top - z_bot)
    let Γ : Circle → E := fun θ ↦ if 0 ≤ (θ : ℂ).im then Γ_up θ else Γ_lo θ
    have hre_md : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun θ : Circle ↦ (θ : ℂ).re) := by
      have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
      have h1 : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun θ : Circle ↦ (θ : ℂ)) :=
        contMDiff_coe_sphere (E := ℂ) (n := 1)
      exact Complex.reCLM.contDiff.contMDiff.comp h1
    have him_cont : Continuous (fun θ : Circle ↦ (θ : ℂ).im) :=
      Complex.continuous_im.comp continuous_subtype_val
    have hΓup_md : ContMDiff (𝓡 1) 𝓘(ℝ, E) ∞ Γ_up := by
      have hf : ContDiff ℝ ∞ (fun x : ℝ ↦ γ_s (3 * ((1 - x) / 2) - 1)) :=
        hγs_cd.comp (((contDiff_const.mul ((contDiff_const.sub contDiff_id).div_const 2))).sub
          contDiff_const)
      exact hf.contMDiff.comp hre_md
    have hΓlo_md : ContMDiff (𝓡 1) 𝓘(ℝ, E) ∞ Γ_lo := by
      have hf : ContDiff ℝ ∞ (fun x : ℝ ↦ z_bot + β ((x + 1) / 2) • (z_top - z_bot)) :=
        contDiff_const.add ((hβ_cd.comp ((contDiff_id.add contDiff_const).div_const 2)).smul
          contDiff_const)
      exact hf.contMDiff.comp hre_md
    have hΓ_up_top : ∀ θ : Circle, 1 / 3 ≤ (θ : ℂ).re → Γ_up θ = z_top := fun θ hre ↦
      hγs_le0 _ (by linarith)
    have hΓ_up_bot : ∀ θ : Circle, (θ : ℂ).re ≤ -1 / 3 → Γ_up θ = z_bot := fun θ hre ↦
      hγs_ge1 _ (by linarith)
    have hΓ_lo_top : ∀ θ : Circle, 1 - ε_β ≤ (θ : ℂ).re → Γ_lo θ = z_top := fun θ hre ↦ by
      have h1 : β (((θ : ℂ).re + 1) / 2) = 1 := hβ_one (((θ : ℂ).re + 1) / 2) (by linarith)
      simp [Γ_lo, h1]
    have hΓ_lo_bot : ∀ θ : Circle, (θ : ℂ).re ≤ -1 + ε_β → Γ_lo θ = z_bot := fun θ hre ↦ by
      have h0 : β (((θ : ℂ).re + 1) / 2) = 0 := hβ_zero (((θ : ℂ).re + 1) / 2) (by linarith)
      simp [Γ_lo, h0]
    have hΓ_smooth : ContMDiff (𝓡 1) 𝓘(ℝ, E) 2 Γ := by
      intro θ
      by_cases him_pos : 0 < (θ : ℂ).im
      · refine (hΓup_md.contMDiffAt.of_le (by decide)).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt continuous_const him_cont).mem_nhds him_pos] with θ' hθ'
        simp [Γ, hθ'.le]
      by_cases him_neg : (θ : ℂ).im < 0
      · refine (hΓlo_md.contMDiffAt.of_le (by decide)).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt him_cont continuous_const).mem_nhds him_neg] with θ' hθ'
        simp [Γ, not_le_of_gt hθ']
      have him0 : (θ : ℂ).im = 0 := le_antisymm (not_lt.mp him_pos) (not_lt.mp him_neg)
      have hnorm : (θ : ℂ).re ^ 2 = 1 := by
        have h1 : Complex.normSq (θ : ℂ) = 1 := by
          rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
        rw [Complex.normSq_apply, him0] at h1
        linarith
      rcases sq_eq_one_iff.mp hnorm with hre1 | hrem1
      · refine (contMDiffAt_const (c := z_top)).congr_of_eventuallyEq ?_
        have hnhds : ∀ᶠ θ' : Circle in 𝓝 θ, 1 - ε_β < (θ' : ℂ).re :=
          (isOpen_lt continuous_const hre_md.continuous).mem_nhds
            (show 1 - ε_β < (θ : ℂ).re by rw [hre1]; linarith)
        filter_upwards [hnhds] with θ' hθ'
        by_cases hi : 0 ≤ (θ' : ℂ).im
        · simp [Γ, hi, hΓ_up_top θ' (by linarith)]
        · simp [Γ, hi, hΓ_lo_top θ' hθ'.le]
      · refine (contMDiffAt_const (c := z_bot)).congr_of_eventuallyEq ?_
        have hnhds : ∀ᶠ θ' : Circle in 𝓝 θ, (θ' : ℂ).re < -1 + ε_β :=
          (isOpen_lt hre_md.continuous continuous_const).mem_nhds
            (show (θ : ℂ).re < -1 + ε_β by rw [hrem1]; linarith)
        filter_upwards [hnhds] with θ' hθ'
        by_cases hi : 0 ≤ (θ' : ℂ).im
        · simp [Γ, hi, hΓ_up_bot θ' (by linarith)]
        · simp [Γ, hi, hΓ_lo_bot θ' hθ'.le]
    have hΓ_in_B : ∀ θ : Circle, Γ θ ∈ B := by
      intro θ
      by_cases hi : 0 ≤ (θ : ℂ).im
      · simp only [Γ, hi, ite_true]; exact (hγs_in_Ω _).1
      · simp only [Γ, hi, ite_false]
        have hre_bd : |(θ : ℂ).re| ≤ 1 := by
          calc |(θ : ℂ).re| ≤ ‖(θ : ℂ)‖ := Complex.abs_re_le_norm _
            _ = 1 := Circle.norm_coe θ
        have hu_mem : ((θ : ℂ).re + 1) / 2 ∈ Icc (0 : ℝ) 1 :=
          ⟨by linarith [(abs_le.mp hre_bd).1], by linarith [(abs_le.mp hre_bd).2]⟩
        exact hL_in_B _ (hβ_Icc _ hu_mem)
    -- Step 6: Unique crossing θ₀ on the open lower semicircle with re θ₀ = 2*s₀ - 1.
    let re₀ : ℝ := 2 * s₀ - 1
    have hre₀_sq : re₀ ^ 2 < 1 := by nlinarith [hs₀.1, hs₀.2]
    let im₀ : ℝ := -Real.sqrt (1 - re₀ ^ 2)
    have him₀_neg : im₀ < 0 := neg_lt_zero.mpr (Real.sqrt_pos.mpr (by linarith))
    let θ₀ : Circle := ⟨⟨re₀, im₀⟩, by
      change (⟨re₀, im₀⟩ : ℂ) ∈ Metric.sphere 0 1
      rw [mem_sphere_zero_iff_norm, Complex.norm_eq_sqrt_sq_add_sq]
      simp only [im₀, neg_sq, Real.sq_sqrt (by linarith : 0 ≤ 1 - re₀ ^ 2)]
      norm_num⟩
    have hΓ_θ₀ : Γ θ₀ = z_bot + s₀ • (z_top - z_bot) := by
      have hu₀ : ((θ₀ : ℂ).re + 1) / 2 = s₀ := by change (re₀ + 1) / 2 = s₀; ring
      have hβ₀ : β s₀ = s₀ := hβ_id s₀ ⟨hεβ_s0.le, by linarith⟩
      have hneg : ¬ (0 ≤ (θ₀ : ℂ).im) := not_le_of_gt him₀_neg
      rw [show Γ θ₀ = if 0 ≤ (θ₀ : ℂ).im then Γ_up θ₀ else Γ_lo θ₀ from rfl,
        ite_eq_right (fun h ↦ (hneg h).elim)]
      simp [Γ_lo, hu₀, hβ₀]
    have hcross_Γ : η w₀ = Γ θ₀ := hcross.trans hΓ_θ₀.symm
    have huniq_Γ : ∀ w ∈ A_cl, ∀ θ : Circle, η w = Γ θ → w = w₀ ∧ θ = θ₀ := by
      intro w hw θ heq
      by_cases hi : 0 ≤ (θ : ℂ).im
      · simp only [Γ, hi, ite_true] at heq
        exact absurd ⟨w, hw, heq⟩ (hΩ_eq ▸ hγs_in_Ω _).2
      · simp only [Γ, hi, ite_false, Γ_lo] at heq
        have hre_bd : |(θ : ℂ).re| ≤ 1 := by
          calc |(θ : ℂ).re| ≤ ‖(θ : ℂ)‖ := Complex.abs_re_le_norm _
            _ = 1 := Circle.norm_coe θ
        have hu_mem : ((θ : ℂ).re + 1) / 2 ∈ Icc (0 : ℝ) 1 :=
          ⟨by linarith [(abs_le.mp hre_bd).1], by linarith [(abs_le.mp hre_bd).2]⟩
        obtain ⟨hw_eq, hbu_eq⟩ := huniq w hw _ (hβ_Icc _ hu_mem) heq
        have hu_eq : ((θ : ℂ).re + 1) / 2 = s₀ := hβ_eq_s0 _ hu_mem hbu_eq
        have hre_eq : (θ : ℂ).re = re₀ := by change (θ : ℂ).re = 2 * s₀ - 1; linarith
        have him_eq : (θ : ℂ).im = im₀ := by
          have h1 : (θ : ℂ).re ^ 2 + (θ : ℂ).im ^ 2 = 1 := by
            have hn : Complex.normSq (θ : ℂ) = 1 := by
              rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
            rwa [Complex.normSq_apply, ← sq, ← sq] at hn
          rw [hre_eq] at h1
          have him_sq : (θ : ℂ).im ^ 2 = 1 - re₀ ^ 2 := by linarith
          have him_neg : (θ : ℂ).im < 0 := lt_of_not_ge hi
          calc (θ : ℂ).im = -Real.sqrt ((θ : ℂ).im ^ 2) := by
                rw [Real.sqrt_sq_eq_abs, abs_of_neg him_neg, neg_neg]
            _ = im₀ := by rw [him_sq]
        exact ⟨hw_eq, Subtype.ext (Complex.ext hre_eq him_eq)⟩
    -- Step 7: Transversality at (w₀, θ₀) from nonzero derivative of re along Circle at θ₀.
    have htrans_Γ : Bijective (fun v : Plane × ℝ ↦
        fderiv ℝ (η ∘ (extChartAt IP w₀).symm) (extChartAt IP w₀ w₀) v.1 -
        fderiv ℝ (Γ ∘ (extChartAt (𝓡 1) θ₀).symm) (extChartAt (𝓡 1) θ₀ θ₀)
          (WithLp.equiv 2 (Fin 1 → ℝ) |>.symm (fun _ ↦ v.2))) := by
      let cθ : PartialEquiv Circle (EuclideanSpace ℝ (Fin 1)) := extChartAt (𝓡 1) θ₀
      let e1 : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
        (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
      let t₀ : ℝ := e1 (cθ θ₀)
      let α_c : ℝ → ℝ := fun t ↦ ((cθ.symm (e1.symm t) : Circle) : ℂ).re
      have hα_eq : ∀ᶠ t in 𝓝 t₀,
          Γ (cθ.symm (e1.symm t)) = z_bot + ((α_c t + 1) / 2) • (z_top - z_bot) := by
        have hcont_c : ContinuousAt (fun t : ℝ ↦ (cθ.symm (e1.symm t) : Circle)) t₀ :=
          (continuousOn_extChartAt_symm (I := 𝓡 1) θ₀ |>.continuousAt
            (isOpen_extChartAt_target θ₀ |>.mem_nhds (by
              change e1.symm (e1 (cθ θ₀)) ∈ cθ.target
              rw [e1.symm_apply_apply]; exact cθ.map_source (mem_extChartAt_source θ₀)))).comp
            e1.symm.continuousAt
        have hmem_im : ∀ᶠ t in 𝓝 t₀, ((cθ.symm (e1.symm t) : Circle) : ℂ).im < 0 :=
          (him_cont.continuousAt.comp hcont_c).eventually (Iio_mem_nhds (by
            change ((cθ.symm (e1.symm (e1 (cθ θ₀))) : Circle) : ℂ).im < 0
            rw [e1.symm_apply_apply, cθ.left_inv (mem_extChartAt_source θ₀)]
            exact him₀_neg))
        have hmem_re : ∀ᶠ t in 𝓝 t₀, ((α_c t + 1) / 2) ∈ Ioo ε_β (1 - ε_β) := by
          have hre_t0 : (α_c t₀ + 1) / 2 = s₀ := by
            change (((cθ.symm (e1.symm (e1 (cθ θ₀))) : Circle) : ℂ).re + 1) / 2 = s₀
            rw [e1.symm_apply_apply, cθ.left_inv (mem_extChartAt_source θ₀)]
            change (re₀ + 1) / 2 = s₀; ring
          have hcont_u : ContinuousAt (fun t : ℝ ↦ (α_c t + 1) / 2) t₀ :=
            ((Complex.continuous_re.continuousAt.comp
              (continuous_subtype_val.continuousAt.comp hcont_c)).add continuousAt_const).div_const 2
          exact hcont_u.eventually (by dsimp only; rw [hre_t0]; exact isOpen_Ioo.mem_nhds ⟨hεβ_s0, by linarith⟩)
        filter_upwards [hmem_im, hmem_re] with t hti htr
        have hβt : β ((α_c t + 1) / 2) = (α_c t + 1) / 2 := hβ_id _ (Ioo_subset_Icc_self htr)
        simp only [Γ, ite_eq_right (fun h ↦ (not_le_of_gt hti h).elim), Γ_lo]
        change z_bot + β ((α_c t + 1) / 2) • (z_top - z_bot) = z_bot + ((α_c t + 1) / 2) • (z_top - z_bot)
        rw [hβt]
      have hα_d : DifferentiableAt ℝ α_c t₀ := by
        have h1 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 1) 2 (fun t : ℝ ↦ cθ.symm (e1.symm t)) t₀ :=
          ((contMDiffOn_extChartAt_symm (I := 𝓡 1) (n := 2) θ₀).contMDiffAt
            (isOpen_extChartAt_target θ₀ |>.mem_nhds (by
              change e1.symm (e1 (cθ θ₀)) ∈ cθ.target
              rw [e1.symm_apply_apply]; exact cθ.map_source (mem_extChartAt_source θ₀)))).comp
            t₀ e1.symm.contDiff.contDiffAt.contMDiffAt
        exact ((hre_md.contMDiffAt.of_le (by decide)).comp t₀ h1).contDiffAt.differentiableAt (by decide)
      have hα_deriv_ne : deriv α_c t₀ ≠ 0 := by
        -- Local smooth section of `re` near `θ₀` (since `im₀ < 0`): `σ u = Circle.exp (-Real.arccos u)`.
        let σ : ℝ → Circle := fun u ↦ Circle.exp (-Real.arccos u)
        have hσ_re : ∀ u ∈ Ioo (-1 : ℝ) 1, ((σ u : Circle) : ℂ).re = u := by
          intro u hu
          have h := Circle.coe_exp (-Real.arccos u)
          change (Circle.exp (-Real.arccos u) : ℂ).re = u
          rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
            Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
          simp [Real.cos_neg, Real.cos_arccos hu.1.le hu.2.le]
        have hσ_θ₀ : σ re₀ = θ₀ := by
          apply Subtype.ext
          have hre_eq : ((σ re₀ : Circle) : ℂ).re = re₀ :=
            hσ_re re₀ ⟨by nlinarith, by nlinarith⟩
          have him_eq : ((σ re₀ : Circle) : ℂ).im = im₀ := by
            have h := Circle.coe_exp (-Real.arccos re₀)
            change (Circle.exp (-Real.arccos re₀) : ℂ).im = -Real.sqrt (1 - re₀ ^ 2)
            rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
              Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
            simp [Real.sin_neg, Real.sin_arccos]
          exact Complex.ext hre_eq him_eq
        let f_inv : ℝ → ℝ := fun u ↦ e1 (cθ (σ u))
        have hσ_md : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 1) 2 σ re₀ := by
          have harc : ContDiffAt ℝ 2 (fun u : ℝ ↦ -Real.arccos u) re₀ :=
            (Real.contDiffAt_arccos (by nlinarith [hs₀.1, hs₀.2] : re₀ ≠ -1)
              (by nlinarith [hs₀.1, hs₀.2] : re₀ ≠ 1) (n := 2)).neg
          have hexp : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ Circle.exp := by
            have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
            have hc : ContDiff ℝ ∞ (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)) :=
              Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp contDiff_id).mul contDiff_const)
            exact (hc.contMDiff.codRestrict_sphere fun t ↦ by
              simp [Complex.norm_exp_ofReal_mul_I])
          exact (hexp.contMDiffAt.of_le (by decide)).comp re₀ harc.contMDiffAt
        have hfinv_d : DifferentiableAt ℝ f_inv re₀ := by
          have hcθ_md : ContMDiffAt (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 2 cθ (σ re₀) := by
            rw [hσ_θ₀]
            exact contMDiffAt_extChartAt (I := 𝓡 1) (n := 2) (x := θ₀)
          have h1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 2 (cθ ∘ σ) re₀ :=
            hcθ_md.comp re₀ hσ_md
          exact (e1.contDiff.contDiffAt.comp re₀ (h1.contDiffAt)).differentiableAt (by decide)
        have hcomp_id : α_c ∘ f_inv =ᶠ[𝓝 re₀] id := by
          have hsrc : ∀ᶠ u in 𝓝 re₀, σ u ∈ cθ.source :=
            hσ_md.continuousAt.preimage_mem_nhds
              (hσ_θ₀ ▸ (isOpen_extChartAt_source θ₀).mem_nhds (mem_extChartAt_source θ₀))
          have hIoo : ∀ᶠ u in 𝓝 re₀, u ∈ Ioo (-1 : ℝ) 1 :=
            isOpen_Ioo.mem_nhds ⟨by nlinarith, by nlinarith⟩
          filter_upwards [hsrc, hIoo] with u hu hI
          simp only [Function.comp_apply, id_eq, α_c, f_inv, e1.symm_apply_apply, cθ.left_inv hu]
          exact hσ_re u hI
        have hft0 : f_inv re₀ = t₀ := by simp [f_inv, t₀, hσ_θ₀]
        have hprod : deriv α_c t₀ * deriv f_inv re₀ = 1 := by
          have h := ((hft0 ▸ hα_d.hasDerivAt).comp re₀ hfinv_d.hasDerivAt).unique
            ((hasDerivAt_id re₀).congr_of_eventuallyEq hcomp_id)
          rwa [hft0] at h
        intro h0
        rw [h0, zero_mul] at hprod
        exact zero_ne_one hprod
      let c : ℝ := deriv α_c t₀ / 2
      have hc_ne : c ≠ 0 := div_ne_zero hα_deriv_ne two_ne_zero
      have hΓ_fderiv : ∀ v : ℝ,
          fderiv ℝ (Γ ∘ cθ.symm) (cθ θ₀) (WithLp.equiv 2 (Fin 1 → ℝ) |>.symm (fun _ ↦ v)) =
          (c * v) • (z_top - z_bot) := by
        intro v
        have hcomp : HasFDerivAt (fun t : ℝ ↦ Γ (cθ.symm (e1.symm t)))
            ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (c • (z_top - z_bot)))) t₀ := by
          have hlin : HasDerivAt (fun t : ℝ ↦ z_bot + ((α_c t + 1) / 2) • (z_top - z_bot))
              (c • (z_top - z_bot)) t₀ := by
            have := ((hα_d.hasDerivAt.add_const 1).div_const 2).smul_const (z_top - z_bot)
            simpa [c, div_eq_mul_inv, mul_comm] using this.const_add z_bot
          exact (hlin.congr_of_eventuallyEq hα_eq).hasFDerivAt
        have heq_v : (WithLp.equiv 2 (Fin 1 → ℝ) |>.symm (fun _ ↦ v)) = e1.symm v := by
          ext i; fin_cases i; simp [e1]
        rw [heq_v]
        have hΓc_fd : DifferentiableAt ℝ (Γ ∘ cθ.symm) (e1.symm t₀) := by
          have ht_eq : e1.symm t₀ = cθ θ₀ := e1.symm_apply_apply (cθ θ₀)
          rw [ht_eq]
          exact (hΓ_smooth.contMDiffAt.comp (cθ θ₀)
            ((contMDiffOn_extChartAt_symm (I := 𝓡 1) (n := 2) θ₀).contMDiffAt
              (isOpen_extChartAt_target θ₀ |>.mem_nhds
                (cθ.map_source (mem_extChartAt_source θ₀))))).contDiffAt.differentiableAt (by decide)
        have hchain := (hΓc_fd.hasFDerivAt.comp t₀ e1.symm.hasFDerivAt).unique hcomp
        have happ := DFunLike.congr_fun hchain v
        have ht_eq : e1.symm t₀ = cθ θ₀ := e1.symm_apply_apply (cθ θ₀)
        rw [ht_eq] at happ
        simpa [e1, smul_smul, mul_comm] using happ
      have hcomp_eq : (fun v : Plane × ℝ ↦
          fderiv ℝ (η ∘ (extChartAt IP w₀).symm) (extChartAt IP w₀ w₀) v.1 -
          fderiv ℝ (Γ ∘ cθ.symm) (cθ θ₀) (WithLp.equiv 2 (Fin 1 → ℝ) |>.symm (fun _ ↦ v.2))) =
          (fun v : Plane × ℝ ↦
            fderiv ℝ (η ∘ (extChartAt IP w₀).symm) (extChartAt IP w₀ w₀) v.1 -
            v.2 • (z_top - z_bot)) ∘ (fun v : Plane × ℝ ↦ (v.1, c * v.2)) := by
        ext v
        dsimp only [Function.comp_apply]
        exact congrArg (fderiv ℝ (η ∘ (extChartAt IP w₀).symm) (extChartAt IP w₀ w₀) v.1 - ·)
          (hΓ_fderiv v.2)
      rw [hcomp_eq]
      refine htrans.comp ⟨fun v₁ v₂ h ↦ ?_, fun v ↦ ⟨(v.1, c⁻¹ * v.2), by simp [hc_ne]⟩⟩
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
      exact Prod.ext h1 (mul_left_cancel₀ hc_ne h2)
    exact no_unique_transverse_loop_of_sphere_miss hdim hr hη_smooth hA_cl_compact
      hA₀_open hA₀_sub hA₀_eq hq_sph hq_miss hΓ_smooth hΓ_in_B hw₀ hcross_Γ huniq_Γ htrans_Γ
  refine ⟨hnot_mem, ?_⟩
  apply ball_frontier_eq_of_not_mem_component_of_injOn hdim Metric.isOpen_ball hη_smooth hη_inj
    hA_cl_compact hA₀_open hA₀_conn hA₀_sub hA₀_in_B hA₀_eq hη_imm
  refine ⟨w₀, hw₀, ?_, ?_⟩
  · -- η w₀ ∈ closure (connectedComponentIn Ω z_bot) via the lower subsegment s ∈ [0, s₀).
    intro U hU
    have hcont : ContinuousAt (fun s : ℝ ↦ z_bot + s • (z_top - z_bot)) s₀ := by fun_prop
    have hmemU : ∀ᶠ s in 𝓝 s₀, z_bot + s • (z_top - z_bot) ∈ U := hcont.preimage_mem_nhds (hcross ▸ hU)
    have hmemI : ∀ᶠ s in 𝓝[<] s₀, s ∈ Ioo (0 : ℝ) s₀ := Ioo_mem_nhdsLT hs₀.1
    obtain ⟨s, hsI, hsU⟩ := (hmemI.and (nhdsWithin_le_nhds hmemU)).exists
    refine ⟨z_bot + s • (z_top - z_bot), hsU, ?_⟩
    have hsub_conn : IsPreconnected ((fun t : ℝ ↦ z_bot + t • (z_top - z_bot)) '' Icc 0 s) :=
      (isPreconnected_Icc).image _ (by fun_prop)
    have hsub_Ω : (fun t : ℝ ↦ z_bot + t • (z_top - z_bot)) '' Icc 0 s ⊆ Ω := by
      rintro _ ⟨t, ht, rfl⟩
      refine ⟨hL_in_B t ⟨ht.1, ht.2.trans (hsI.2.le.trans hs₀.2.le)⟩, ?_⟩
      rintro ⟨w, hw, heq⟩
      have := (huniq w (hA₀_sub hw) t ⟨ht.1, ht.2.trans (hsI.2.le.trans hs₀.2.le)⟩ heq).2
      linarith [hsI.2, ht.2]
    exact hsub_conn.subset_connectedComponentIn ⟨0, ⟨le_rfl, hsI.1.le⟩, by simp⟩ hsub_Ω
      ⟨s, ⟨hsI.1.le, le_rfl⟩, rfl⟩
  · -- η w₀ ∈ closure (Ω \ connectedComponentIn Ω z_bot) via the upper subsegment s ∈ (s₀, 1].
    intro U hU
    have hcont : ContinuousAt (fun s : ℝ ↦ z_bot + s • (z_top - z_bot)) s₀ := by fun_prop
    have hmemU : ∀ᶠ s in 𝓝 s₀, z_bot + s • (z_top - z_bot) ∈ U := hcont.preimage_mem_nhds (hcross ▸ hU)
    have hmemI : ∀ᶠ s in 𝓝[>] s₀, s ∈ Ioo s₀ 1 := Ioo_mem_nhdsGT hs₀.2
    obtain ⟨s, hsI, hsU⟩ := (hmemI.and (nhdsWithin_le_nhds hmemU)).exists
    refine ⟨z_bot + s • (z_top - z_bot), hsU, ?_, ?_⟩
    · refine ⟨hL_in_B s ⟨hs₀.1.le.trans hsI.1.le, hsI.2.le⟩, ?_⟩
      rintro ⟨w, hw, heq⟩
      have := (huniq w (hA₀_sub hw) s ⟨hs₀.1.le.trans hsI.1.le, hsI.2.le⟩ heq).2
      linarith [hsI.1]
    · intro hmemP
      have hsub_conn : IsPreconnected ((fun t : ℝ ↦ z_bot + t • (z_top - z_bot)) '' Icc s 1) :=
        (isPreconnected_Icc).image _ (by fun_prop)
      have hsub_Ω : (fun t : ℝ ↦ z_bot + t • (z_top - z_bot)) '' Icc s 1 ⊆ Ω := by
        rintro _ ⟨t, ht, rfl⟩
        refine ⟨hL_in_B t ⟨hs₀.1.le.trans (hsI.1.le.trans ht.1), ht.2⟩, ?_⟩
        rintro ⟨w, hw, heq⟩
        have := (huniq w (hA₀_sub hw) t ⟨hs₀.1.le.trans (hsI.1.le.trans ht.1), ht.2⟩ heq).2
        linarith [hsI.1, ht.1]
      have htop_P : z_top ∈ connectedComponentIn Ω z_bot := by
        have hEq : connectedComponentIn Ω z_bot =
            connectedComponentIn Ω (z_bot + s • (z_top - z_bot)) := connectedComponentIn_eq hmemP
        rw [hEq]
        exact hsub_conn.subset_connectedComponentIn ⟨s, ⟨le_rfl, hsI.2.le⟩, rfl⟩ hsub_Ω
          ⟨1, ⟨hsI.2.le, le_rfl⟩, by simp⟩
      exact hnot_mem htop_P

/-- If a compact-closure connected embedded `C²` surface piece `η '' A₀` inside
an open 3-ball `B = Metric.ball p r` misses some point `q ∈ sphere p r` on its
boundary `η '' (A_cl \ A₀)`, and a straight segment `s ↦ z_bot + s • (z_top - z_bot)`
in `B` meets `η '' A_cl` transversely in a single interior point `η w₀` (`s₀ ∈ (0, 1)`),
then `z_bot` and `z_top` lie in different connected components of `B \ η '' A₀`, and
`B ∩ frontier (connectedComponentIn (B \ η '' A₀) z_bot) = η '' A₀`. -/
public theorem ball_separation_of_single_transverse_segment
    (hdim : Module.finrank ℝ E = 3)
    {p : E} {r : ℝ} (hr : 0 < r)
    {η : M → E} (hη_smooth : ContMDiff IP 𝓘(ℝ, E) 2 η) (hη_inj : Injective η)
    {A_cl : Set M} (hA_cl_compact : IsCompact A_cl)
    {A₀ : Set M} (hA₀_open : IsOpen A₀) (hA₀_conn : IsConnected A₀)
    (hA₀_sub : A₀ ⊆ A_cl)
    (hA₀_in_B : ∀ x ∈ A₀, η x ∈ Metric.ball p r)
    (hA₀_eq : A₀ = A_cl ∩ η ⁻¹' Metric.ball p r)
    (hη_imm : ∀ x ∈ A₀, Injective (mfderiv IP 𝓘(ℝ, E) η x))
    {q : E} (hq_sph : q ∈ Metric.sphere p r) (hq_miss : q ∉ η '' (A_cl \ A₀))
    {z_bot z_top : E} (hz_bot_B : z_bot ∈ Metric.ball p r) (hz_top_B : z_top ∈ Metric.ball p r)
    (hz_bot_not : z_bot ∉ η '' A₀) (hz_top_not : z_top ∉ η '' A₀)
    {w₀ : M} {s₀ : ℝ} (hw₀ : w₀ ∈ A₀) (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1)
    (hcross : η w₀ = z_bot + s₀ • (z_top - z_bot))
    (huniq : ∀ w ∈ A_cl, ∀ s ∈ Icc (0 : ℝ) 1,
      η w = z_bot + s • (z_top - z_bot) → w = w₀ ∧ s = s₀)
    (htrans : Bijective (fun v : Plane × ℝ ↦
      fderiv ℝ (η ∘ (extChartAt IP w₀).symm) (extChartAt IP w₀ w₀) v.1 -
      v.2 • (z_top - z_bot))) :
    z_top ∉ connectedComponentIn (Metric.ball p r \ η '' A₀) z_bot ∧
    Metric.ball p r ∩ frontier (connectedComponentIn (Metric.ball p r \ η '' A₀) z_bot) =
      η '' A₀ := by
  exact ball_separation_of_single_transverse_segment_of_injOn hdim hr hη_smooth hη_inj.injOn
    hA_cl_compact hA₀_open hA₀_conn hA₀_sub hA₀_in_B hA₀_eq hη_imm hq_sph hq_miss
    hz_bot_B hz_top_B hz_bot_not hz_top_not hw₀ hs₀ hcross huniq htrans

end SegmentSeparation

end LeanGeometry.Ilmanen1995
