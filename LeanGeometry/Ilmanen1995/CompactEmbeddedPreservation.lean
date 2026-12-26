module

public import LeanGeometry.Ilmanen1995.SmoothMaterialLocalCurvatureEstimate
public import LeanGeometry.Ilmanen1995.MaterialGaussTrace
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Regular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Preservation of embeddedness along compact mean curvature flow of surfaces

In codimension 1 (`Module.finrank ℝ E = 3`), a smooth mean curvature flow of a
compact surface that is initially embedded (injective) remains injective and a
closed topological embedding at every time `t ∈ [0, T)`.

Proof roadmap:
1. Uniform local injectivity of `F(t, ·)` on an open neighborhood `U_diag` of
   the diagonal in `M × M`, uniformly for `t ∈ [0, T₁]`.
2. Choose an open neighborhood `U_inner` of the diagonal with
   `closure U_inner ⊆ U_diag`, and set `K := U_innerᶜ` (compact).
   On `[0, T₁]`, `m(t) = sInf {‖F(t, p) - F(t, q)‖² | (p, q) ∈ K}` is continuous
   with `m(0) > 0`, and `‖F(t, p) - F(t, q)‖² ≥ δ_collar > 0` on `frontier K`.
3. Assuming `F(T₁, ·)` is not injective, `m(T₁) = 0`. Pick `0 < ε₀ < min(m 0, δ_collar)`
   and `η > 0` with `η * T₁ < ε₀`, and let `t* = sInf {t ∈ [0, T₁] | m t + η * t ≤ ε₀}`.
   Then `t* ∈ (0, T₁]` and `m(t*) + η * t* = ε₀`, attained at an interior point
   `(p*, q*) ∈ interior K` with `w := F(t*, p*) - F(t*, q*) ≠ 0`.
4. First spatial variation forces both 2-dimensional tangent planes to equal
   `(ℝ ∙ w)ᗮ`. Second spatial variation along a common orthonormal tangent frame
   together with `chartMeanCurvatureVector_eq_sum_orthonormal` gives
   `0 ≤ 2 * ⟪w, H(t*, p*) - H(t*, q*)⟫_ℝ`, contradicting the negative left
   difference quotients of `t ↦ ‖F(t, p*) - F(t, q*)‖² + η * t` at `t*`.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology
open scoped BigOperators ContDiff InnerProductSpace Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace Plane M] [IsManifold IP ∞ M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section ChartHelpers

omit [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E] in
/-- Smoothness of `F` pulled back to `(t, z)` in a native chart of `M`. -/
private theorem contDiffOn_time_nativeChart
    {F : ℝ × M → E} {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (x₀ : M) :
    ContDiffOn ℝ 2 (fun p : ℝ × Plane ↦ F (p.1, (chartAt Plane x₀).symm p.2))
      (Ico 0 T ×ˢ (chartAt Plane x₀).target) := by
  let a := chartAt Plane x₀
  have ha : ContMDiffOn IP IP ∞ a.symm a.target := contMDiffOn_chart_symm
  have hP : ContMDiffOn 𝓘(ℝ, ℝ × Plane) IP ∞ (fun p : ℝ × Plane ↦ a.symm p.2)
      (Ico 0 T ×ˢ a.target) :=
    ha.comp contDiff_snd.contMDiff.contMDiffOn (fun _ hp ↦ hp.2)
  have hIn : ContMDiffOn 𝓘(ℝ, ℝ × Plane) ((IR).prod IP) ∞ (fun p : ℝ × Plane ↦ (p.1, a.symm p.2))
      (Ico 0 T ×ˢ a.target) :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk hP
  have hComp := hF.comp hIn (fun _ hp ↦ ⟨hp.1, mem_univ _⟩)
  exact (hComp.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffOn

omit [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E] in
/-- Injectivity of the chart differential of a slice from `mfderiv` injectivity. -/
private theorem injective_fderiv_nativeChart
    {f : M → E} {x₀ : M}
    (hf : ContMDiff IP 𝓘(ℝ, E) ∞ f)
    (hImm : Injective (mfderiv IP 𝓘(ℝ, E) f x₀)) :
    Injective (fderiv ℝ (f ∘ (chartAt Plane x₀).symm) (chartAt Plane x₀ x₀)) := by
  let a := chartAt Plane x₀
  have hx : x₀ ∈ a.source := mem_chart_source Plane x₀
  have hxt : a x₀ ∈ a.target := a.map_source hx
  have hleft : a.symm (a x₀) = x₀ := a.left_inv hx
  have hSymm : MDifferentiableAt IP IP a.symm (a x₀) :=
    ((contMDiffOn_chart_symm (H := Plane) (I := IP) (M := M) (x := x₀) (n := ∞)).contMDiffAt
      (a.open_target.mem_nhds hxt)).mdifferentiableAt (by simp)
  have hInv : MDifferentiableAt IP IP a (a.symm (a x₀)) := by
    rw [hleft]
    exact ((contMDiffOn_chart (H := Plane) (I := IP) (M := M) (x := x₀) (n := ∞)).contMDiffAt
      (a.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hSymmInj : Injective (mfderiv IP IP a.symm (a x₀)) := by
    intro u v huv
    have hComp : HasMFDerivAt IP IP (a ∘ a.symm) (a x₀)
        ((mfderiv IP IP a (a.symm (a x₀))).comp (mfderiv IP IP a.symm (a x₀))) :=
      hInv.hasMFDerivAt.comp (a x₀) hSymm.hasMFDerivAt
    have hId : HasMFDerivAt IP IP (a ∘ a.symm) (a x₀) (ContinuousLinearMap.id ℝ Plane) :=
      (hasMFDerivAt_id (a x₀)).congr_of_eventuallyEq
        ((a.open_target.eventually_mem hxt).mono fun z hz ↦ a.right_inv hz)
    have hEq := hComp.mfderiv.symm.trans hId.mfderiv
    have happ := congrArg (mfderiv IP IP a (a.symm (a x₀))) huv
    change ((mfderiv IP IP a (a.symm (a x₀))).comp (mfderiv IP IP a.symm (a x₀))) u =
      ((mfderiv IP IP a (a.symm (a x₀))).comp (mfderiv IP IP a.symm (a x₀))) v at happ
    rw [hEq] at happ
    exact happ
  have hDf : MDifferentiableAt IP 𝓘(ℝ, E) f (a.symm (a x₀)) :=
    hf.mdifferentiableAt (by simp)
  have hCompF : mfderiv IP 𝓘(ℝ, E) (f ∘ a.symm) (a x₀) =
      (mfderiv IP 𝓘(ℝ, E) f (a.symm (a x₀))).comp (mfderiv IP IP a.symm (a x₀)) :=
    mfderiv_comp (a x₀) hDf hSymm
  have hEqF : mfderiv IP 𝓘(ℝ, E) (f ∘ a.symm) (a x₀) = fderiv ℝ (f ∘ a.symm) (a x₀) :=
    mfderiv_eq_fderiv
  rw [← hEqF, hCompF, hleft]
  exact hImm.comp hSymmInj

omit [FiniteDimensional ℝ E] in
/-- A continuous linear injection from a finite-dimensional space admits a
positive lower operator bound. -/
private theorem exists_pos_norm_bound_of_injective
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {L : X →L[ℝ] E} (hL : Injective L) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : X, c * ‖v‖ ≤ ‖L v‖ := by
  let e : X ≃ₗ[ℝ] LinearMap.range L.toLinearMap := LinearEquiv.ofInjective L.toLinearMap hL
  let eC : X ≃L[ℝ] LinearMap.range L.toLinearMap := e.toContinuousLinearEquiv
  let C : ℝ := ‖(eC.symm : LinearMap.range L.toLinearMap →L[ℝ] X)‖ + 1
  have hC : 0 < C := by positivity
  refine ⟨C⁻¹, inv_pos.mpr hC, fun v ↦ ?_⟩
  have h1 : ‖v‖ ≤ C * ‖L v‖ := by
    have hle := eC.symm.toContinuousLinearMap.le_opNorm (eC v)
    have hsimp : eC.symm.toContinuousLinearMap (eC v) = v := eC.symm_apply_apply v
    have hnorm : ‖eC v‖ = ‖L v‖ := rfl
    rw [hsimp, hnorm] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  rw [inv_mul_le_iff₀ hC]
  exact h1

omit [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E] in
/-- Uniform local injectivity in space near `(t₀, x₀)` in a native chart. -/
private theorem exists_local_injective_nhd
    {F : ℝ × M → E} {T T₁ : ℝ} (hT₁ : T₁ < T)
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s, w)) x))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 T₁) (x₀ : M) :
    ∃ (I_t : Set ℝ) (V : Set M),
      IsOpen I_t ∧ t₀ ∈ I_t ∧ IsOpen V ∧ x₀ ∈ V ∧
      ∀ s ∈ I_t ∩ Icc 0 T₁, ∀ x ∈ V, ∀ y ∈ V, F (s, x) = F (s, y) → x = y := by
  let a := chartAt Plane x₀
  let z₀ := a x₀
  let G : ℝ × Plane → E := fun p ↦ F (p.1, a.symm p.2)
  let dom : Set (ℝ × Plane) := Ico 0 T ×ˢ a.target
  have ht₀' : t₀ ∈ Ico 0 T := ⟨ht₀.1, lt_of_le_of_lt ht₀.2 hT₁⟩
  have hzt₀ : z₀ ∈ a.target := a.map_source (mem_chart_source Plane x₀)
  have hG : ContDiffOn ℝ 2 G dom := contDiffOn_time_nativeChart hF x₀
  have huniq : UniqueDiffOn ℝ dom :=
    (uniqueDiffOn_Ico 0 T).prod a.open_target.uniqueDiffOn
  have hDcont : ContinuousOn (fderivWithin ℝ G dom) dom :=
    hG.continuousOn_fderivWithin huniq (by norm_num)
  let inl : Plane →L[ℝ] ℝ × Plane := ContinuousLinearMap.inr ℝ ℝ Plane
  have hslice_eq : ∀ s ∈ Ico 0 T, ∀ z ∈ a.target,
      (fderivWithin ℝ G dom (s, z)).comp inl = fderiv ℝ (fun z' ↦ G (s, z')) z := by
    intro s hs z hz
    have hD : HasFDerivWithinAt G (fderivWithin ℝ G dom (s, z)) dom (s, z) :=
      (hG.differentiableOn (by norm_num) (s, z) ⟨hs, hz⟩).hasFDerivWithinAt
    have hIn : HasFDerivAt (fun z' : Plane ↦ (s, z')) inl z :=
      (hasFDerivAt_const s z).prodMk (hasFDerivAt_id z)
    have hcomp : HasFDerivWithinAt (fun z' : Plane ↦ G (s, z'))
        ((fderivWithin ℝ G dom (s, z)).comp inl) a.target z :=
      hD.comp z hIn.hasFDerivWithinAt (fun z' hz' ↦ ⟨hs, hz'⟩)
    exact (hcomp.hasFDerivAt (a.open_target.mem_nhds hz)).fderiv.symm
  have hF0 : ContMDiff IP 𝓘(ℝ, E) ∞ (fun w ↦ F (t₀, w)) :=
    contMDiffOn_univ.mp (hF.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      (fun _ _ ↦ ⟨ht₀', mem_univ _⟩))
  let L : Plane →L[ℝ] E := fderiv ℝ (fun z ↦ G (t₀, z)) z₀
  have hLinj : Injective L :=
    injective_fderiv_nativeChart hF0 (hImm t₀ ht₀' x₀)
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_norm_bound_of_injective hLinj
  have hcont_at : ContinuousWithinAt (fun p : ℝ × Plane ↦ (fderivWithin ℝ G dom p).comp inl)
      dom (t₀, z₀) :=
    ((ContinuousLinearMap.compL ℝ Plane (ℝ × Plane) E).flip inl).continuous.continuousAt.comp_continuousWithinAt
      (hDcont (t₀, z₀) ⟨ht₀', hzt₀⟩)
  have hev : ∀ᶠ p in 𝓝[dom] (t₀, z₀),
      dist ((fderivWithin ℝ G dom p).comp inl) L < c / 2 := by
    have h0 : (fderivWithin ℝ G dom (t₀, z₀)).comp inl = L := hslice_eq t₀ ht₀' z₀ hzt₀
    exact hcont_at.tendsto.eventually (by
      rw [h0]
      exact Metric.ball_mem_nhds L (half_pos hc_pos))
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.eventually_nhds_iff.mp hev
  let I_t := Metric.ball t₀ ρ
  obtain ⟨r, hr_pos, hr⟩ := Metric.isOpen_iff.mp (Metric.isOpen_ball.inter a.open_target) z₀
    ⟨Metric.mem_ball_self hρ_pos, hzt₀⟩
  let Br := Metric.ball z₀ r
  let V := a.source ∩ a ⁻¹' Br
  refine ⟨I_t, V, Metric.isOpen_ball, Metric.mem_ball_self hρ_pos,
    a.isOpen_inter_preimage Metric.isOpen_ball, ⟨mem_chart_source Plane x₀, Metric.mem_ball_self hr_pos⟩, ?_⟩
  intro s hs x hx y hy hxy
  have hs' : s ∈ Ico 0 T := ⟨hs.2.1, lt_of_le_of_lt hs.2.2 hT₁⟩
  let z₁ := a x
  let z₂ := a y
  have hz₁ : z₁ ∈ Br := hx.2
  have hz₂ : z₂ ∈ Br := hy.2
  have hsub : Br ⊆ a.target := fun z hz ↦ (hr hz).2
  have hGeq : G (s, z₁) = G (s, z₂) := by
    change F (s, a.symm (a x)) = F (s, a.symm (a y))
    rw [a.left_inv hx.1, a.left_inv hy.1, hxy]
  have hdiff : ∀ z ∈ Br, DifferentiableAt ℝ (fun z' ↦ G (s, z')) z := by
    intro z hz
    have hD : HasFDerivWithinAt G (fderivWithin ℝ G dom (s, z)) dom (s, z) :=
      (hG.differentiableOn (by norm_num) (s, z) ⟨hs', hsub hz⟩).hasFDerivWithinAt
    have hIn : HasFDerivAt (fun z' : Plane ↦ (s, z')) inl z :=
      (hasFDerivAt_const s z).prodMk (hasFDerivAt_id z)
    exact ((hD.comp z hIn.hasFDerivWithinAt (fun z' hz' ↦ ⟨hs', hz'⟩)).hasFDerivAt
      (a.open_target.mem_nhds (hsub hz))).differentiableAt
  have hbound : ∀ z ∈ Br, ‖fderiv ℝ (fun z' ↦ G (s, z')) z - L‖ ≤ c / 2 := by
    intro z hz
    have hdist : dist (s, z) (t₀, z₀) < ρ := by
      rw [Prod.dist_eq]
      exact max_lt (Metric.mem_ball.mp hs.1) (Metric.mem_ball.mp (hr hz).1)
    have hlt := hρ hdist ⟨hs', hsub hz⟩
    rw [hslice_eq s hs' z (hsub hz), dist_eq_norm] at hlt
    exact hlt.le
  have hmvt : ‖(G (s, z₁) - L z₁) - (G (s, z₂) - L z₂)‖ ≤ (c / 2) * ‖z₁ - z₂‖ :=
    (convex_ball z₀ r).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ (hdiff z hz).sub L.differentiableAt)
      (fun z hz ↦ by
        rw [fderiv_sub (hdiff z hz) L.differentiableAt, L.fderiv]
        exact hbound z hz)
      hz₂ hz₁
  have hLsub : L (z₁ - z₂) = -((G (s, z₁) - L z₁) - (G (s, z₂) - L z₂)) := by
    rw [map_sub, hGeq]
    abel
  have hle : c * ‖z₁ - z₂‖ ≤ (c / 2) * ‖z₁ - z₂‖ := by
    calc c * ‖z₁ - z₂‖ ≤ ‖L (z₁ - z₂)‖ := hc (z₁ - z₂)
      _ = ‖(G (s, z₁) - L z₁) - (G (s, z₂) - L z₂)‖ := by rw [hLsub, norm_neg]
      _ ≤ (c / 2) * ‖z₁ - z₂‖ := hmvt
  have hzero : ‖z₁ - z₂‖ = 0 := by nlinarith [norm_nonneg (z₁ - z₂)]
  have hzz : z₁ = z₂ := sub_eq_zero.mp (norm_eq_zero.mp hzero)
  have := congrArg a.symm hzz
  simpa only [z₁, z₂, a.left_inv hx.1, a.left_inv hy.1] using this

omit [T2Space M] [FiniteDimensional ℝ E] in
/-- Compactness extracts a single open neighborhood `U_diag ⊆ M × M` of the
diagonal on which `F(s, ·)` has no self-intersections for any `s ∈ [0, T₁]`. -/
private theorem exists_uniform_diag_injective
    {F : ℝ × M → E} {T T₁ : ℝ} (hT₁ : T₁ < T)
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s, w)) x)) :
    ∃ U_diag : Set (M × M), IsOpen U_diag ∧ diagonal M ⊆ U_diag ∧
      ∀ s ∈ Icc 0 T₁, ∀ q ∈ U_diag, q.1 ≠ q.2 → F (s, q.1) ≠ F (s, q.2) := by
  classical
  have htime (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 T₁) :
      ∃ (J : Set ℝ) (W : Set (M × M)), IsOpen J ∧ t₀ ∈ J ∧ IsOpen W ∧ diagonal M ⊆ W ∧
        ∀ s ∈ J ∩ Icc 0 T₁, ∀ q ∈ W, q.1 ≠ q.2 → F (s, q.1) ≠ F (s, q.2) := by
    choose Jx Vx hJ_o hJ_m hV_o hV_m hIx using
      fun x : M ↦ exists_local_injective_nhd hT₁ hF hImm ht₀ x
    obtain ⟨Sx, hSx⟩ := isCompact_univ.elim_finite_subcover Vx hV_o
      (fun x _ ↦ mem_iUnion.mpr ⟨x, hV_m x⟩)
    refine ⟨⋂ x ∈ Sx, Jx x, ⋃ x ∈ Sx, Vx x ×ˢ Vx x,
      isOpen_biInter_finset fun x _ ↦ hJ_o x,
      mem_iInter₂.mpr fun x _ ↦ hJ_m x,
      isOpen_biUnion fun x _ ↦ (hV_o x).prod (hV_o x),
      ?_, ?_⟩
    · rintro ⟨x, y⟩ (rfl : x = y)
      obtain ⟨z, hzS, hxz⟩ := mem_iUnion₂.mp (hSx (mem_univ x))
      exact mem_iUnion₂.mpr ⟨z, hzS, hxz, hxz⟩
    · intro s hs q hq hne heq
      obtain ⟨z, hzS, hq1, hq2⟩ := mem_iUnion₂.mp hq
      have hsJ : s ∈ Jx z := mem_iInter₂.mp hs.1 z hzS
      exact hne (hIx z s ⟨hsJ, hs.2⟩ q.1 hq1 q.2 hq2 heq)
  choose J W hJo hJm hWo hWm hWI using fun t : Icc 0 T₁ ↦ htime t.1 t.2
  obtain ⟨St, hSt⟩ := isCompact_Icc.elim_finite_subcover J hJo
    (fun t ht ↦ mem_iUnion.mpr ⟨⟨t, ht⟩, hJm ⟨t, ht⟩⟩)
  let U_diag : Set (M × M) := ⋂ t ∈ St, W t
  refine ⟨U_diag, isOpen_biInter_finset fun t _ ↦ hWo t,
    subset_iInter₂ fun t _ ↦ hWm t, ?_⟩
  intro s hs q hq hne
  obtain ⟨t, htS, hst⟩ := mem_iUnion₂.mp (hSt hs)
  exact hWI t s ⟨hst, hs⟩ q (mem_iInter₂.mp hq t htS) hne

end ChartHelpers

section Variation

/-- At a local minimum `0` of a `C²` scalar function `h`, the second derivative
at `0` is nonnegative. -/
private theorem second_deriv_nonneg_of_isLocalMin {h : ℝ → ℝ} {r : ℝ}
    (hm : IsLocalMin h 0) (hd : ∀ᶠ s in 𝓝 0, DifferentiableAt ℝ h s)
    (h2 : HasDerivAt (deriv h) r 0) : 0 ≤ r := by
  by_contra! hneg
  have hder0 : deriv h 0 = 0 := hm.deriv_eq_zero
  have hlt : ∀ᶠ s in 𝓝[>] 0, deriv h s < 0 := by
    have hslope := h2.tendsto_slope_zero_right.eventually (gt_mem_nhds hneg)
    filter_upwards [hslope, self_mem_nhdsWithin] with s hs hs_pos
    rw [hder0, sub_zero, smul_eq_mul, zero_add] at hs
    have := mul_lt_mul_of_pos_left hs hs_pos
    have : deriv h s < 0 := by
      rw [mul_inv_cancel_left₀ hs_pos.ne', mul_zero] at this
      exact this
    exact this
  have hball_ev : ∀ᶠ s : ℝ in 𝓝[>] 0,
      h 0 ≤ h s ∧ deriv h s < 0 ∧ DifferentiableAt ℝ h s := by
    filter_upwards [nhdsWithin_le_nhds hm, hlt, nhdsWithin_le_nhds hd] with s hs_min hs_neg hs_d
    exact ⟨hs_min, hs_neg, hs_d⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hball_ev
  have h_sub : Ioo 0 δ ⊆ {s | h 0 ≤ h s ∧ deriv h s < 0 ∧ DifferentiableAt ℝ h s} := fun s hs ↦
    hδ ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hs.1] using hs.2, hs.1⟩
  have hanti : StrictAntiOn h (Icc 0 (δ / 2)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 (δ / 2))
    · intro s hs
      by_cases hs0 : s = 0
      · subst hs0; exact (hd.self_of_nhds).continuousAt.continuousWithinAt
      · exact (h_sub ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), by linarith [hs.2]⟩).2.2.continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      exact (h_sub ⟨hs.1, by linarith [hs.2]⟩).2.1
  have hhalf_pos : (0 : ℝ) < δ / 2 := by linarith
  have hhalf_lt : δ / 2 < δ := by linarith
  have hlt_val := hanti ⟨le_rfl, hhalf_pos.le⟩ ⟨hhalf_pos.le, le_rfl⟩ hhalf_pos
  have hge_val := (h_sub ⟨hhalf_pos, hhalf_lt⟩).1
  linarith

private theorem hasDerivAt_ray (z ξ : Plane) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ z + t • ξ) ξ s := by
  have h := (hasDerivAt_id' s).smul_const ξ
  have h2 := h.const_add z
  simpa only [one_smul] using h2

private theorem tendsto_ray_zero (z ξ : Plane) :
    Tendsto (fun s : ℝ ↦ z + s • ξ) (𝓝 0) (𝓝 z) := by
  simpa only [zero_smul, add_zero] using (hasDerivAt_ray z ξ 0).continuousAt.tendsto

omit [FiniteDimensional ℝ E] in
private theorem hasDerivAt_fderiv_ray {G : Plane → E} {z ξ : Plane}
    (hG : ContDiffAt ℝ 2 G z) :
    HasDerivAt (fun s : ℝ ↦ fderiv ℝ G (z + s • ξ) ξ)
      (fderiv ℝ (fderiv ℝ G) z ξ ξ) 0 := by
  have hD : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) z) z :=
    ((hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hcomp : HasDerivAt (fun s : ℝ ↦ fderiv ℝ G (z + s • ξ))
      (fderiv ℝ (fderiv ℝ G) z ξ) 0 := by
    have hD0 : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) z) (z + (0 : ℝ) • ξ) := by
      simpa only [zero_smul, add_zero] using hD
    exact hD0.comp_hasDerivAt 0 (hasDerivAt_ray z ξ 0)
  have hclm := hcomp.clm_apply (hasDerivAt_const 0 ξ)
  simpa only [ContinuousLinearMap.map_zero, add_zero] using hclm

omit [T2Space M] [CompactSpace M] in
/-- At a spatial minimum of `‖f p - f q‖²` on `interior K` with `w := f p - f q ≠ 0`,
both tangent planes equal `(ℝ ∙ w)ᗮ` and the second spatial variation gives
`0 ≤ 2 * ⟪w, H(p) - H(q)⟫_ℝ`. -/
private theorem inner_meanCurvature_sub_nonneg_of_dist_min
    (hdim : Module.finrank ℝ E = 3)
    {f : M → E} (hf : ContMDiff IP 𝓘(ℝ, E) ∞ f)
    (hImm : ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) f x))
    {K : Set (M × M)} {p q : M} (hpq : (p, q) ∈ interior K)
    (hmin : ∀ r ∈ K, ‖f p - f q‖ ^ 2 ≤ ‖f r.1 - f r.2‖ ^ 2)
    (hw : f p - f q ≠ 0) :
    0 ≤ 2 * ⟪f p - f q, materialImmersionMeanCurvature f p - materialImmersionMeanCurvature f q⟫_ℝ := by
  let a := chartAt Plane p
  let b := chartAt Plane q
  let zp := a p
  let zq := b q
  let Gp : Plane → E := f ∘ a.symm
  let Gq : Plane → E := f ∘ b.symm
  let w : E := f p - f q
  have hGp_eq : Gp zp = f p := congrArg f (a.left_inv (mem_chart_source Plane p))
  have hGq_eq : Gq zq = f q := congrArg f (b.left_inv (mem_chart_source Plane q))
  have hGp_c : ContDiffAt ℝ 2 Gp zp := by
    have h1 : ContMDiffOn IP 𝓘(ℝ, E) ∞ Gp a.target := hf.comp_contMDiffOn contMDiffOn_chart_symm
    exact ((h1.contMDiffAt (a.open_target.mem_nhds
      (a.map_source (mem_chart_source Plane p)))).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffAt
  have hGq_c : ContDiffAt ℝ 2 Gq zq := by
    have h1 : ContMDiffOn IP 𝓘(ℝ, E) ∞ Gq b.target := hf.comp_contMDiffOn contMDiffOn_chart_symm
    exact ((h1.contMDiffAt (b.open_target.mem_nhds
      (b.map_source (mem_chart_source Plane q)))).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffAt
  have hDp_inj : Injective (fderiv ℝ Gp zp) := injective_fderiv_nativeChart hf (hImm p)
  have hDq_inj : Injective (fderiv ℝ Gq zq) := injective_fderiv_nativeChart hf (hImm q)
  have hmin_chart : ∀ᶠ u : Plane × Plane in 𝓝 (zp, zq),
      ‖Gp zp - Gq zq‖ ^ 2 ≤ ‖Gp u.1 - Gq u.2‖ ^ 2 := by
    have hcont : ContinuousAt (fun u : Plane × Plane ↦ (a.symm u.1, b.symm u.2)) (zp, zq) :=
      (a.symm.continuousAt (a.map_source (mem_chart_source Plane p))).prodMap
        (b.symm.continuousAt (b.map_source (mem_chart_source Plane q)))
    have hK_mem : K ∈ 𝓝 (a.symm zp, b.symm zq) := by
      have : (a.symm zp, b.symm zq) = (p, q) :=
        Prod.ext (a.left_inv (mem_chart_source Plane p)) (b.left_inv (mem_chart_source Plane q))
      rw [this]
      exact mem_of_superset (isOpen_interior.mem_nhds hpq) interior_subset
    exact (hcont.eventually hK_mem).mono fun u hu ↦ by
      rw [hGp_eq, hGq_eq]
      exact hmin _ hu
  -- First variation: w ⊥ Tp and w ⊥ Tq.
  let Tp : Submodule ℝ E := LinearMap.range (fderiv ℝ Gp zp).toLinearMap
  let Tq : Submodule ℝ E := LinearMap.range (fderiv ℝ Gq zq).toLinearMap
  have hperp_p : ∀ ξ : Plane, ⟪w, fderiv ℝ Gp zp ξ⟫_ℝ = 0 := by
    intro ξ
    have hloc : IsLocalMin (fun s : ℝ ↦ ‖Gp (zp + s • ξ) - Gq zq‖ ^ 2) 0 := by
      have ht : Tendsto (fun s : ℝ ↦ (zp + s • ξ, zq)) (𝓝 0) (𝓝 (zp, zq)) :=
        (tendsto_ray_zero zp ξ).prodMk_nhds tendsto_const_nhds
      exact (ht.eventually hmin_chart).mono fun s hs ↦ by
        simpa only [zero_smul, add_zero] using hs
    have hGp0 : HasFDerivAt Gp (fderiv ℝ Gp zp) (zp + (0 : ℝ) • ξ) := by
      simpa only [zero_smul, add_zero] using (hGp_c.differentiableAt (by norm_num)).hasFDerivAt
    have hray : HasDerivAt (fun s : ℝ ↦ Gp (zp + s • ξ) - Gq zq) (fderiv ℝ Gp zp ξ) 0 :=
      (hGp0.comp_hasDerivAt 0 (hasDerivAt_ray zp ξ 0)).sub_const (Gq zq)
    have hnormSq : HasDerivAt (fun s : ℝ ↦ ‖Gp (zp + s • ξ) - Gq zq‖ ^ 2)
        (2 * ⟪w, fderiv ℝ Gp zp ξ⟫_ℝ) 0 := by
      simpa only [zero_smul, add_zero, hGp_eq, hGq_eq, w] using hray.norm_sq
    linarith [hloc.hasDerivAt_eq_zero hnormSq]
  have hperp_q : ∀ ζ : Plane, ⟪w, fderiv ℝ Gq zq ζ⟫_ℝ = 0 := by
    intro ζ
    have hloc : IsLocalMin (fun s : ℝ ↦ ‖Gp zp - Gq (zq + s • ζ)‖ ^ 2) 0 := by
      have ht : Tendsto (fun s : ℝ ↦ (zp, zq + s • ζ)) (𝓝 0) (𝓝 (zp, zq)) :=
        tendsto_const_nhds.prodMk_nhds (tendsto_ray_zero zq ζ)
      exact (ht.eventually hmin_chart).mono fun s hs ↦ by
        simpa only [zero_smul, add_zero] using hs
    have hGq0 : HasFDerivAt Gq (fderiv ℝ Gq zq) (zq + (0 : ℝ) • ζ) := by
      simpa only [zero_smul, add_zero] using (hGq_c.differentiableAt (by norm_num)).hasFDerivAt
    have hray : HasDerivAt (fun s : ℝ ↦ Gp zp - Gq (zq + s • ζ)) (-(fderiv ℝ Gq zq ζ)) 0 :=
      (hGq0.comp_hasDerivAt 0 (hasDerivAt_ray zq ζ 0)).const_sub (Gp zp)
    have hnormSq : HasDerivAt (fun s : ℝ ↦ ‖Gp zp - Gq (zq + s • ζ)‖ ^ 2)
        (2 * ⟪w, -(fderiv ℝ Gq zq ζ)⟫_ℝ) 0 := by
      simpa only [zero_smul, add_zero, hGp_eq, hGq_eq, w] using hray.norm_sq
    have h0 := hloc.hasDerivAt_eq_zero hnormSq
    rw [inner_neg_right] at h0
    linarith
  have hw_Tp : w ∈ Tpᗮ := by
    intro v hv
    obtain ⟨ξ, rfl⟩ := hv
    rw [real_inner_comm]
    exact hperp_p ξ
  have hw_Tq : w ∈ Tqᗮ := by
    intro v hv
    obtain ⟨ζ, rfl⟩ := hv
    rw [real_inner_comm]
    exact hperp_q ζ
  -- Since finrank E = 3 and Tp, Tq are 2-dimensional inside (ℝ ∙ w)ᗮ, Tp = Tq.
  have hTp_le : Tp ≤ (Submodule.span ℝ {w})ᗮ := by
    intro v hv
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    exact hw_Tp v hv
  have hTq_le : Tq ≤ (Submodule.span ℝ {w})ᗮ := by
    intro v hv
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    exact hw_Tq v hv
  have hfin_perp : Module.finrank ℝ (Submodule.span ℝ {w})ᗮ = 2 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {w})
    rw [finrank_span_singleton hw, hdim] at hsum
    omega
  have hTp_eq : Tp = (Submodule.span ℝ {w})ᗮ :=
    Submodule.eq_of_le_of_finrank_eq hTp_le (by
      rw [LinearMap.finrank_range_of_inj (show Injective (fderiv ℝ Gp zp).toLinearMap from hDp_inj),
        hfin_perp]
      simp)
  have hTq_eq : Tq = (Submodule.span ℝ {w})ᗮ :=
    Submodule.eq_of_le_of_finrank_eq hTq_le (by
      rw [LinearMap.finrank_range_of_inj (show Injective (fderiv ℝ Gq zq).toLinearMap from hDq_inj),
        hfin_perp]
      simp)
  have hTpTq : Tp = Tq := hTp_eq.trans hTq_eq.symm
  -- Pick a common orthonormal tangent frame e_i = dGp(bp i) = dGq(bq i).
  have hdimP : Module.finrank ℝ Plane = 2 := by simp
  obtain ⟨bp, hbp⟩ := exists_orthonormal_inducedChartFrame hdimP hDp_inj
  have hmem_q : ∀ i : Fin 2, fderiv ℝ Gp zp (bp i) ∈ LinearMap.range (fderiv ℝ Gq zq).toLinearMap :=
    fun i ↦ by
      have : fderiv ℝ Gp zp (bp i) ∈ Tq := hTpTq ▸ ⟨bp i, rfl⟩
      exact this
  let eq_v : Fin 2 → Plane := fun i ↦
    (LinearEquiv.ofInjective (fderiv ℝ Gq zq).toLinearMap hDq_inj).symm ⟨fderiv ℝ Gp zp (bp i), hmem_q i⟩
  have hmap_q : ∀ i : Fin 2, fderiv ℝ Gq zq (eq_v i) = fderiv ℝ Gp zp (bp i) := fun i ↦
    congrArg Subtype.val
      ((LinearEquiv.ofInjective (fderiv ℝ Gq zq).toLinearMap hDq_inj).apply_symm_apply _)
  have heq_v_linind : LinearIndependent ℝ eq_v := by
    apply LinearIndependent.of_comp (fderiv ℝ Gq zq).toLinearMap
    simpa only [Function.comp_def, ContinuousLinearMap.coe_coe, hmap_q] using hbp.linearIndependent
  let bq : Module.Basis (Fin 2) ℝ Plane :=
    basisOfLinearIndependentOfCardEqFinrank heq_v_linind (by simp)
  have hbq_apply : ∀ i, bq i = eq_v i := fun i ↦ by simp [bq]
  have hbq : Orthonormal ℝ (fun i ↦ fderiv ℝ Gq zq (bq i)) := by
    simpa only [hbq_apply, hmap_q] using hbp
  -- Second variation along each common direction e_i.
  have hsec : ∀ i : Fin 2,
      0 ≤ ⟪w, fderiv ℝ (fderiv ℝ Gp) zp (bp i) (bp i) - fderiv ℝ (fderiv ℝ Gq) zq (bq i) (bq i)⟫_ℝ := by
    intro i
    let ξ := bp i
    let ζ := bq i
    let d : ℝ → E := fun s ↦ Gp (zp + s • ξ) - Gq (zq + s • ζ)
    have hloc : IsLocalMin (fun s : ℝ ↦ ‖d s‖ ^ 2) 0 := by
      have ht : Tendsto (fun s : ℝ ↦ (zp + s • ξ, zq + s • ζ)) (𝓝 0) (𝓝 (zp, zq)) :=
        (tendsto_ray_zero zp ξ).prodMk_nhds (tendsto_ray_zero zq ζ)
      exact (ht.eventually hmin_chart).mono fun s hs ↦ by
        simpa only [d, zero_smul, add_zero] using hs
    have hd_ev : ∀ᶠ s : ℝ in 𝓝 0,
        ContDiffAt ℝ 2 Gp (zp + s • ξ) ∧ ContDiffAt ℝ 2 Gq (zq + s • ζ) :=
      ((tendsto_ray_zero zp ξ).eventually (hGp_c.eventually (by simp))).and
        ((tendsto_ray_zero zq ζ).eventually (hGq_c.eventually (by simp)))
    have hray_d : ∀ s, ContDiffAt ℝ 2 Gp (zp + s • ξ) → ContDiffAt ℝ 2 Gq (zq + s • ζ) →
        HasDerivAt d (fderiv ℝ Gp (zp + s • ξ) ξ - fderiv ℝ Gq (zq + s • ζ) ζ) s := by
      intro s hp_s hq_s
      exact ((hp_s.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_ray zp ξ s)).sub
        ((hq_s.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_ray zq ζ s))
    let v : ℝ → E := fun s ↦ fderiv ℝ Gp (zp + s • ξ) ξ - fderiv ℝ Gq (zq + s • ζ) ζ
    have hv0 : v 0 = 0 := by
      simp only [v, zero_smul, add_zero, ξ, ζ, hbq_apply, hmap_q, sub_self]
    have hderiv_ev : deriv (fun s : ℝ ↦ ‖d s‖ ^ 2) =ᶠ[𝓝 0] fun s ↦ 2 * ⟪d s, v s⟫_ℝ :=
      hd_ev.mono fun s ⟨hp_s, hq_s⟩ ↦ (hray_d s hp_s hq_s).norm_sq.deriv
    have hDv : HasDerivAt v (fderiv ℝ (fderiv ℝ Gp) zp ξ ξ - fderiv ℝ (fderiv ℝ Gq) zq ζ ζ) 0 :=
      (hasDerivAt_fderiv_ray hGp_c).sub (hasDerivAt_fderiv_ray hGq_c)
    have hDd0 : HasDerivAt d (v 0) 0 := hray_d 0 (by simpa using hGp_c) (by simpa using hGq_c)
    have hsecond : HasDerivAt (deriv (fun s : ℝ ↦ ‖d s‖ ^ 2))
        (2 * ⟪w, fderiv ℝ (fderiv ℝ Gp) zp ξ ξ - fderiv ℝ (fderiv ℝ Gq) zq ζ ζ⟫_ℝ) 0 := by
      have hinner := (hDd0.inner ℝ hDv).const_mul 2
      have hval : 2 * (⟪d 0, fderiv ℝ (fderiv ℝ Gp) zp ξ ξ - fderiv ℝ (fderiv ℝ Gq) zq ζ ζ⟫_ℝ +
          ⟪v 0, v 0⟫_ℝ) =
          2 * ⟪w, fderiv ℝ (fderiv ℝ Gp) zp ξ ξ - fderiv ℝ (fderiv ℝ Gq) zq ζ ζ⟫_ℝ := by
        have hd0 : d 0 = w := by simp only [d, zero_smul, add_zero, hGp_eq, hGq_eq, w]
        rw [hd0, hv0, inner_zero_left, add_zero]
      rw [hval] at hinner
      exact hinner.congr_of_eventuallyEq hderiv_ev
    have hdiff_ev : ∀ᶠ s : ℝ in 𝓝 0, DifferentiableAt ℝ (fun t : ℝ ↦ ‖d t‖ ^ 2) s :=
      hd_ev.mono fun s ⟨hp_s, hq_s⟩ ↦ (hray_d s hp_s hq_s).norm_sq.differentiableAt
    have hnonneg : 0 ≤ 2 * ⟪w, fderiv ℝ (fderiv ℝ Gp) zp ξ ξ - fderiv ℝ (fderiv ℝ Gq) zq ζ ζ⟫_ℝ :=
      second_deriv_nonneg_of_isLocalMin hloc hdiff_ev hsecond
    linarith
  -- Project onto Tpᗮ = Tqᗮ and sum over i : Fin 2.
  have hspan_p : Submodule.span ℝ (range (fun i ↦ fderiv ℝ Gp zp (bp i))) = Tp := by
    rw [Set.range_comp' (fderiv ℝ Gp zp) bp]
    change Submodule.span ℝ ((fderiv ℝ Gp zp).toLinearMap '' range bp) = Tp
    rw [← Submodule.map_span, bp.span_eq, Submodule.map_top]
  have hspan_q : Submodule.span ℝ (range (fun i ↦ fderiv ℝ Gq zq (bq i))) = Tq := by
    rw [Set.range_comp' (fderiv ℝ Gq zq) bq]
    change Submodule.span ℝ ((fderiv ℝ Gq zq).toLinearMap '' range bq) = Tq
    rw [← Submodule.map_span, bq.span_eq, Submodule.map_top]
  have hsum : 0 ≤ ∑ i : Fin 2, ⟪w, chartNormalHessian Gp zp bp (bp i) (bp i) -
      chartNormalHessian Gq zq bq (bq i) (bq i)⟫_ℝ := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hp_proj : ⟪w, chartNormalHessian Gp zp bp (bp i) (bp i)⟫_ℝ =
        ⟪w, fderiv ℝ (fderiv ℝ Gp) zp (bp i) (bp i)⟫_ℝ := by
      let v := fderiv ℝ (fderiv ℝ Gp) zp (bp i) (bp i)
      change ⟪w, (Submodule.span ℝ (range (fun j ↦ fderiv ℝ Gp zp (bp j))))ᗮ.starProjection v⟫_ℝ = ⟪w, v⟫_ℝ
      rw [hspan_p]
      have hdecomp : Tp.starProjection v + Tpᗮ.starProjection v = v :=
        Submodule.starProjection_add_starProjection_orthogonal v
      have horth : ⟪w, Tp.starProjection v⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact hw_Tp (Tp.starProjection v) (Tp.starProjection_apply_mem v)
      have := congrArg (fun x ↦ ⟪w, x⟫_ℝ) hdecomp
      rw [inner_add_right, horth, zero_add] at this
      exact this
    have hq_proj : ⟪w, chartNormalHessian Gq zq bq (bq i) (bq i)⟫_ℝ =
        ⟪w, fderiv ℝ (fderiv ℝ Gq) zq (bq i) (bq i)⟫_ℝ := by
      let v := fderiv ℝ (fderiv ℝ Gq) zq (bq i) (bq i)
      change ⟪w, (Submodule.span ℝ (range (fun j ↦ fderiv ℝ Gq zq (bq j))))ᗮ.starProjection v⟫_ℝ = ⟪w, v⟫_ℝ
      rw [hspan_q]
      have hdecomp : Tq.starProjection v + Tqᗮ.starProjection v = v :=
        Submodule.starProjection_add_starProjection_orthogonal v
      have horth : ⟪w, Tq.starProjection v⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact hw_Tq (Tq.starProjection v) (Tq.starProjection_apply_mem v)
      have := congrArg (fun x ↦ ⟪w, x⟫_ℝ) hdecomp
      rw [inner_add_right, horth, zero_add] at this
      exact this
    rw [inner_sub_right, hp_proj, hq_proj, ← inner_sub_right]
    exact hsec i
  have hBasis : frame = ⇑(Module.Basis.finTwoProd ℝ) := by
    funext i; fin_cases i <;> simp
  have hHp : materialImmersionMeanCurvature f p = ∑ i : Fin 2, chartNormalHessian Gp zp bp (bp i) (bp i) := by
    change chartMeanCurvatureVector Gp frame zp = _
    rw [hBasis]
    exact chartMeanCurvatureVector_eq_sum_orthonormal Gp (Module.Basis.finTwoProd ℝ) bp zp hbp
  have hHq : materialImmersionMeanCurvature f q = ∑ i : Fin 2, chartNormalHessian Gq zq bq (bq i) (bq i) := by
    change chartMeanCurvatureVector Gq frame zq = _
    rw [hBasis]
    exact chartMeanCurvatureVector_eq_sum_orthonormal Gq (Module.Basis.finTwoProd ℝ) bq zq hbq
  have hrew : ∑ i : Fin 2, ⟪w, chartNormalHessian Gp zp bp (bp i) (bp i) -
      chartNormalHessian Gq zq bq (bq i) (bq i)⟫_ℝ =
      ⟪w, materialImmersionMeanCurvature f p - materialImmersionMeanCurvature f q⟫_ℝ := by
    rw [hHp, hHq, ← Finset.sum_sub_distrib, inner_sum]
  linarith

end Variation

section Main

/-- A smooth mean curvature flow of a compact surface in a 3-dimensional real
inner product space preserves injectivity and closed topological embedding on
every slice `t ∈ [0, T)`. -/
public theorem compact_mcf_preserves_embeddedness
    (hdim : Module.finrank ℝ E = 3)
    {F : ℝ × M → E} {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s, w)) x))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u, x))
      (materialImmersionMeanCurvature (fun w ↦ F (s, w)) x) s)
    (hInj0 : Injective (fun x ↦ F (0, x))) :
    ∀ t ∈ Ico 0 T, Injective (fun x ↦ F (t, x)) ∧ Topology.IsClosedEmbedding (fun x ↦ F (t, x)) := by
  intro T₁ hT₁
  have hslice_cont : Continuous (fun x : M ↦ F (T₁, x)) :=
    (contMDiffOn_univ.mp (hF.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      (fun _ _ ↦ ⟨hT₁, mem_univ _⟩))).continuous
  suffices hInj : Injective (fun x : M ↦ F (T₁, x)) from
    ⟨hInj, hslice_cont.isClosedEmbedding hInj⟩
  by_cases hT₁0 : T₁ = 0
  · subst hT₁0; exact hInj0
  have hT₁_pos : 0 < T₁ := lt_of_le_of_ne hT₁.1 (Ne.symm hT₁0)
  by_contra hNotInj
  obtain ⟨p₁, q₁, heq₁, hne₁⟩ := Function.not_injective_iff.mp hNotInj
  -- Step 1: Uniform local injectivity on an open neighborhood of the diagonal.
  obtain ⟨U_diag, hU_open, hdiag_sub, hU_inj⟩ :=
    exists_uniform_diag_injective hT₁.2 hF hImm
  -- Since M is compact Hausdorff, M × M is normal; shrink U_diag to U_inner.
  obtain ⟨U_inner, hUi_open, hdiag_i, hcl_sub⟩ :=
    normal_exists_closure_subset isClosed_diagonal hU_open hdiag_sub
  let K : Set (M × M) := U_innerᶜ
  have hK_closed : IsClosed K := hUi_open.isClosed_compl
  have hK_compact : IsCompact K := hK_closed.isCompact
  have hpq₁_K : (p₁, q₁) ∈ K := fun hmem ↦
    hU_inj T₁ ⟨hT₁_pos.le, le_rfl⟩ (p₁, q₁) (hcl_sub (subset_closure hmem)) hne₁ heq₁
  have hK_ne : K.Nonempty := ⟨(p₁, q₁), hpq₁_K⟩
  -- Continuity of the squared-distance function on [0, T₁] × (M × M).
  let dSq : ℝ → M × M → ℝ := fun t q ↦ ‖F (t, q.1) - F (t, q.2)‖ ^ 2
  have hdSq_cont : ContinuousOn (fun p : ℝ × (M × M) ↦ dSq p.1 p.2) (Icc 0 T₁ ×ˢ univ) := by
    have hFcont : ContinuousOn F (Icc 0 T₁ ×ˢ univ) :=
      hF.continuousOn.mono (prod_mono (fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 hT₁.2⟩) Subset.rfl)
    have h1 : ContinuousOn (fun p : ℝ × (M × M) ↦ F (p.1, p.2.1)) (Icc 0 T₁ ×ˢ univ) :=
      hFcont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
        (fun p hp ↦ ⟨hp.1, mem_univ _⟩)
    have h2 : ContinuousOn (fun p : ℝ × (M × M) ↦ F (p.1, p.2.2)) (Icc 0 T₁ ×ˢ univ) :=
      hFcont.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
        (fun p hp ↦ ⟨hp.1, mem_univ _⟩)
    exact (h1.sub h2).norm.pow 2
  -- Define m(t) = sInf (dSq t '' K).
  let m : ℝ → ℝ := fun t ↦ sInf (dSq t '' K)
  have hm_attained : ∀ t ∈ Icc 0 T₁, ∃ q ∈ K, dSq t q = m t ∧ ∀ r ∈ K, m t ≤ dSq t r := by
    intro t ht
    have hct : ContinuousOn (dSq t) K :=
      hdSq_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ _ ↦ ⟨ht, mem_univ _⟩)
    obtain ⟨q, hqK, hqmin⟩ := hK_compact.exists_isMinOn hK_ne hct
    have hle : ∀ r ∈ K, dSq t q ≤ dSq t r := fun r hr ↦ hqmin hr
    have heq : m t = dSq t q := le_antisymm
      (csInf_le ⟨dSq t q, by rintro _ ⟨r, hr, rfl⟩; exact hle r hr⟩ ⟨q, hqK, rfl⟩)
      (le_csInf (hK_ne.image (dSq t)) (by rintro _ ⟨r, hr, rfl⟩; exact hle r hr))
    exact ⟨q, hqK, heq.symm, fun r hr ↦ heq ▸ hle r hr⟩
  have hm_nonneg : ∀ t ∈ Icc 0 T₁, 0 ≤ m t := by
    intro t ht
    obtain ⟨q, _, hq, _⟩ := hm_attained t ht
    rw [← hq]
    exact sq_nonneg _
  -- m(0) > 0 since F(0, ·) is injective and K is disjoint from the diagonal.
  have hm0_pos : 0 < m 0 := by
    obtain ⟨q, hqK, hq, _⟩ := hm_attained 0 ⟨le_rfl, hT₁_pos.le⟩
    rw [← hq]
    have hne : q.1 ≠ q.2 := fun h ↦ hqK (hdiag_i h)
    have hsub_ne : F (0, q.1) - F (0, q.2) ≠ 0 := sub_ne_zero.mpr (mt (hInj0 ·) hne)
    exact sq_pos_of_pos (norm_pos_iff.mpr hsub_ne)
  -- m(T₁) = 0 since F(T₁, p₁) = F(T₁, q₁) and (p₁, q₁) ∈ K.
  have hmT1_zero : m T₁ = 0 := by
    obtain ⟨_, _, _, hle⟩ := hm_attained T₁ ⟨hT₁_pos.le, le_rfl⟩
    have h1 : m T₁ ≤ 0 := by
      calc m T₁ ≤ dSq T₁ (p₁, q₁) := hle (p₁, q₁) hpq₁_K
        _ = 0 := by simp [dSq, heq₁]
    exact le_antisymm h1 (hm_nonneg T₁ ⟨hT₁_pos.le, le_rfl⟩)
  -- Positive lower bound δ on [0, T₁] × frontier K.
  have hfr_sub : frontier K ⊆ U_diag \ diagonal M := by
    intro q hq
    rw [frontier_compl] at hq
    refine ⟨hcl_sub hq.1, fun hdiag ↦ hq.2 (hUi_open.interior_eq.symm ▸ hdiag_i hdiag)⟩
  have hcollar : ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc 0 T₁, ∀ q ∈ frontier K, δ ≤ dSq t q := by
    by_cases hfr_ne : (frontier K).Nonempty
    · have hfr_comp : IsCompact (Icc 0 T₁ ×ˢ frontier K) :=
        isCompact_Icc.prod isClosed_frontier.isCompact
      have hfr_cont : ContinuousOn (fun p : ℝ × (M × M) ↦ dSq p.1 p.2) (Icc 0 T₁ ×ˢ frontier K) :=
        hdSq_cont.mono (prod_mono Subset.rfl (subset_univ _))
      have hprod_ne : (Icc 0 T₁ ×ˢ frontier K).Nonempty :=
        Set.Nonempty.prod ⟨0, le_rfl, hT₁_pos.le⟩ hfr_ne
      obtain ⟨⟨t₀, q₀⟩, ⟨ht₀, hq₀⟩, hmin⟩ := hfr_comp.exists_isMinOn hprod_ne hfr_cont
      have hpos : 0 < dSq t₀ q₀ := by
        have hmem := hfr_sub hq₀
        have hne_F : F (t₀, q₀.1) ≠ F (t₀, q₀.2) := hU_inj t₀ ht₀ q₀ hmem.1 hmem.2
        exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne_F))
      exact ⟨dSq t₀ q₀, hpos, fun t ht q hq ↦ by exact hmin (show (t, q) ∈ Icc 0 T₁ ×ˢ frontier K from ⟨ht, hq⟩)⟩
    · exact ⟨1, one_pos, fun _ _ q hq ↦ False.elim (hfr_ne ⟨q, hq⟩)⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := hcollar
  -- Choose 0 < ε₀ < min (m 0) δ and 0 < η with η * T₁ < ε₀.
  let ε₀ : ℝ := min (m 0) δ / 2
  have hε₀_pos : 0 < ε₀ := half_pos (lt_min hm0_pos hδ_pos)
  have hε₀_m0 : ε₀ < m 0 := by
    have hle : min (m 0) δ ≤ m 0 := min_le_left _ _
    dsimp [ε₀]; linarith
  have hε₀_δ : ε₀ < δ := by
    have hle : min (m 0) δ ≤ δ := min_le_right _ _
    dsimp [ε₀]; linarith
  let η : ℝ := ε₀ / (2 * T₁)
  have hη_pos : 0 < η := div_pos hε₀_pos (by positivity)
  have hηT₁ : η * T₁ < ε₀ := by
    have : η * T₁ = ε₀ / 2 := by
      dsimp [η]
      field_simp [hT₁_pos.ne']
    linarith
  -- Continuity of m on [0, T₁] via upper semicontinuity + tube lemma for lower semicontinuity.
  have hm_cont : ContinuousOn m (Icc 0 T₁) := by
    intro t ht
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨qt, hqtK, hqt, hqt_min⟩ := hm_attained t ht
    -- Upper bound near t: evaluate at fixed qt.
    have hup : ∀ᶠ s in 𝓝[Icc 0 T₁] t, dSq s qt < m t + ε := by
      have hct : ContinuousWithinAt (fun s : ℝ ↦ dSq s qt) (Icc 0 T₁) t :=
        (hdSq_cont (t, qt) ⟨ht, mem_univ _⟩).comp (f := fun s : ℝ ↦ (s, qt))
          (continuous_id.prodMk continuous_const).continuousWithinAt (fun _ hs ↦ ⟨hs, mem_univ _⟩)
      exact hct.tendsto.eventually (by rw [hqt]; exact gt_mem_nhds (by linarith : m t < m t + ε))
    -- Lower bound near t: generalized tube lemma on {t} × K.
    have hlow : ∀ᶠ s in 𝓝[Icc 0 T₁] t, ∀ q ∈ K, dSq t q - ε < dSq s q := by
      let W : Set (Icc 0 T₁ × K) := {p | dSq t p.2.1 - ε < dSq p.1.1 p.2.1}
      have hW_open : IsOpen W := by
        have hc1 : Continuous (fun p : Icc 0 T₁ × K ↦ dSq t p.2.1 - ε) :=
          (hdSq_cont.comp_continuous
            (continuous_const.prodMk (continuous_subtype_val.comp continuous_snd))
            (fun _ ↦ ⟨ht, mem_univ _⟩)).sub continuous_const
        have hc2 : Continuous (fun p : Icc 0 T₁ × K ↦ dSq p.1.1 p.2.1) :=
          hdSq_cont.comp_continuous
            ((continuous_subtype_val.comp continuous_fst).prodMk
              (continuous_subtype_val.comp continuous_snd))
            (fun p ↦ ⟨p.1.2, mem_univ _⟩)
        exact isOpen_lt hc1 hc2
      have hsub : ({⟨t, ht⟩} : Set (Icc 0 T₁)) ×ˢ (univ : Set K) ⊆ W := by
        rintro ⟨_, q⟩ ⟨rfl, _⟩
        change dSq t q.1 - ε < dSq t q.1
        linarith
      obtain ⟨U, V, hU_open, _, htU, hV_univ, hUV⟩ :=
        generalized_tube_lemma isCompact_singleton (isCompact_iff_compactSpace.mp hK_compact).isCompact_univ hW_open hsub
      obtain ⟨U', hU'_open, hU'_eq⟩ := isOpen_induced_iff.mp hU_open
      have htU' : t ∈ U' := by
        have : (⟨t, ht⟩ : Icc 0 T₁) ∈ U := htU rfl
        rwa [← hU'_eq] at this
      filter_upwards [nhdsWithin_le_nhds (hU'_open.mem_nhds htU'), self_mem_nhdsWithin] with s hsU' hsI
      intro q hqK
      have hsU : (⟨s, hsI⟩ : Icc 0 T₁) ∈ U := hU'_eq ▸ hsU'
      exact hUV (show ((⟨s, hsI⟩ : Icc 0 T₁), (⟨q, hqK⟩ : K)) ∈ U ×ˢ V from
        ⟨hsU, hV_univ (mem_univ (⟨q, hqK⟩ : K))⟩)
    obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.mem_nhdsWithin_iff.mp (hup.and hlow)
    refine ⟨ρ, hρ_pos, fun s hs hst ↦ ?_⟩
    obtain ⟨hsup, hslow⟩ := hρ ⟨hst, hs⟩
    obtain ⟨qs, hqsK, hqs, hqs_min⟩ := hm_attained s hs
    rw [Real.dist_eq, abs_lt]
    constructor
    · have := hslow qs hqsK
      linarith [hqt_min qs hqsK]
    · linarith [hqs_min qt hqtK]
  -- Let g(t) = m(t) + η * t and t* = sInf {t ∈ [0, T₁] | g t ≤ ε₀}.
  let g : ℝ → ℝ := fun t ↦ m t + η * t
  have hg_cont : ContinuousOn g (Icc 0 T₁) :=
    hm_cont.add (continuousOn_const.mul continuousOn_id)
  let A : Set ℝ := {t ∈ Icc 0 T₁ | g t ≤ ε₀}
  have hA_ne : A.Nonempty := ⟨T₁, ⟨hT₁_pos.le, le_rfl⟩, by simp only [g, hmT1_zero, zero_add]; exact hηT₁.le⟩
  have hA_bdd : BddBelow A := ⟨0, fun _ ht ↦ ht.1.1⟩
  have hA_closed : IsClosed A :=
    hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let tstar : ℝ := sInf A
  have htstar_A : tstar ∈ A := hA_closed.csInf_mem hA_ne hA_bdd
  have htstar_Icc : tstar ∈ Icc 0 T₁ := htstar_A.1
  have htstar_ne0 : tstar ≠ 0 := by
    intro h0
    have hle : g 0 ≤ ε₀ := h0 ▸ htstar_A.2
    simp only [g, mul_zero, add_zero] at hle
    linarith
  have htstar_pos : 0 < tstar := lt_of_le_of_ne htstar_Icc.1 (Ne.symm htstar_ne0)
  have htstar_oo : tstar ∈ Ioo 0 T := ⟨htstar_pos, lt_of_le_of_lt htstar_Icc.2 hT₁.2⟩
  have hg_gt_before : ∀ t ∈ Ico 0 tstar, ε₀ < g t := by
    intro t ht
    by_contra! hle
    have hmem : t ∈ A := ⟨⟨ht.1, ht.2.le.trans htstar_Icc.2⟩, hle⟩
    have := csInf_le hA_bdd hmem
    linarith [ht.2]
  have hg_tstar_eq : g tstar = ε₀ := by
    apply le_antisymm htstar_A.2
    have hlim : Tendsto g (𝓝[Ico 0 tstar] tstar) (𝓝 (g tstar)) :=
      (hg_cont tstar htstar_Icc).mono (fun t ht ↦ ⟨ht.1, ht.2.le.trans htstar_Icc.2⟩)
    have hne_bot : (𝓝[Ico 0 tstar] tstar).NeBot := by
      have : tstar ∈ closure (Ico 0 tstar) := by
        rw [closure_Ico htstar_pos.ne]
        exact ⟨htstar_pos.le, le_rfl⟩
      exact mem_closure_iff_nhdsWithin_neBot.mp this
    exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht ↦ (hg_gt_before t ht).le)
  -- Pick a spatial minimizer (p*, q*) ∈ K at time t*.
  obtain ⟨⟨pstar, qstar⟩, hpq_K, hmin_eq, hmin_le⟩ := hm_attained tstar htstar_Icc
  have hdSq_lt_δ : dSq tstar (pstar, qstar) < δ := by
    have : dSq tstar (pstar, qstar) + η * tstar = ε₀ := by simpa [g, hmin_eq] using hg_tstar_eq
    linarith [mul_pos hη_pos htstar_pos]
  have hpq_int : (pstar, qstar) ∈ interior K := by
    by_contra hnot
    have hfr : (pstar, qstar) ∈ frontier K := ⟨subset_closure hpq_K, hnot⟩
    linarith [hδ tstar htstar_Icc (pstar, qstar) hfr]
  have hw_ne : F (tstar, pstar) - F (tstar, qstar) ≠ 0 := by
    intro h0
    have hd0 : dSq tstar (pstar, qstar) = 0 := by simp [dSq, h0]
    have h1 : ε₀ = η * tstar := by
      have : dSq tstar (pstar, qstar) + η * tstar = ε₀ := by simpa [g, hmin_eq] using hg_tstar_eq
      linarith
    have h2 : η * tstar ≤ η * T₁ := mul_le_mul_of_nonneg_left htstar_Icc.2 hη_pos.le
    linarith
  -- Step 3: Second spatial variation at (p*, q*) gives 0 ≤ 2 * ⟪w, H(p*) - H(q*)⟫.
  have hslice_smooth : ContMDiff IP 𝓘(ℝ, E) ∞ (fun w : M ↦ F (tstar, w)) :=
    contMDiffOn_univ.mp (hF.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      (fun _ _ ↦ ⟨⟨htstar_oo.1.le, htstar_oo.2⟩, mem_univ _⟩))
  have hspatial := inner_meanCurvature_sub_nonneg_of_dist_min hdim hslice_smooth
    (hImm tstar ⟨htstar_oo.1.le, htstar_oo.2⟩) hpq_int
    (fun r hr ↦ by change dSq tstar (pstar, qstar) ≤ dSq tstar r; rw [hmin_eq]; exact hmin_le r hr) hw_ne
  -- Step 4: Time derivative of t ↦ ‖F(t, p*) - F(t, q*)‖² + η * t at t*.
  let φ : ℝ → ℝ := fun t ↦ dSq t (pstar, qstar) + η * t
  have hφ_deriv : HasDerivAt φ
      (2 * ⟪F (tstar, pstar) - F (tstar, qstar),
        materialImmersionMeanCurvature (fun w ↦ F (tstar, w)) pstar -
        materialImmersionMeanCurvature (fun w ↦ F (tstar, w)) qstar⟫_ℝ + η) tstar := by
    have hdiff := (hFlow tstar htstar_oo pstar).sub (hFlow tstar htstar_oo qstar)
    exact hdiff.norm_sq.add (by simpa using (hasDerivAt_id tstar).const_mul η)
  have hφ_gt_before : ∀ t ∈ Ico 0 tstar, φ tstar < φ t := by
    intro t ht
    have h1 : φ tstar = ε₀ := by simpa [φ, g, hmin_eq] using hg_tstar_eq
    have h2 : g t ≤ φ t := by
      have ht_Icc : t ∈ Icc 0 T₁ := ⟨ht.1, ht.2.le.trans htstar_Icc.2⟩
      obtain ⟨_, _, _, hle⟩ := hm_attained t ht_Icc
      change m t + η * t ≤ dSq t (pstar, qstar) + η * t
      linarith [hle (pstar, qstar) hpq_K]
    linarith [hg_gt_before t ht]
  have hφ_deriv_nonpos : 2 * ⟪F (tstar, pstar) - F (tstar, qstar),
      materialImmersionMeanCurvature (fun w ↦ F (tstar, w)) pstar -
      materialImmersionMeanCurvature (fun w ↦ F (tstar, w)) qstar⟫_ℝ + η ≤ 0 := by
    have hslope := hφ_deriv.tendsto_slope_zero_left
    have hneg_ev : ∀ᶠ h : ℝ in 𝓝[<] 0, h⁻¹ • (φ (tstar + h) - φ tstar) ≤ 0 := by
      have hmem : ∀ᶠ h : ℝ in 𝓝[<] 0, -tstar < h ∧ h < 0 :=
        inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (neg_lt_zero.mpr htstar_pos))) self_mem_nhdsWithin
      filter_upwards [hmem] with h ⟨h1, h2⟩
      rw [smul_eq_mul]
      have ht_mem : tstar + h ∈ Ico 0 tstar := ⟨by linarith, by linarith⟩
      exact (mul_neg_of_neg_of_pos (inv_lt_zero.mpr h2) (sub_pos.mpr (hφ_gt_before _ ht_mem))).le
    exact le_of_tendsto hslope hneg_ev
  linarith

end Main

end LeanGeometry.Ilmanen1995
