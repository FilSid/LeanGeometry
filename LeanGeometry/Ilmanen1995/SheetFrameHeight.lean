module

public import LeanGeometry.Ilmanen1995.TransverseComponentGraphs
import all LeanGeometry.Ilmanen1995.TransverseComponentGraphs
import LeanGeometry.Ilmanen1995.EmbeddedRegularLocusSheetCount
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Positivity

/-! # Smoothness and Hessian bounds for a height in a prescribed frame -/

namespace LeanGeometry.Ilmanen1995
open Filter Function MeasureTheory Set Metric
open scoped InnerProductSpace ContDiff Topology

local notation "P" => ℝ × ℝ
local notation "D" => fderiv ℝ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (e : OrthonormalBasis (Fin 3) ℝ E) {g : P → ℝ} {z : P} {t C : ℝ}

omit [FiniteDimensional ℝ E] in
private theorem inner_frame_height (y : P) : ⟪frameGraphParam e g y, e 2⟫_ℝ = g y := by
  simp [frameGraphParam, inner_add_left, real_inner_smul_left, orthonormal_iff_ite.mp e.orthonormal]

/-- A small-slope frame graph on a smooth sheet inherits full smoothness,
although continuation only used twice differentiable heights. -/
public theorem smooth_frame_graph_on_sheet [MeasurableSpace E]
    {Z : Measure (SurfaceVarifoldPoint E)} {B : Set E} {U : Set P}
    (ho : IsOpen U) (hg : ContDiffOn ℝ 1 g U)
    (hi : frameGraphParam e g '' U ⊆ (surfaceVarifoldMass Z).support)
    (hs : ∀ y ∈ U, ‖D g y‖ ≤ quantitativeCGrad)
    (hpatch : ∀ y ∈ U, HasUnitSmoothShrinkerGraphAt Z B (frameGraphParam e g y)) :
    ContDiffOn ℝ ∞ g U := by
  intro x hx
  let F := frameGraphParam e g
  obtain ⟨W, π, V, G, _, h, hp, _, _, _, _, hG, _⟩ := hpatch x hx
  have ht := frameGraphParam_mem_transversePoints e ho hg hi hx (hs x hx)
  have hj := injective_frameCoord_comp_of_closure e h hp (subset_closure ht)
  let a := π (F x)
  let ψ := frameCoord e ∘ G
  let L : P ≃L[ℝ] P := LinearEquiv.toContinuousLinearEquiv
    (LinearEquiv.ofBijective ((frameCoord e).comp (D G a)).toLinearMap
      ⟨hj, LinearMap.injective_iff_surjective.mp hj⟩)
  have hGa : ContDiffAt ℝ ∞ G a := hG.contDiffAt (h.2.1.mem_nhds (h.regular.1 _ hp).1)
  have hψ : ContDiffAt ℝ ∞ ψ a := (frameCoord e).contDiff.contDiffAt.comp a hGa
  have hf : HasFDerivAt ψ (L : P →L[ℝ] P) a :=
    (frameCoord e).hasFDerivAt.comp a (hGa.differentiableAt (by simp)).hasFDerivAt
  let φ := hψ.localInverse hf (by simp)
  have he : ψ a = x := by
    change frameCoord e (G (π (F x))) = x
    rw [(show G (π (F x)) = F x from (h.regular.1 _ hp).2)]
    exact frameCoord_graph_apply e g x
  have hφ : ContDiffAt ℝ ∞ φ x := he ▸ hψ.to_localInverse hf (by simp)
  have hφx : φ x = a := by
    conv_lhs => rw [← he]
    exact hψ.localInverse_apply_image hf (by simp)
  have hF : ContinuousAt F x := (contDiffOn_frameGraphParam e hg).continuousOn.continuousAt
    (ho.mem_nhds hx)
  have hloc : ∀ᶠ y in 𝓝 a, φ (ψ y) = y :=
    (hψ.hasStrictFDerivAt hf (by simp)).eventually_left_inverse
  have heq : g =ᶠ[𝓝 x] fun y ↦ ⟪G (φ y), e 2⟫_ℝ := by
    filter_upwards [ho.mem_nhds hx, hF.preimage_mem_nhds (h.1.mem_nhds hp.2),
      (π.continuous.continuousAt.comp hF).eventually hloc] with y hy hy' hy''
    have hyG : G (π (F y)) = F y := (h.regular.1 _ ⟨hi (mem_image_of_mem _ hy), hy'⟩).2
    change φ (frameCoord e (G (π (F y)))) = π (F y) at hy''
    rw [hyG, show frameCoord e (F y) = y from frameCoord_graph_apply e g y] at hy''
    rw [hy'', hyG]
    exact (inner_frame_height e y).symm
  have hGa' : ContDiffAt ℝ ∞ G (φ x) := hφx.symm ▸ hGa
  exact (((hGa'.comp x hφ).inner ℝ contDiffAt_const).congr_of_eventuallyEq heq).contDiffWithinAt

omit [FiniteDimensional ℝ E] in
private theorem normal_height_bounds {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (π : X →L[ℝ] P) (hπ : ∀ a, ‖π a‖ ≤ ‖a‖)
    (ht : 0 < t) (hg : ContDiffOn ℝ ∞ g (ball z t)) (hz : D g z = 0)
    (hC : 0 ≤ C) (hH : ∀ y ∈ ball z t, ‖D (D g) y‖ ≤ C) :
    let H := fun a : X ↦ (g (z + π a) - g z) • e 2
    D H 0 = 0 ∧ ∀ a ∈ ball (0 : X) t, ContDiffAt ℝ ∞ H a ∧ ‖D (D H) a‖ ≤ C := by
  let H := fun a : X ↦ (g (z + π a) - g z) • e 2
  let f := fun a : X ↦ z + π a
  have hf (a) (ha : a ∈ ball (0:X) t) : f a ∈ ball z t := by
    simpa [f, dist_eq_norm, mem_ball] using (hπ a).trans_lt (mem_ball_zero_iff.mp ha)
  have hdiff (a) (ha : a ∈ ball (0:X) t) := hg.contDiffAt (isOpen_ball.mem_nhds (hf a ha))
  have hd (a) (ha : a ∈ ball (0:X) t) (v : X) : D H a v = D g (f a) (π v) • e 2 := by
    have h := ((((hdiff a ha).differentiableAt (by simp)).hasFDerivAt.comp a
      (π.hasFDerivAt.const_add z)).sub_const (g z)).smul_const (e 2)
    exact DFunLike.congr_fun h.fderiv v
  constructor
  · change D H 0 = 0
    ext v
    rw [hd _ (mem_ball_self ht)]
    simp [f, hz]
  intro a ha
  constructor
  · exact (((hdiff a ha).comp a (contDiffAt_const.add π.contDiff.contDiffAt)).sub
      contDiffAt_const).smul contDiffAt_const
  change ‖D (D H) a‖ ≤ C
  apply norm_fderiv_le_of_lip' ℝ hC
  filter_upwards [isOpen_ball.mem_nhds ha] with b hb
  have hm := (convex_ball z t).norm_image_sub_le_of_norm_fderiv_le
    (fun w hw ↦ ((hg.contDiffAt (isOpen_ball.mem_nhds hw)).fderiv_right
      (m := 1) (by simp)).differentiableAt_one) hH (hf a ha) (hf b hb)
  have hba : ‖f b - f a‖ ≤ ‖b-a‖ := by simpa [f, map_sub] using hπ (b-a)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [sub_apply, hd b hb, hd a ha, ← sub_smul, norm_smul,
    e.orthonormal.norm_eq_one, mul_one, ← sub_apply]
  exact ((D g (f b) - D g (f a)).le_opNorm (π v)).trans (mul_le_mul
    (hm.trans (mul_le_mul_of_nonneg_left hba hC)) (hπ v) (norm_nonneg _) (by positivity))

/-- Passing from the parameter square to the actual horizontal subspace does
not enlarge the second-derivative bound. The whole support in the smaller
ball remains represented. -/
public theorem exists_normal_height_of_frame_patch {S : Set E} {q : E}
    (hdim : Module.finrank ℝ E = 3) (ht : 0 < t)
    (hg : ContDiffOn ℝ ∞ g (ball (frameCoord e q) t))
    (hp : frameGraphParam e g (frameCoord e q) = q) (hz : D g (frameCoord e q) = 0)
    (hC : 0 ≤ C) (hH : ∀ y ∈ ball (frameCoord e q) t, ‖D (D g) y‖ ≤ C)
    (hi : frameGraphParam e g '' ball (frameCoord e q) t ⊆ S)
    (hc : S ∩ ball q t ⊆ frameGraphParam e g '' ball (frameCoord e q) t) :
    ∃ (L : Submodule ℝ E) (H : L → E),
      Module.finrank ℝ L = 2 ∧ H 0 = 0 ∧ D H 0 = 0 ∧
      (∀ a ∈ ball (0:L) t, ContDiffAt ℝ ∞ H a ∧ ContinuousLinearMap.opNorm (D (D H) a) ≤ C) ∧
      (∀ a : L, H a ∈ Lᗮ) ∧
      (fun a : L ↦ q + (a : E) + H a) '' ball (0:L) t ⊆ S ∧
      S ∩ ball q t ⊆ (fun a : L ↦ q + (a : E) + H a) '' ball (0:L) t := by
  let L := LinearMap.ker (innerSL ℝ (e 2)).toLinearMap
  let π := (frameCoord e).comp L.subtypeL
  let z := frameCoord e q
  let H := fun a : L ↦ (g (z + π a) - g z) • e 2
  have hπ (a : L) : ‖π a‖ ≤ ‖a‖ := norm_frameCoord_le e a.val
  have hrank : Module.finrank ℝ L = 2 := by
    have hn : (innerSL ℝ (e 2)).toLinearMap ≠ 0 := by
      intro h
      have he := DFunLike.congr_fun h (e 2)
      change ⟪e 2, e 2⟫_ℝ = 0 at he
      simp [e.orthonormal.norm_eq_one] at he
    exact Nat.add_right_cancel ((Module.Dual.finrank_ker_add_one_of_ne_zero hn).trans hdim)
  have horth (a : L) : H a ∈ Lᗮ := by
    intro v hv
    change ⟪e 2, v⟫_ℝ = 0 at hv
    rw [real_inner_comm] at hv
    simp only [H, real_inner_smul_right, hv, mul_zero]
  have heq (a : L) : q + (a : E) + H a = frameGraphParam e g (z + π a) := by
    have hA := frameGraphParam_reconstruct e a.val
    have hzero : ⟪a.val, e 2⟫_ℝ = 0 := (real_inner_comm _ _).trans a.property
    rw [hzero, zero_smul, add_zero] at hA
    change (π a).1 • e 0 + (π a).2 • e 1 = a.val at hA
    have hq : z.1 • e 0 + z.2 • e 1 + g z • e 2 = q := hp
    simp only [frameGraphParam, Prod.fst_add, Prod.snd_add, add_smul, H, sub_smul]
    rw [← hA, ← hq]
    module
  obtain ⟨hd, hh⟩ := normal_height_bounds e π hπ ht hg hz hC hH
  refine ⟨L, H, hrank, by simp [H], hd, hh, horth, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    dsimp only; rw [heq]
    apply hi
    refine ⟨z + π a, ?_, rfl⟩
    change z + π a ∈ ball z t
    simpa [mem_ball, dist_eq_norm] using (hπ a).trans_lt (mem_ball_zero_iff.mp ha)
  · intro x hx
    obtain ⟨y, _, hy⟩ := hc hx
    have hcoord : frameCoord e x = y := by rw [← hy, frameCoord_graph_apply]
    let v := x - q
    let a₀ := v - ⟪v, e 2⟫_ℝ • e 2
    have ha₀ : a₀ ∈ L := by
      change ⟪e 2, v - ⟪v, e 2⟫_ℝ • e 2⟫_ℝ = 0
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        e.orthonormal.norm_eq_one, one_pow, mul_one, real_inner_comm, sub_self]
    let a : L := ⟨a₀, ha₀⟩
    have hnorm : ‖a‖ ≤ ‖v‖ := by
      change ‖v - ⟪v, e 2⟫_ℝ • e 2‖ ≤ ‖v‖
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_smul,
        real_inner_smul_right, e.orthonormal.norm_eq_one, mul_one, Real.norm_eq_abs, sq_abs]
      linarith [sq_nonneg ⟪v, e 2⟫_ℝ]
    have hπa : z + π a = y := by
      have hn : frameCoord e (e 2) = 0 := by
        ext <;> simp [frameCoord, orthonormal_iff_ite.mp e.orthonormal]
      change frameCoord e q + frameCoord e (v - ⟪v, e 2⟫_ℝ • e 2) = y
      rw [map_sub, map_smul, hn, smul_zero, sub_zero]
      unfold v
      rw [map_sub, add_sub_cancel, hcoord]
    refine ⟨a, mem_ball_zero_iff.mpr (hnorm.trans_lt ?_), ?_⟩
    · simpa only [v, mem_ball, dist_eq_norm] using hx.2
    · dsimp only; rw [heq, hπa, hy]

end LeanGeometry.Ilmanen1995
