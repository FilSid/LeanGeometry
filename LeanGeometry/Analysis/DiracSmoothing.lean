module

public import LeanGeometry.Analysis.DiracSmoothingCommutator
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Smooth graph approximation for a first-order system

On a finite-dimensional real normed space with Haar measure, mollify compactly
supported `Lᵖ` inputs whose image under a first-order complex linear system is in
`Lᵖ` in the distributional sense. All components use one sequence of radii, and
all approximants are supported on one compact subset of the prescribed open set.
-/

public section
noncomputable section

open MeasureTheory Filter Set ContinuousLinearMap
open scoped Topology ContDiff Convolution Pointwise ENNReal

namespace DiracSmoothing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] {μ : Measure E}
  {I J D : Type*} [Fintype I] [Fintype D]
  {K U : Set E} {p : ℝ≥0∞}

private def row (v : D → E) (A : I → D → E → ℂ) (B u : I → E → ℂ) (x : E) : ℂ :=
  ∑ i, ((∑ d, A i d x * fderiv ℝ (u i) x (v d)) + B i x * u i x)

private def testRow (μ : Measure E) (v : D → E) (A : I → D → E → ℂ)
    (B u : I → E → ℂ) (φ : E → ℝ) : ℂ :=
  ∑ i, ((∑ d, ∫ y, -(fderiv ℝ (fun t ↦ φ t • A i d t) y (v d)) * u i y ∂μ) +
    ∫ y, φ y • (B i y * u i y) ∂μ)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem tendsto_add (hp : 1 ≤ p) {f g : ℝ → E → ℂ}
    (hf : Tendsto (fun r ↦ eLpNorm (f r) p μ) (𝓝[>] 0) (𝓝 0))
    (hg : Tendsto (fun r ↦ eLpNorm (g r) p μ) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r ↦ eLpNorm (fun x ↦ f r x + g r x) p μ) (𝓝[>] 0) (𝓝 0) := by
  have ht := hf.add hg
  rw [add_zero] at ht
  exact tendsto_const_nhds.squeeze ht (fun _ ↦ zero_le) (fun _ ↦ eLpNorm_add_le hp)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem tendsto_sum (hp : 1 ≤ p) {f : I → ℝ → E → ℂ}
    (hf : ∀ i, Tendsto (fun r ↦ eLpNorm (f i r) p μ) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r ↦ eLpNorm (fun x ↦ ∑ i, f i r x) p μ) (𝓝[>] 0) (𝓝 0) := by
  have ht := tendsto_finsetSum (f := fun i r ↦ eLpNorm (f i r) p μ)
    (a := fun _ ↦ (0 : ℝ≥0∞)) Finset.univ (fun i _ ↦ hf i)
  rw [Finset.sum_const_zero] at ht
  refine tendsto_const_nhds.squeeze ht (fun _ ↦ zero_le) fun r ↦ ?_
  simpa only [← Finset.sum_apply] using
    (eLpNorm_sum_le (μ := μ) (s := Finset.univ) (f := fun i ↦ f i r) hp)

variable [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]

private theorem tendsto_graph (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    {v : D → E} {A : I → D → E → ℂ} {B u : I → E → ℂ} {g : E → ℂ}
    (hA : ∀ i d, ContDiff ℝ 1 (A i d)) (hAc : ∀ i d, HasCompactSupport (A i d))
    (hB : ∀ i, MemLp (B i) ⊤ μ) (hu : ∀ i, MemLp (u i) p μ) (hg : MemLp g p μ)
    (hw : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ y, φ y • g y ∂μ = testRow μ v A B u φ)
    {k : E → ℝ} (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k) (hk1 : ∫ z, k z ∂μ = 1) :
    Tendsto (fun r ↦ eLpNorm
      (row v A B (fun i ↦ dilateKernel r k ⋆[lsmul ℝ ℝ, μ] u i) - g) p μ)
      (𝓝[>] 0) (𝓝 0) := by
  have hk' : ContDiff ℝ 1 k := hk.of_le (by simp)
  let F := fun i d r x ↦
    A i d x * fderiv ℝ (dilateKernel r k ⋆[lsmul ℝ ℝ, μ] u i) x (v d) -
      ∫ y, -(fderiv ℝ (fun t ↦ dilateKernel r k (x - t) • A i d t) y (v d)) * u i y ∂μ
  let G := fun i r x ↦ B i x * (dilateKernel r k ⋆[lsmul ℝ ℝ, μ] u i) x -
    ∫ y, dilateKernel r k (x - y) • (B i y * u i y) ∂μ
  have hF (i : I) := tendsto_sum hp (f := F i) fun d ↦
    tendsto_eLpNorm_friedrichs_commutator hp hp' (hu i) hk' hkc (hA i d) (hAc i d) (v d)
  have hG (i : I) := tendsto_eLpNorm_mul_commutator hp hp' (hu i) hk' hkc hk1 (hB i)
  have hFG := tendsto_sum hp (f := fun i r x ↦ (∑ d, F i d r x) + G i r x)
    (fun i ↦ tendsto_add hp (f := fun r x ↦ ∑ d, F i d r x) (g := G i) (hF i) (hG i))
  have ht := tendsto_add hp (f := fun r x ↦ ∑ i, ((∑ d, F i d r x) + G i r x))
    (g := fun r ↦ (dilateKernel r k ⋆[lsmul ℝ ℝ, μ] g) - g) hFG
    (tendsto_eLpNorm_dilateKernel_convolution_sub hp hp' hg hk' hkc hk1)
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  refine congrArg (fun f : E → ℂ ↦ eLpNorm f p μ) (funext fun x ↦ ?_)
  have hφ : ContDiff ℝ ∞ (fun y ↦ dilateKernel r k (x - y)) :=
    (contDiff_dilateKernel hk r).comp (contDiff_const.sub contDiff_id)
  have hφc : HasCompactSupport (fun y ↦ dilateKernel r k (x - y)) :=
    (hasCompactSupport_dilateKernel hkc hr.ne').comp_homeomorph (Homeomorph.subLeft x)
  simp only [Pi.sub_apply, convolution_lsmul_swap (g := g), hw _ hφ hφc, row, testRow,
    F, G, Finset.sum_sub_distrib, sub_add_sub_comm]
  abel

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private theorem eventually_tsupport {L : Set E} (hK : IsCompact K) (hL : IsCompact L)
    (hKL : K ⊆ interior L) {k : E → ℝ} (hkc : HasCompactSupport k) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ ∀ u : E → ℂ, Function.support u ⊆ K →
      tsupport (dilateKernel r k ⋆[lsmul ℝ ℝ, μ] u) ⊆ L := by
  have hs : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ p ∈ tsupport k ×ˢ K, r • p.1 + p.2 ∈ L := by
    refine (hkc.isCompact.prod hK).eventually_forall_of_forall_eventually fun p hp ↦ ?_
    have ht : Continuous (fun q : ℝ × E × E ↦ q.1 • q.2.1 + q.2.2) := by fun_prop
    exact (ht.continuousAt (x := (0, p))).eventually_mem (by
      simpa only [zero_smul, zero_add] using mem_interior_iff_mem_nhds.mp (hKL hp.2))
  filter_upwards [self_mem_nhdsWithin, hs.filter_mono nhdsWithin_le_nhds] with r hr h
  change 0 < r at hr
  refine ⟨hr, fun u hu ↦ closure_minimal ?_ hL.isClosed⟩
  intro x hx
  obtain ⟨z, hz, y, hy, rfl⟩ :=
    Set.mem_add.mp (support_convolution_subset (lsmul ℝ ℝ) hx)
  have hz' : r⁻¹ • z ∈ tsupport k :=
    subset_tsupport k (right_ne_zero_of_mul (show dilateKernel r k z ≠ 0 from hz))
  have ht := h (r⁻¹ • z, y) ⟨hz', hu hy⟩
  simpa only [smul_inv_smul₀ hr.ne'] using ht

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private theorem testRow_eq {v : D → E} {A A' : I → D → E → ℂ} {B B' u : I → E → ℂ}
    {φ ψ : E → ℝ} (hu : ∀ i, Function.support (u i) ⊆ K)
    (hA : ∀ i d x, x ∈ K → A' i d =ᶠ[𝓝 x] A i d)
    (hB : ∀ i x, x ∈ K → B' i x = B i x)
    (hφ : ∀ x ∈ K, ψ =ᶠ[𝓝 x] φ) :
    testRow μ v A' B' u ψ = testRow μ v A B u φ := by
  refine Finset.sum_congr rfl fun i _ ↦ congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun d _ ↦ integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ K
    · have heq := ((hφ x hx).smul (hA i d x hx)).fderiv_eq (𝕜 := ℝ)
      simp only [heq]
    · have h0 := Function.notMem_support.mp (mt (@hu i x) hx)
      simp only [h0, mul_zero]
  · refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ K
    · simp only [(hφ x hx).eq_of_nhds, hB i x hx]
    · have h0 := Function.notMem_support.mp (mt (@hu i x) hx)
      simp only [h0, mul_zero, smul_zero]

omit [FiniteDimensional ℝ E] [BorelSpace E] [MeasurableSpace E] in
private theorem row_eq {v : D → E} {A A' : I → D → E → ℂ} {B B' u : I → E → ℂ}
    (hu : ∀ i, tsupport (u i) ⊆ K)
    (hA : ∀ i d x, x ∈ K → A' i d x = A i d x)
    (hB : ∀ i x, x ∈ K → B' i x = B i x) :
    row v A' B' u = row v A B u := by
  ext1 x
  by_cases hx : x ∈ K
  · simp only [row, fun i d ↦ hA i d x hx, fun i ↦ hB i x hx]
  · have h0 (i : I) : x ∉ tsupport (u i) := mt (@hu i x) hx
    simp only [row, fun i ↦ fderiv_of_notMem_tsupport ℝ (h0 i),
      fun i ↦ image_eq_zero_of_notMem_tsupport (h0 i), zero_apply, mul_zero]

/-- **Friedrichs' graph approximation theorem for first-order systems.** Suppose the
distributional action on a compactly supported input is represented by an `Lᵖ` function.
Then one sequence of smooth compactly supported inputs approximates both the input
and its image in finite `Lᵖ`. The weak identity uses real tests and bilinear pairing,
and the coefficients need regularity only on the prescribed open neighborhood. -/
theorem exists_smooth_graph_approximation
    (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (v : D → E) {A : J → I → D → E → ℂ} {B : J → I → E → ℂ}
    (hA : ∀ j i d, ContDiffOn ℝ 1 (A j i d) U) (hB : ∀ j i, ContinuousOn (B j i) U)
    {u : I → E → ℂ} {g : J → E → ℂ} (hu : ∀ i, MemLp (u i) p μ)
    (hg : ∀ j, MemLp (g j) p μ) (huK : ∀ i, Function.support (u i) ⊆ K)
    (hw : ∀ j (φ : E → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ y, φ y • g j y ∂μ = ∑ i, ((∑ d,
        ∫ y, -(fderiv ℝ (fun t ↦ φ t • A j i d t) y (v d)) * u i y ∂μ) +
        ∫ y, φ y • (B j i y * u i y) ∂μ)) :
    ∃ (L : Set E) (w : ℕ → I → E → ℂ), IsCompact L ∧ L ⊆ U ∧
      (∀ n i, ContDiff ℝ ∞ (w n i) ∧ HasCompactSupport (w n i) ∧ tsupport (w n i) ⊆ L) ∧
      (∀ i, Tendsto (fun n ↦ eLpNorm (w n i - u i) p μ) atTop (𝓝 0)) ∧
      ∀ j, Tendsto (fun n ↦ eLpNorm ((fun x ↦ ∑ i, ((∑ d,
        A j i d x * fderiv ℝ (w n i) x (v d)) + B j i x * w n i x)) - g j) p μ)
          atTop (𝓝 0) := by
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  have hKL' : K ⊆ L := hKL.trans interior_subset
  let ρ : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let k := ρ.normed μ
  have hk : ContDiff ℝ ∞ k := ρ.contDiff_normed
  have hkc : HasCompactSupport k := ρ.hasCompactSupport_normed
  have hk1 : ∫ z, k z ∂μ = 1 := ρ.integral_normed
  obtain ⟨r, hr, hrad⟩ := exists_seq_forall_of_frequently
    (eventually_tsupport (μ := μ) hK hL hKL hkc).frequently
  let w := fun n i ↦ dilateKernel (r n) k ⋆[lsmul ℝ ℝ, μ] u i
  have hws (n : ℕ) (i : I) : tsupport (w n i) ⊆ L := (hrad n).2 _ (huK i)
  refine ⟨L, w, hL, hLU, ?_, ?_, ?_⟩
  · intro n i
    refine ⟨?_, hL.of_isClosed_subset (isClosed_tsupport _) (hws n i), hws n i⟩
    exact (hasCompactSupport_dilateKernel hkc (hrad n).1.ne').contDiff_convolution_left
      (lsmul ℝ ℝ) (contDiff_dilateKernel hk _) ((hu i).locallyIntegrable hp)
  · intro i
    exact (tendsto_eLpNorm_dilateKernel_convolution_sub hp hp' (hu i)
      (hk.of_le (by simp)) hkc hk1).comp hr
  intro j
  choose A' hA' hAc _ _ hAe using fun i d ↦
    (hA j i d).exists_contDiff_eventuallyEq_on_isCompact hL hU hLU
  choose B' hB' hBc _ _ hBe using fun i ↦
    (contDiffOn_zero.mpr (hB j i) : ContDiffOn ℝ 0 (B j i) U)
      |>.exists_contDiff_eventuallyEq_on_isCompact hL hU hLU
  have hBtop (i : I) : MemLp (B' i) ⊤ μ := (hB' i).continuous.memLp_of_hasCompactSupport (hBc i)
  have hw' (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
      ∫ y, φ y • g j y ∂μ = testRow μ v A' B' u φ := by
    rw [testRow_eq (A := A j) (B := B j) (φ := φ) huK
      (fun i d x hx ↦ hAe i d x (hKL' hx))
      (fun i x hx ↦ (hBe i x (hKL' hx)).eq_of_nhds) (fun _ _ ↦ EventuallyEq.rfl)]
    exact hw j φ hφ hφc
  have ht := tendsto_graph hp hp' hA' hAc hBtop hu (hg j) hw' hk hkc hk1
  refine (ht.comp hr).congr fun n ↦ ?_
  change eLpNorm (row v A' B' (w n) - g j) p μ = _
  rw [row_eq (A := A j) (B := B j) (hws n)
    (fun i d x hx ↦ (hAe i d x hx).eq_of_nhds) (fun i x hx ↦ (hBe i x hx).eq_of_nhds)]
  rfl

/-- The local version of graph approximation. If both input and image are supported
in the compact set, it suffices to test the weak equation inside the open set. -/
theorem exists_smooth_graph_approximation_of_local
    (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (v : D → E) {A : J → I → D → E → ℂ} {B : J → I → E → ℂ}
    (hA : ∀ j i d, ContDiffOn ℝ 1 (A j i d) U) (hB : ∀ j i, ContinuousOn (B j i) U)
    {u : I → E → ℂ} {g : J → E → ℂ} (hu : ∀ i, MemLp (u i) p μ)
    (hg : ∀ j, MemLp (g j) p μ) (huK : ∀ i, Function.support (u i) ⊆ K)
    (hgK : ∀ j, Function.support (g j) ⊆ K)
    (hw : ∀ j (φ : E → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ y, φ y • g j y ∂μ = ∑ i, ((∑ d,
        ∫ y, -(fderiv ℝ (fun t ↦ φ t • A j i d t) y (v d)) * u i y ∂μ) +
        ∫ y, φ y • (B j i y * u i y) ∂μ)) :
    ∃ (L : Set E) (w : ℕ → I → E → ℂ), IsCompact L ∧ L ⊆ U ∧
      (∀ n i, ContDiff ℝ ∞ (w n i) ∧ HasCompactSupport (w n i) ∧ tsupport (w n i) ⊆ L) ∧
      (∀ i, Tendsto (fun n ↦ eLpNorm (w n i - u i) p μ) atTop (𝓝 0)) ∧
      ∀ j, Tendsto (fun n ↦ eLpNorm ((fun x ↦ ∑ i, ((∑ d,
        A j i d x * fderiv ℝ (w n i) x (v d)) + B j i x * w n i x)) - g j) p μ)
          atTop (𝓝 0) := by
  obtain ⟨χ, hχ, _, hχ1, hχc, hχU⟩ := hK.exists_contDiff_cutoff_eventuallyEq_one hU hKU
  apply exists_smooth_graph_approximation hp hp' hK hU hKU v hA hB hu hg huK
  intro j φ hφ _
  let ψ : E → ℝ := fun y ↦ χ y * φ y
  have hψ (x : E) (hx : x ∈ K) : ψ =ᶠ[𝓝 x] φ := by
    filter_upwards [hχ1 x hx] with y hy
    simp only [ψ, hy, one_mul]
  have hs : tsupport ψ ⊆ U := tsupport_mul_subset_left.trans hχU
  calc
    _ = ∫ y, ψ y • g j y ∂μ := by
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ K
      · simp only [(hψ y hy).eq_of_nhds]
      · have h0 := Function.notMem_support.mp (mt (@hgK j y) hy)
        simp only [h0, smul_zero]
    _ = testRow μ v (A j) (B j) u ψ := hw j ψ (hχ.mul hφ) hχc.mul_right hs
    _ = _ := testRow_eq (v := v) (A := A j) (B := B j) huK (fun _ _ _ _ ↦ EventuallyEq.rfl)
      (fun _ _ _ ↦ rfl) hψ

end DiracSmoothing
