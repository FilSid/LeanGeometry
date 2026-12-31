module

public import LeanGeometry.Bridges.Kahler.WeightedStokes
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import LeanGeometry.Analysis.IntegralBound
import LeanGeometry.Bridges.Kahler.WeightedCompact
import LeanGeometry.Geometry.Kahler.DriftContinuity
import LeanGeometry.Geometry.Kahler.GlobalPotential
import LeanGeometry.Geometry.Kahler.GradientComposition
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Local energy on the regular locus from singular cutoffs

First part of Xu–Zhang, Lemma 4.2. Testing the smooth weighted equation
with γ² v gives a Caccioppoli bound for arbitrary smooth v. The product
cutoffs γ = η χⱼ have uniformly bounded energy even when the outer η
has noncompact support on the regular locus. Fatou then gives finite
energy on the region where η = 1. The last theorem starts with local
cutoffs on a neighborhood of a compact subset in the ambient space.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter MeasureTheory Set
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
  {w : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯

namespace IsPositiveForm

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

private theorem caccioppoli_pointwise {a v d p u b C : ℝ}
    (hu : 0 ≤ u) (hb : 0 ≤ b) (hp : p ^ 2 ≤ b * u)
    (h : a ≠ 0 → |v| ≤ C ∧ |d| ≤ C) :
    a ^ 2 * u ≤ 2 * (a * a * v * d + (a * a * u + v * (a * p + a * p))) +
      4 * C ^ 2 * (a ^ 2 + b) := by
  by_cases ha : a = 0
  · subst a
    simpa using mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg C)) hb
  obtain ⟨hv,hd⟩ := h ha
  have hD : -(C ^ 2) ≤ v * d := by
    apply neg_le_of_abs_le
    rw [abs_mul, sq]
    exact mul_le_mul hv hd (abs_nonneg _) ((abs_nonneg _).trans hv)
  have hP : (a * v * p) ^ 2 ≤ a ^ 2 * u * (C ^ 2 * b) := by
    rw [mul_pow, mul_pow, mul_assoc]
    have hv' := sq_le_sq.mpr (hv.trans (le_abs_self C))
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hv' hp (sq_nonneg _) (sq_nonneg _))
      (sq_nonneg a)).trans_eq (by ring)
  have hE : |4 * (a * v * p)| ≤ a ^ 2 * u + 4 * (C ^ 2 * b) := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs]
    nlinarith only [hP, sq_nonneg (a ^ 2 * u - 4 * (C ^ 2 * b))]
  nlinarith only [(abs_le.mp hE).1, mul_le_mul_of_nonneg_left hD (sq_nonneg a),
    mul_nonneg (sq_nonneg a) (sq_nonneg C)]

private theorem integrable_sq_mul_gradientSq (hw : IsPositiveForm w)
    (f v γ : FunR) [IsFiniteMeasureOnCompacts (hw.weightedVolume f)] (hγ : HasCompactSupport γ) :
    Integrable (fun x ↦ γ x ^ 2 * hw.gradientSq v x) (hw.weightedVolume f) := by
  apply ((γ.contMDiff.continuous.pow 2).mul
    (hw.gradientSq_continuous v)).integrable_of_hasCompactSupport
  exact hγ.mono fun x hx hzero ↦ hx (by simp [hzero])

private theorem integrable_sq_add_gradientSq (hw : IsPositiveForm w)
    (f γ : FunR) [IsFiniteMeasureOnCompacts (hw.weightedVolume f)] (hγ : HasCompactSupport γ) :
    Integrable (fun x ↦ γ x ^ 2 + hw.gradientSq γ x) (hw.weightedVolume f) :=
  ((γ.contMDiff.continuous.pow 2).integrable_of_hasCompactSupport
    (hγ.mono fun x hx he ↦ hx (by simp [he]))).add
    ((hw.gradientSq_continuous γ).integrable_of_hasCompactSupport
      (hw.gradientSq_hasCompactSupport γ hγ))

/-- The Caccioppoli estimate for γ² v. Bounds on v and its drift are needed
only where γ is nonzero. No global volume or energy bound is assumed. -/
theorem integral_sq_mul_gradientSq_le_of_drift (hw : IsPositiveForm w)
    (f v γ : FunR) (hγ : HasCompactSupport γ)
    {C : ℝ} (hv : ∀ x, γ x ≠ 0 → |v x| ≤ C ∧ |hw.driftLaplacian f v x| ≤ C) :
    (∫ x, γ x ^ 2 * hw.gradientSq v x ∂(hw.weightedVolume f)) ≤
      4 * C ^ 2 * ∫ x, γ x ^ 2 + hw.gradientSq γ x ∂(hw.weightedVolume f) := by
  let μ := hw.weightedVolume f
  let : IsFiniteMeasureOnCompacts μ := hw.weightedVolume_isFiniteMeasureOnCompacts f
  let T : FunR := γ * γ * v
  have hT : HasCompactSupport T := hγ.mono fun x hx hz ↦
    hx (by change γ x * γ x * v x = 0; rw [hz, zero_mul, zero_mul])
  have hi := hw.integrable_drift_test (μ := μ) f v T hT
  have hz := hw.integral_driftLaplacian f v T hT
  have hA := hw.integrable_sq_add_gradientSq f γ hγ
  refine (integral_mono (hw.integrable_sq_mul_gradientSq f v γ hγ)
    ((hi.const_mul 2).add (hA.const_mul (4 * C ^ 2))) ?_).trans_eq ?_
  · intro x
    simp only [Pi.add_apply, T, hw.gradientPair_mul_left, hw.gradientPair_self,
      ContMDiffMap.coe_mul, Pi.mul_apply]
    exact caccioppoli_pointwise (hw.gradientSq_nonneg v x) (hw.gradientSq_nonneg γ x)
      (hw.gradientPair_sq_le γ v x) (hv x)
  · rw [integral_add' (hi.const_mul 2) (hA.const_mul (4 * C ^ 2)), integral_const_mul,
      integral_const_mul, hz, mul_zero, zero_add]

private theorem product_energy_le {a c p u b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1)
    (hu : 0 ≤ u) (hb : 0 ≤ b) (hp : p ^ 2 ≤ u * b) :
    (a * c) ^ 2 + (a * (a * b + c * p) + c * (a * p + c * u)) ≤
      1 + 2 * (u + b) := by
  have h : (a * c) ^ 2 ≤ 1 := pow_le_one₀ (mul_nonneg ha.1 hc.1)
    ((mul_le_of_le_one_right ha.1 hc.2).trans ha.2)
  have hP : (a * c * p) ^ 2 ≤ u * b := by
    rw [mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg _) h).trans hp
  have he : 2 * (a * c * p) ≤ u + b := by
    apply le_of_sq_le_sq _ (add_nonneg hu hb)
    nlinarith only [hP, sq_nonneg (u - b)]
  nlinarith only [h, he, mul_le_of_le_one_left hb (pow_le_one₀ ha.1 ha.2 (n := 2)),
    mul_le_of_le_one_left hu (pow_le_one₀ hc.1 hc.2 (n := 2))]

omit [T2Space X] [SigmaCompactSpace X] in
private theorem sq_add_gradientSq_mul_le (hw : IsPositiveForm w)
    (η χ : FunR) {L : Set X} (hs : tsupport η ⊆ L)
    (hη : ∀ x ∈ L, η x ∈ Icc (0 : ℝ) 1) (hχ : ∀ x ∈ L, χ x ∈ Icc (0 : ℝ) 1) (x : X) :
    (η * χ) x ^ 2 + hw.gradientSq (η * χ) x ≤
      1 + 2 * (hw.gradientSq η x + L.indicator (hw.gradientSq χ) x) := by
  by_cases hx : x ∈ L
  · rw [indicator_of_mem hx, ← hw.gradientPair_self, hw.gradientPair_mul_left,
      hw.gradientPair_comm χ (η * χ), hw.gradientPair_comm η (η * χ), hw.gradientPair_mul_left,
      hw.gradientPair_mul_left, hw.gradientPair_self, hw.gradientPair_self,
      hw.gradientPair_comm χ η]
    exact product_energy_le (hη x hx) (hχ x hx) (hw.gradientSq_nonneg η x)
      (hw.gradientSq_nonneg χ x) (hw.gradientPair_sq_le η χ x)
  · have hz : ⇑(η * χ) =ᶠ[𝓝 x] (fun _ : ℝ ↦ (0 : ℝ)) ∘ η := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (mt (@hs x) hx)] with y hy
      change η y * χ y = 0
      rw [show η y = 0 from hy, zero_mul]
    rw [indicator_of_notMem hx, ← hw.gradientPair_self,
      hw.gradientPair_comp_left η (η * χ) (η * χ) hz (hasDerivAt_const _ _),
      show (η * χ) x = 0 from hz.eq_of_nhds, zero_mul, zero_pow (by decide), add_zero, add_zero]
    exact add_nonneg zero_le_one (mul_nonneg zero_le_two (hw.gradientSq_nonneg η x))

/-- Local energy from the outer and singular cutoffs of Xu–Zhang, Lemma 4.2.
K and L are traces on the regular locus. L contains the closed support of η.
Only the restrictions to L of the smooth representatives χⱼ and their
energies enter the bound. Compactness is required only of the products η χⱼ. -/
theorem integrableOn_gradientSq_of_singular_cutoffs (hw : IsPositiveForm w)
    (f v η : FunR) (χ : ℕ → FunR) (hm : IsFiniteMeasure (hw.weightedVolume f))
    {K L : Set X} (hK : @MeasurableSet X (borel X) K) (hL : @MeasurableSet X (borel X) L)
    (hs : tsupport η ⊆ L) (hη : ∀ x ∈ L, η x ∈ Icc (0 : ℝ) 1) (hηK : ∀ x ∈ K, η x = 1)
    (hW : Integrable (hw.gradientSq η) (hw.weightedVolume f))
    (hc : ∀ j, HasCompactSupport (η * χ j : FunR))
    (hχ : ∀ j x, x ∈ L → χ j x ∈ Icc (0 : ℝ) 1)
    (hl : ∀ x ∈ K, Tendsto (fun j ↦ χ j x) atTop (𝓝 1))
    (hB : ∀ j, IntegrableOn (hw.gradientSq (χ j)) L (hw.weightedVolume f))
    (h0 : Tendsto (fun j ↦ ∫ x in L, hw.gradientSq (χ j) x ∂(hw.weightedVolume f))
      atTop (𝓝 0))
    {C : ℝ} (hv : ∀ x ∈ L, |v x| ≤ C ∧ |hw.driftLaplacian f v x| ≤ C) :
    IntegrableOn (hw.gradientSq v) K (hw.weightedVolume f) := by
  let μ := hw.weightedVolume f
  let : IsFiniteMeasure μ := hm
  let γ (j : ℕ) : FunR := η * χ j
  let S (j : ℕ) (x : X) := γ j x ^ 2 * hw.gradientSq v x
  have hi (j : ℕ) : Integrable (S j) μ := hw.integrable_sq_mul_gradientSq f v (γ j) (hc j)
  have hn (j : ℕ) (x : X) : 0 ≤ S j x :=
    mul_nonneg (sq_nonneg _) (hw.gradientSq_nonneg v x)
  obtain ⟨M,hM⟩ := h0.bddAbove_range
  let D := (∫ _ : X, (1 : ℝ) ∂μ) + 2 * ((∫ x, hw.gradientSq η x ∂μ) + M)
  have hd (j : ℕ) : (∫ x, γ j x ^ 2 + hw.gradientSq (γ j) x ∂μ) ≤ D := by
    have hI := (integrable_indicator_iff hL).mpr (hB j)
    have hsum := hW.add hI
    have h1 : Integrable (fun _ : X ↦ (1 : ℝ)) μ := integrable_const _
    refine (integral_mono (hw.integrable_sq_add_gradientSq f (γ j) (hc j))
      (h1.add (hsum.const_mul 2)) (hw.sq_add_gradientSq_mul_le η (χ j) hs hη (hχ j))).trans ?_
    rw [integral_add' h1 (hsum.const_mul 2), integral_const_mul, integral_add' hW hI,
      integral_indicator hL]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (hM (mem_range_self j))) zero_le_two)
  refine (integrable_of_tendsto_of_integral_le (μ := μ.restrict K) (f := S)
    (u := hw.gradientSq v) (C := 4 * C ^ 2 * D) (fun j ↦ (hi j).restrict)
    (integrable_const (0 : ℝ)) (fun j ↦ Eventually.of_forall (hn j)) ?_ ?_).1
  · intro j
    refine (setIntegral_le_integral (hi j) (Eventually.of_forall (hn j))).trans
      ((hw.integral_sq_mul_gradientSq_le_of_drift f v (γ j) (hc j) (C := C) ?_).trans
        (mul_le_mul_of_nonneg_left (hd j) (by positivity)))
    intro x hx
    exact hv x (hs (subset_tsupport _ (show η x ≠ 0 from left_ne_zero_of_mul hx)))
  · filter_upwards [ae_restrict_mem hK] with x hx
    change Tendsto (fun j ↦ (η x * χ j x) ^ 2 * hw.gradientSq v x) atTop _
    simpa only [hηK x hx, one_mul, one_pow] using
      (((hl x hx).const_mul (η x)).pow 2).mul_const (hw.gradientSq v x)

end IsPositiveForm

variable {Y : Type*} [TopologicalSpace Y] {ι : X → Y} {K L : Set Y} {U : Set X}

/-- A local cutoff that vanishes near each singular point of L has a
compactly supported smooth representative with the same germ along the
whole regular trace of L. The trace itself need not be compact. -/
theorem exists_compact_smooth_representative_of_vanishing
    (hι : Topology.IsInducing ι) (hL : IsCompact L) (hU : IsOpen U) (hLU : ι ⁻¹' L ⊆ U)
    (χ : X → ℝ) (hd : ContMDiffOn 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ) ∞ χ U)
    (hz : ∀ y ∈ L, y ∉ range ι → ∀ᶠ z in 𝓝 y, ∀ x, ι x = z → χ x = 0) :
    ∃ γ : FunR, HasCompactSupport γ ∧ ∀ x ∈ ι ⁻¹' L, ⇑γ =ᶠ[𝓝 x] χ := by
  let D := {y : Y | ∀ x, ι x = y → χ x = 0}
  have hr : L \ interior D ⊆ range ι := by
    intro y hy
    by_contra h
    exact hy.2 (mem_interior_iff_mem_nhds.mpr (hz y hy.1 h))
  let P := ι ⁻¹' (L \ interior D)
  have hP : IsCompact P := (hι.isCompact_preimage_iff hr).mpr (hL.diff isOpen_interior)
  have hPU : P ⊆ U := fun _ hx ↦ hLU hx.1
  let : IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ X := real_smooth_manifold
  have := ChartedSpace.locallyCompactSpace (Fin n → ℂ) X
  obtain ⟨B,hB,hPB,hBU⟩ := exists_compact_between hP hU hPU
  obtain ⟨A,hA,hBA,hAU⟩ := exists_compact_between hB hU hBU
  obtain ⟨ρ,hzero,hone,_⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, Fin n → ℂ)
    (n := ⊤) isOpen_interior.isClosed_compl hB.isClosed
    (show Disjoint (interior A)ᶜ B from disjoint_compl_left.mono_right hBA)
  let g (x : X) := ρ x * χ x
  have hg0 (x : X) (hx : x ∉ A) : g x = 0 :=
    mul_eq_zero_of_left (show ρ x = 0 from hzero (fun h ↦ hx (interior_subset h))) _
  have hg : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ) ∞ g := by
    intro x
    by_cases hx : x ∈ A
    · exact (ρ.contMDiff x).mul (hd.contMDiffAt (hU.mem_nhds (hAU hx)))
    apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hA.isClosed.isOpen_compl.eventually_mem hx] with y hy using hg0 y hy
  refine ⟨⟨g,hg⟩,HasCompactSupport.intro' hA hA.isClosed hg0,fun x hx ↦ ?_⟩
  change g =ᶠ[𝓝 x] χ
  by_cases h : ι x ∈ interior D
  · filter_upwards [hι.continuous.continuousAt.tendsto.eventually
      (isOpen_interior.eventually_mem h)] with y hy
    unfold g
    rw [show χ y = 0 from interior_subset hy y rfl, mul_zero]
  filter_upwards [isOpen_interior.mem_nhds (hPB (show x ∈ P from ⟨hx,h⟩))] with y hy
  unfold g
  rw [show ρ y = 1 from hone (interior_subset hy), one_mul]

/-- The local-energy conclusion for an ambient compact K, using precisely
local bounds on the regular values near each point of the larger compact L.
Vanishing energy on L is expressed using smooth representatives of χⱼ.
The preceding lemma constructs such representatives from the local cutoffs. -/
theorem IsPositiveForm.integrableOn_gradientSq_of_locally_bounded_drift [T2Space Y]
    (hw : IsPositiveForm w) (f v η : FunR) (hm : IsFiniteMeasure (hw.weightedVolume f))
    (hι : Topology.IsInducing ι) (hK : IsCompact K) (hL : IsCompact L)
    (hs : tsupport η ⊆ ι ⁻¹' L) (hη : ∀ x, η x ∈ Icc (0 : ℝ) 1)
    (hηK : ∀ x ∈ ι ⁻¹' K, η x = 1)
    (hW : Integrable (hw.gradientSq η) (hw.weightedVolume f))
    (hv : ∀ y ∈ L, ∃ C, ∀ᶠ z in 𝓝 y, ∀ x, ι x = z →
      |v x| ≤ C ∧ |hw.driftLaplacian f v x| ≤ C)
    (hU : IsOpen U) (hLU : ι ⁻¹' L ⊆ U) (χ : ℕ → X → ℝ)
    (hd : ∀ j, ContMDiffOn 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ) ∞ (χ j) U)
    (hz : ∀ j y, y ∈ L → y ∉ range ι → ∀ᶠ z in 𝓝 y, ∀ x, ι x = z → χ j x = 0)
    (hχ : ∀ j x, x ∈ U → χ j x ∈ Icc (0 : ℝ) 1)
    (hl : TendstoLocallyUniformlyOn χ (fun _ ↦ 1) atTop U)
    (h0 : ∀ γ : ℕ → FunR, (∀ j x, x ∈ ι ⁻¹' L → ⇑(γ j) =ᶠ[𝓝 x] χ j) →
      Tendsto (fun j ↦ ∫ x in ι ⁻¹' L, hw.gradientSq (γ j) x ∂(hw.weightedVolume f))
        atTop (𝓝 0)) :
    IntegrableOn (hw.gradientSq v) (ι ⁻¹' K) (hw.weightedVolume f) := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let : IsFiniteMeasure (hw.weightedVolume f) := hm
  have hb : ∀ᶠ p in (atTop : Filter ℝ) ×ˢ 𝓝ˢ L, ∀ x, ι x = p.2 →
      |v x| ≤ p.1 ∧ |hw.driftLaplacian f v x| ≤ p.1 := by
    apply hL.mem_prod_nhdsSet_of_forall
    intro y hy
    obtain ⟨C,hC⟩ := hv y hy
    filter_upwards [tendsto_fst.eventually (eventually_ge_atTop C), tendsto_snd.eventually hC]
      with p hp hq
    exact fun x hx ↦ ⟨(hq x hx).1.trans hp, (hq x hx).2.trans hp⟩
  obtain ⟨C,hC⟩ := hb.curry.exists
  choose γ hc he using fun j ↦
    exists_compact_smooth_representative_of_vanishing hι hL hU hLU (χ j) (hd j) (hz j)
  refine hw.integrableOn_gradientSq_of_singular_cutoffs f v η γ hm
    (hK.isClosed.preimage hι.continuous).measurableSet
    (hL.isClosed.preimage hι.continuous).measurableSet hs (fun x _ ↦ hη x) hηK hW
    (fun j ↦ (hc j).mul_left) ?_ ?_ ?_ (h0 γ he) (C := C)
    (fun x hx ↦ hC.self_of_nhdsSet _ hx x rfl)
  · intro j x hx
    rw [(he j x hx).eq_of_nhds]
    exact hχ j x (hLU hx)
  · intro x hx
    have hxl : x ∈ ι ⁻¹' L :=
      hs (subset_tsupport η (show η x ≠ 0 by rw [hηK x hx]; exact one_ne_zero))
    exact (hl.tendsto_at (hLU hxl)).congr' (Eventually.of_forall fun j ↦
      (he j x hxl).eq_of_nhds.symm)
  · intro j
    exact ((hw.gradientSq_continuous (γ j)).integrable_of_hasCompactSupport
      (hw.gradientSq_hasCompactSupport (γ j) (hc j))).integrableOn

end LeanGeometry.Kahler
