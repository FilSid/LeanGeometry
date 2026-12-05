module

public import LeanGeometry.Ilmanen1995.MaterialPartitionIntegration
public import LeanGeometry.Ilmanen1995.RegularProductCharts
public import LeanGeometry.Huisken1990.MaterialGradient
import Mathlib.Tactic.FinCases

/-! # Cancellation of material partition fluxes -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped BigOperators ContDiff InnerProductSpace Topology
open Huisken1990 (chartGradient dualTangent surfaceDensity)

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {E X M κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The gradients of a finite collection sum to zero wherever their sum is
locally constant. The formula applies to any finite tangent frame. -/
public theorem sum_chartGradient_eq_zero_of_eventually_sum_eq_const
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype κ]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (F : X → E) (e : ι → X)
    (χ : κ → X → ℝ) {x : X} {c : ℝ}
    (hχ : ∀ i, DifferentiableAt ℝ (χ i) x)
    (hSum : (fun y ↦ ∑ i, χ i y) =ᶠ[𝓝 x] fun _ ↦ c) :
    (∑ i, chartGradient F e (χ i) x) = 0 := by
  have hD : (∑ i, fderiv ℝ (χ i) x) = 0 := by
    rw [← fderiv_fun_sum (fun i (_ : i ∈ Finset.univ) ↦ hχ i),
      hSum.fderiv_eq (𝕜 := ℝ), fderiv_const_apply]
  unfold chartGradient
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [← Finset.sum_smul]
  have hj : (∑ i, fderiv ℝ (χ i) x (e j)) = 0 := by
    simpa only [sum_apply, zero_apply] using
      DFunLike.congr_fun hD (e j)
  rw [hj, zero_smul]

/-- The ambient tangent gradient computed in two overlapping material plane
charts coincides even when the charts use different total extensions. -/
public theorem chartGradient_eq_of_material_chart_overlap [TopologicalSpace M]
    (a b : OpenPartialHomeomorph M Plane) {p q : Plane → M}
    (hp : EqOn p a.symm a.target) (hq : EqOn q b.symm b.target)
    (hab : ContDiffOn ℝ 1 (a.symm.trans b) (a.symm.trans b).source)
    (hba : ContDiffOn ℝ 1 (b.symm.trans a) (b.symm.trans a).source)
    {F : M → E} {f : M → ℝ} {x : M} (hx : x ∈ a.source ∩ b.source)
    (hF : DifferentiableAt ℝ (F ∘ q) (b x)) (hf : DifferentiableAt ℝ (f ∘ q) (b x))
    (hImm : Injective (fderiv ℝ (F ∘ q) (b x))) :
    chartGradient (F ∘ p) frame (f ∘ p) (a x) =
      chartGradient (F ∘ q) frame (f ∘ q) (b x) := by
  let φ := a.symm.trans b
  have hax : a x ∈ φ.source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨a.map_source hx.1, by simpa only [mem_preimage, a.left_inv hx.1] using hx.2⟩
  have hφx : φ (a x) = b x := by
    rw [OpenPartialHomeomorph.trans_apply, a.left_inv hx.1]
  have hφ : DifferentiableAt ℝ φ (a x) :=
    (hab.differentiableOn one_ne_zero).differentiableAt (φ.open_source.mem_nhds hax)
  have hφInv : DifferentiableAt ℝ φ.symm (φ (a x)) := by
    rw [show φ.symm = b.symm.trans a from (a.symm.trans_symm_eq_symm_trans_symm b)]
    exact (hba.differentiableOn one_ne_zero).differentiableAt
      (φ.open_target.mem_nhds (φ.map_source hax))
  have hφBi : Bijective (fderiv ℝ φ (a x)) :=
    bijective_fderiv_symm_of_differentiableAt φ.symm hax hφInv hφ
  have hEq : p =ᶠ[𝓝 (a x)] q ∘ φ :=
    (φ.open_source.eventually_mem hax).mono fun z hz ↦ by
      have ht : z ∈ a.target := hz.1
      have hs : a.symm z ∈ b.source := hz.2
      change p z = q (b (a.symm z))
      rw [hp ht, hq (b.map_source hs), b.left_inv hs]
  have hEqF : F ∘ p =ᶠ[𝓝 (a x)] (F ∘ q) ∘ φ := hEq.mono fun _ hz ↦ congrArg F hz
  have hEqf : f ∘ p =ᶠ[𝓝 (a x)] (f ∘ q) ∘ φ := hEq.mono fun _ hz ↦ congrArg f hz
  have hGrad : chartGradient (F ∘ p) frame (f ∘ p) (a x) =
      chartGradient ((F ∘ q) ∘ φ) frame ((f ∘ q) ∘ φ) (a x) := by
    unfold chartGradient
    rw [hEqF.fderiv_eq (𝕜 := ℝ), hEqf.fderiv_eq (𝕜 := ℝ)]
  have hBasis : frame = (⇑(Module.Basis.finTwoProd ℝ)) := by
    funext i
    fin_cases i <;> simp
  rw [hGrad, hBasis]
  refine (Huisken1990.chartGradient_comp_basis (Module.Basis.finTwoProd ℝ)
    (Module.Basis.finTwoProd ℝ) hφ ?_ ?_ ?_ hφBi).trans ?_
  · rwa [hφx]
  · rwa [hφx]
  · rwa [hφx]
  · rw [hφx]

/-- A partition weight contributes its chart gradient paired with the ambient
flux, extended by zero outside the chart's material source. -/
@[expose] public noncomputable def materialPartitionFlux [TopologicalSpace M]
    (a : OpenPartialHomeomorph M Plane) (p : Plane → M)
    (F Y : M → E) (χ : M → ℝ) : M → ℝ :=
  a.source.indicator (fun x ↦ ⟪chartGradient (F ∘ p) frame (χ ∘ p) (a x), Y x⟫_ℝ)

/-- The flux of a material partition cancels at each point. On overlaps every
gradient is transported to one chart; weights supported away from that point
have zero derivative there. -/
public theorem sum_materialPartitionFlux_eq_zero [TopologicalSpace M] [Fintype κ]
    (a : ℕ → OpenPartialHomeomorph M Plane) (p : ℕ → Plane → M)
    (hInv : ∀ k, EqOn (p k) (a k).symm (a k).target)
    (ha : ∀ k l, ContDiffOn ℝ 1 ((a k).symm.trans (a l)) ((a k).symm.trans (a l)).source)
    (F Y : M → E) (j : κ → ℕ) (χ : κ → M → ℝ)
    (hF : ∀ k, DifferentiableOn ℝ (F ∘ p k) (a k).target)
    (hImm : ∀ k z, z ∈ (a k).target → Injective (fderiv ℝ (F ∘ p k) z))
    (hχ : ∀ i k, DifferentiableOn ℝ (χ i ∘ p k) (a k).target)
    (hSupp : ∀ i, tsupport (χ i) ⊆ (a (j i)).source)
    (hCover : support Y ⊆ ⋃ k, (a k).source)
    (hOne : ∀ x ∈ support Y, (fun y ↦ ∑ i, χ i y) =ᶠ[𝓝 x] fun _ ↦ 1) (x : M) :
    (∑ i, materialPartitionFlux (a (j i)) (p (j i)) F Y (χ i) x) = 0 := by
  by_cases hxY : x ∈ support Y
  · obtain ⟨k, hx⟩ := mem_iUnion.mp (hCover hxY)
    let z := a k x
    have hz : z ∈ (a k).target := (a k).map_source hx
    have hpx : p k z = x := (hInv k hz).trans ((a k).left_inv hx)
    have hpEq : p k =ᶠ[𝓝 z] (a k).symm :=
      ((a k).open_target.eventually_mem hz).mono fun _ hy ↦ hInv k hy
    have hpC : ContinuousAt (p k) z := by
      have h := ((a k).symm.continuousOn z hz).continuousAt ((a k).open_target.mem_nhds hz)
      exact h.congr hpEq.symm
    have hχAt (i : κ) : DifferentiableAt ℝ (χ i ∘ p k) z :=
      (hχ i k).differentiableAt ((a k).open_target.mem_nhds hz)
    have hFAt : DifferentiableAt ℝ (F ∘ p k) z :=
      (hF k).differentiableAt ((a k).open_target.mem_nhds hz)
    have hCrit := sum_chartGradient_eq_zero_of_eventually_sum_eq_const (F ∘ p k) frame
      (fun i ↦ χ i ∘ p k) hχAt (c := 1) (hpC.tendsto (hpx ▸ hOne x hxY))
    have hAt (i : κ) : materialPartitionFlux (a (j i)) (p (j i)) F Y (χ i) x =
        ⟪chartGradient (F ∘ p k) frame (χ i ∘ p k) z, Y x⟫_ℝ := by
      by_cases hxi : x ∈ (a (j i)).source
      · rw [materialPartitionFlux, indicator_of_mem hxi,
          chartGradient_eq_of_material_chart_overlap (a (j i)) (a k)
            (hInv (j i)) (hInv k) (ha (j i) k) (ha k (j i)) ⟨hxi, hx⟩
            hFAt (hχAt i) (hImm k z hz)]
      · have hNot : x ∉ tsupport (χ i) := fun h ↦ hxi (hSupp i h)
        have hχ₀ : ∀ᶠ y in 𝓝 x, χ i y = 0 :=
          (((isClosed_tsupport (χ i)).isOpen_compl).eventually_mem hNot).mono fun y hy ↦
            notMem_support.mp (fun hh ↦ hy (subset_tsupport (χ i) hh))
        have hDeriv : fderiv ℝ (χ i ∘ p k) z = 0 := by
          have heq : χ i ∘ p k =ᶠ[𝓝 z] fun _ ↦ 0 := hpC.tendsto (hpx ▸ hχ₀)
          rw [heq.fderiv_eq (𝕜 := ℝ), fderiv_const_apply]
        rw [materialPartitionFlux, indicator_of_notMem hxi, chartGradient, hDeriv]
        simp only [zero_apply, zero_smul, Finset.sum_const_zero, inner_zero_left]
    calc
      _ = ∑ i, ⟪chartGradient (F ∘ p k) frame (χ i ∘ p k) z, Y x⟫_ℝ :=
        Finset.sum_congr rfl fun i _ ↦ hAt i
      _ = _ := by rw [← sum_inner, hCrit, inner_zero_left]
  · have hY : Y x = 0 := notMem_support.mp hxY
    apply Finset.sum_eq_zero
    intro i _
    by_cases hxi : x ∈ (a (j i)).source
    · rw [materialPartitionFlux, indicator_of_mem hxi, hY, inner_zero_right]
    · rw [materialPartitionFlux, indicator_of_notMem hxi]

/-- Summing the real coordinate flux integrals gives zero for the actual
Gram chart measures. Pointwise cancellation takes place on the material
surface, retaining the material multiplicity. -/
public theorem sum_integral_gramArea_partitionFlux_eq_zero
    [TopologicalSpace M] [MeasurableSpace M] [Fintype κ] (μ : Measure M)
    (a : ℕ → OpenPartialHomeomorph M Plane) (p : ℕ → Plane → M)
    (hp : ∀ k, Measurable (p k)) (hInv : ∀ k, EqOn (p k) (a k).symm (a k).target)
    (ha : ∀ k l, ContDiffOn ℝ 1 ((a k).symm.trans (a l)) ((a k).symm.trans (a l)).source)
    (F Y : M → E) (j : κ → ℕ) (χ : κ → M → ℝ)
    (hF : ∀ k, ContDiffOn ℝ 1 (F ∘ p k) (a k).target)
    (hμ : ∀ k, μ.restrict (a k).source = (volume.withDensity
      (coareaAreaDensity (F ∘ p k) (a k).target)).map (p k))
    (hImm : ∀ k z, z ∈ (a k).target → Injective (fderiv ℝ (F ∘ p k) z))
    (hχ : ∀ i k, DifferentiableOn ℝ (χ i ∘ p k) (a k).target)
    (hSupp : ∀ i, tsupport (χ i) ⊆ (a (j i)).source)
    (hCover : support Y ⊆ ⋃ k, (a k).source)
    (hOne : ∀ x ∈ support Y, (fun y ↦ ∑ i, χ i y) =ᶠ[𝓝 x] fun _ ↦ 1)
    (hMeas : ∀ i, Measurable (materialPartitionFlux (a (j i)) (p (j i)) F Y (χ i))) :
    let Q (i : κ) := (a (j i)).target.indicator (fun z ↦
      ⟪chartGradient (F ∘ p (j i)) frame (χ i ∘ p (j i)) z, Y (p (j i) z)⟫_ℝ *
        surfaceDensity (F ∘ p (j i)) frame z)
    (∀ i, Integrable (Q i) volume) →
    (∑ i, ∫ z, Q i z) = 0 := by
  intro Q hInt
  let P (i : κ) := materialPartitionFlux (a (j i)) (p (j i)) F Y (χ i)
  have hP (i : κ) : support (P i) ⊆ (a (j i)).source := by
    intro x hx
    by_contra h
    exact hx (indicator_of_notMem h _)
  have hCoord (i : κ) :
      (a (j i)).target.indicator (fun z ↦ P i (p (j i) z) *
        surfaceDensity (F ∘ p (j i)) frame z) = Q i := by
    funext z
    by_cases hz : z ∈ (a (j i)).target
    · have hx : p (j i) z ∈ (a (j i)).source := by
        rw [hInv (j i) hz]
        exact (a (j i)).map_target hz
      have hc : a (j i) (p (j i) z) = z := by
        rw [hInv (j i) hz, (a (j i)).right_inv hz]
      simp only [Q, P, materialPartitionFlux, indicator_of_mem hz, indicator_of_mem hx, hc]
    · simp only [Q, indicator_of_notMem hz]
  have hEach (i : κ) : Integrable (P i) μ ∧ (∫ x, P i x ∂μ) = ∫ z, Q i z := by
    have h := integrable_and_integral_gramArea_chart (a (j i)) (p (j i)) (hp (j i))
      F (hF (j i)) (hμ (j i)) (P i) (hMeas i) (hP i)
    rw [hCoord i] at h
    exact ⟨h.1.mpr (hInt i), h.2⟩
  calc
    _ = ∑ i, ∫ x, P i x ∂μ := Finset.sum_congr rfl fun i _ ↦ (hEach i).2.symm
    _ = ∫ x, ∑ i, P i x ∂μ := (integral_finsetSum _ fun i _ ↦ (hEach i).1).symm
    _ = 0 := by
      have hSum (x : M) : (∑ i, P i x) = 0 := sum_materialPartitionFlux_eq_zero a p hInv ha
        F Y j χ (fun k ↦ (hF k).differentiableOn one_ne_zero) hImm hχ hSupp hCover hOne x
      simp only [hSum, integral_zero]

end LeanGeometry.Ilmanen1995
