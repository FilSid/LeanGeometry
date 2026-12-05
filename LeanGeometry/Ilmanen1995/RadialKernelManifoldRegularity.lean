module

public import LeanGeometry.Ilmanen1995.RadialKernelRegularity
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! # Native chart regularity in the existing material smooth structure -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Filter Function MeasureTheory Set Topology
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (S : ProperImmersedSurfaceSlice M E)

/-- A nonzero native coordinate derivative implies a nonzero derivative
in the original material manifold structure. The given inverse chart
is smooth for that structure, and its native inverse has the same germ. -/
public theorem mvfderiv_ne_zero_of_native_fderiv
    {f : M → ℝ} {x : M} (hf : MDifferentiableAt IP IR f x)
    (j : ℕ) (hx : x ∈ (S.charts j).source)
    (hReg : fderiv ℝ (f ∘ S.inverse j) (S.charts j x) ≠ 0) :
    mvfderiv IP f x ≠ 0 := by
  let a := S.charts j
  let z := a x
  have hz : z ∈ a.target := a.map_source hx
  have hAt : a.symm z = x := a.left_inv hx
  have hInv : MDifferentiableAt IP IP a.symm z :=
    ((S.chartSmooth j).contMDiffAt (a.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
  have hF : MDifferentiableAt IP IR f (a.symm z) := hAt.symm ▸ hf
  have hEq : f ∘ S.inverse j =ᶠ[𝓝 z] f ∘ a.symm :=
    (a.open_target.eventually_mem hz).mono fun w hw ↦ congrArg f (S.inverse_eq j hw)
  intro hZero
  apply hReg
  change fderiv ℝ (f ∘ S.inverse j) z = 0
  rw [hEq.fderiv_eq]
  have hD : mvfderiv IP (f ∘ a.symm) z = 0 := by
    have hZeroAt : mvfderiv IP f (a.symm z) = 0 := hAt.symm ▸ hZero
    rw [mvfderiv_comp z hF hInv,hZeroAt,ContinuousLinearMap.zero_comp]
  rw [mvfderiv_eq_fderiv] at hD
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨u,hu⟩ := (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).surjective v
  rw [← hu]
  exact DFunLike.congr_fun hD u

variable {S} {y : E}

/-- Almost every physical exterior radius meets all the actual inputs
for the regular compact cut. This includes the fixed atlas derivative
used for the score arrangement and the derivative in the original
material smooth structure used for the compact subsurface. -/
public theorem RadialCoareaKernel.ae_regularBallInputs
    (K : S.RadialCoareaKernel y 1) {n : ℕ∞ω} (hn : n ≠ 0)
    (hρ : ContMDiff IP IR n (fun x ↦ ‖S.position x-y‖ ^ 2)) :
    ∀ᵐ r : ℝ ∂volume, 1 < r →
      (S.position ⁻¹' Metric.sphere y r ⊆ ⋃ i, (K.chart i).source) ∧
      (∀ j x, x ∈ (S.charts j).source → ‖S.position x-y‖ ^ 2 = r ^ 2 →
        fderiv ℝ (fun z ↦ ‖S.position (S.inverse j z)-y‖ ^ 2) (S.charts j x) ≠ 0) ∧
      ∀ x, ‖S.position x-y‖ ^ 2 = r ^ 2 → mvfderiv IP (fun w ↦ ‖S.position w-y‖ ^ 2) x ≠ 0 := by
  filter_upwards [K.ae_materialSphere_regular zero_lt_one] with r hrK hr
  obtain ⟨hFull,hChart⟩ := hrK hr
  rw [one_mul] at hFull hChart
  have hReg (j : ℕ) (x : M) (hx : x ∈ (S.charts j).source)
      (hSq : ‖S.position x-y‖ ^ 2 = r ^ 2) :
      fderiv ℝ (fun z ↦ ‖S.position (S.inverse j z)-y‖ ^ 2) (S.charts j x) ≠ 0 := by
    apply hChart j x hx
    change dist (S.position x) y = r
    rw [dist_eq_norm]
    exact (sq_eq_sq₀ (norm_nonneg _) (zero_lt_one.trans hr).le).mp hSq
  refine ⟨hFull,hReg,?_⟩
  intro x hx
  obtain ⟨j,hj⟩ := S.cover x
  exact S.mvfderiv_ne_zero_of_native_fderiv ((hρ x).mdifferentiableAt hn) j hj (hReg j x hj hx)

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
