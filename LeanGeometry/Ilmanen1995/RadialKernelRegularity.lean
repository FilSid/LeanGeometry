module

public import LeanGeometry.Ilmanen1995.ProperRadialCoareaKernel

/-! # Regular material spheres selected by the common radial kernel -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal

local notation "Plane" => ℝ × ℝ

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (S : ProperImmersedSurfaceSlice M E) (y : E) {R : ℝ}

/-- For any level above one, the kernel fiber is the physical sphere of
radius (R u), with no change to the material points. -/
public theorem radialSmoothCoordinate_fiber_eq_materialSphere (hR : 0 < R) {u : ℝ} (hu : 1 < u) :
    S.radialSmoothCoordinate y R ⁻¹' {u} = S.position ⁻¹' Metric.sphere y (R*u) := by
  ext x
  change smoothAnnularRadius (R⁻¹ • (S.position x-y)) = u ↔ dist (S.position x) y = R*u
  rw [smoothAnnularRadius_eq_iff _ hu,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),
    dist_eq_norm,← div_eq_inv_mul,div_eq_iff hR.ne',mul_comm u R]

/-- At a point belonging to two actual material charts, nonvanishing of
the scalar differential in one chart implies nonvanishing in the other.
The proof uses the genuine smooth chart transition germ. -/
public theorem fderiv_scalar_ne_zero_of_native_chart_overlap (f : M → ℝ)
    (hf : ∀ i, ContDiffOn ℝ 1 (f ∘ S.inverse i) (S.charts i).target)
    (i j : ℕ) {x : M} (hi : x ∈ (S.charts i).source) (hj : x ∈ (S.charts j).source)
    (hNe : fderiv ℝ (f ∘ S.inverse i) (S.charts i x) ≠ 0) :
    fderiv ℝ (f ∘ S.inverse j) (S.charts j x) ≠ 0 := by
  let a := S.charts i
  let b := S.charts j
  let τ := a.symm.trans b
  let z := a x
  have hz : z ∈ τ.source := by
    rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source]
    exact ⟨a.map_source hi,by simpa only [mem_preimage,z,a.left_inv hi] using hj⟩
  have hzτ : τ z = b x := by rw [OpenPartialHomeomorph.trans_apply,a.left_inv hi]
  have hτ : DifferentiableAt ℝ τ z :=
    ((S.transitions i j).of_le (by decide : (1 : ℕ∞ω) ≤ 2)).differentiableOn one_ne_zero
      |>.differentiableAt (τ.open_source.mem_nhds hz)
  have hF : DifferentiableAt ℝ (f ∘ S.inverse j) (τ z) := by
    rw [hzτ]
    exact ((hf j).differentiableOn one_ne_zero).differentiableAt (b.open_target.mem_nhds (b.map_source hj))
  have he : f ∘ S.inverse i =ᶠ[𝓝 z] (f ∘ S.inverse j) ∘ τ := by
    filter_upwards [τ.open_source.eventually_mem hz] with v hv
    rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source] at hv
    have ht : b (a.symm v) ∈ b.target := b.map_source hv.2
    change f (S.inverse i v) = f (S.inverse j (b (a.symm v)))
    rw [S.inverse_eq i hv.1, S.inverse_eq j ht]
    change f (a.symm v) = f (b.symm (b (a.symm v)))
    rw [b.left_inv hv.2]
  intro hZero
  apply hNe
  change fderiv ℝ (f ∘ S.inverse i) z = 0
  rw [he.fderiv_eq,fderiv_comp z hF hτ,hzτ,hZero,ContinuousLinearMap.zero_comp]

/-- At a physical sphere point above the regularization scale, the
kernel's scalar differential is nonzero exactly when the squared
physical distance has nonzero differential. -/
public theorem radialSmoothCoordinate_fderiv_ne_zero_iff_sq
    (hR : 0 < R) {u : ℝ} (hu : 1 < u) (j : ℕ) {x : M}
    (hx : x ∈ (S.charts j).source) (hxS : x ∈ S.position ⁻¹' Metric.sphere y (R*u)) :
    (fderiv ℝ (S.radialSmoothCoordinate y R ∘ S.inverse j) (S.charts j x) ≠ 0) ↔
    (fderiv ℝ (fun z ↦ ‖S.position (S.inverse j z)-y‖^2) (S.charts j x) ≠ 0) := by
  let z := S.charts j x
  let G (w : Plane) := S.position (S.inverse j w)-y
  let ρ (w : Plane) := ‖G w‖
  have hz : z ∈ (S.charts j).target := (S.charts j).map_source hx
  have hRead : S.inverse j z = x :=
    (S.inverse_eq j hz).trans ((S.charts j).left_inv hx)
  have hρz : ρ z = R*u := by
    change ‖S.position (S.inverse j z)-y‖ = _
    rw [hRead,← dist_eq_norm]
    exact Metric.mem_sphere.mp hxS
  have hPositive : 0 < ρ z := hρz.symm ▸ mul_pos hR (zero_lt_one.trans hu)
  have hG : DifferentiableAt ℝ G z := ((S.smooth j).contDiffAt ((S.charts j).open_target.mem_nhds hz)
    |>.differentiableAt (by decide)).sub_const y
  have hρ : DifferentiableAt ℝ ρ z := hG.norm ℝ (norm_pos_iff.mp hPositive)
  have hm : (S.radialSmoothCoordinate y R ∘ S.inverse j) =ᶠ[𝓝 z] fun v ↦ R⁻¹ * ρ v := by
    have hStrict : R < ρ z := by
      rw [hρz]
      exact lt_mul_of_one_lt_right hR hu
    filter_upwards [hρ.continuousAt.eventually (Ioi_mem_nhds hStrict)] with v hv
    have hN : ‖R⁻¹ • G v‖ = R⁻¹ * ρ v := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR)]
    have hV : 1 ≤ ‖R⁻¹ • G v‖ := by
      rw [hN,← div_eq_inv_mul,le_div_iff₀ hR,one_mul]
      exact hv.le
    exact (smoothAnnularRadius_eq_norm _ hV).trans hN
  change _ ↔ fderiv ℝ (fun z ↦ ρ z ^ 2) z ≠ 0
  rw [hm.fderiv_eq,fderiv_const_mul hρ (R⁻¹),fderiv_fun_pow 2 hρ]
  simp [hR.ne',hPositive.ne']

variable {S y}

/-- For almost every normalized radius above one, the common kernel
charts cover the full physical sphere and its squared radius is regular
in every original material chart at every point of that sphere. -/
public theorem RadialCoareaKernel.ae_materialSphere_regular
    (K : S.RadialCoareaKernel y R) (hR : 0 < R) :
    ∀ᵐ u : ℝ ∂volume, 1 < u →
      (S.position ⁻¹' Metric.sphere y (R*u) ⊆ ⋃ i, (K.chart i).source) ∧
      ∀ j x, x ∈ (S.charts j).source → x ∈ S.position ⁻¹' Metric.sphere y (R*u) →
        fderiv ℝ (fun z ↦ ‖S.position (S.inverse j z)-y‖^2) (S.charts j x) ≠ 0 := by
  have hf (i : ℕ) : ContDiffOn ℝ 1 (S.radialSmoothCoordinate y R ∘ S.inverse i) (S.charts i).target :=
    contDiff_smoothAnnularRadius.comp_contDiffOn
      (contDiffOn_const.smul (((S.smooth i).of_le (by decide)).sub contDiffOn_const))
  filter_upwards [K.ae_regular] with u huK hu
  have hCover := (S.radialSmoothCoordinate_fiber_eq_materialSphere y hR hu) ▸ huK
  refine ⟨hCover,?_⟩
  intro j x hx hy
  have hReg := K.cover_regular ▸ hCover hy
  obtain ⟨i,hi,hD⟩ := hReg
  exact (S.radialSmoothCoordinate_fderiv_ne_zero_iff_sq y hR hu j hx hy).mp
    (S.fderiv_scalar_ne_zero_of_native_chart_overlap _ hf i j hi hx hD)

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
