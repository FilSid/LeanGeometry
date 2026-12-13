module

public import LeanGeometry.Ilmanen1995.LowDefectSurfaceSlice
public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Dimension.Free

/-! # Planar measure of the projected regular spherical boundary -/

namespace LeanGeometry.Ilmanen1995

open Function MeasureTheory Set
open scoped ContDiff

local notation "Plane" => ℝ × ℝ

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [MeasurableSpace D] [BorelSpace D]

/-- A fixed-coordinate section of a smooth product chart has null image
in a two-dimensional target. Extending the section constantly in the
first coordinate gives an actual rank-deficient map to which the
equidimensional Sard theorem applies. -/
public theorem addHaar_productSection_image_eq_zero
    (ν : Measure D) [Measure.IsAddHaarMeasure ν] (hDim : Module.finrank ℝ D = 2)
    (G : Plane → D) {V : Set Plane} (hV : IsOpen V) (hG : ContDiffOn ℝ 1 G V) (u : ℝ) :
    ν ((fun t ↦ G (u,t)) '' {t : ℝ | (u,t) ∈ V}) = 0 := by
  have hRank : Module.finrank ℝ D = Module.finrank ℝ Plane := by
    rw [hDim]
    simp [Module.finrank_prod]
  let e : D ≃L[ℝ] Plane := (LinearEquiv.ofFinrankEq D Plane hRank).toContinuousLinearEquiv
  let L : D →L[ℝ] Plane :=
    (0 : D →L[ℝ] ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp e.toContinuousLinearMap)
  let p (x : D) : Plane := (u, 0) + L x
  let g := G ∘ p
  let A := p ⁻¹' V
  let v := e.symm (1,0)
  have hp (x : D) : p x = (u,(e x).2) := by simp [p,L]
  have hpd (x : D) : HasFDerivAt p L x := by
    have hh := L.hasFDerivAt (x := x).const_add (u,0)
    exact hh
  have hv : v ≠ 0 := by
    intro hv
    have he : e v = (1,0) := e.apply_symm_apply _
    rw [hv, map_zero] at he
    exact one_ne_zero (congrArg Prod.fst he).symm
  have hLv : L v = 0 := by simp [L,v]
  have hD (x : D) (hx : x ∈ A) : HasFDerivAt g ( (fderiv ℝ G (p x)).comp L) x := by
    have hDx := ((hG.differentiableOn one_ne_zero).differentiableAt (hV.mem_nhds hx)).hasFDerivAt
    exact hDx.comp x (hpd x)
  have hDet (x : D) : ((fderiv ℝ G (p x)).comp L).det = 0 := by
    apply LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
    intro hBot
    have hz : v ∈ LinearMap.ker ((fderiv ℝ G (p x)).comp L).toLinearMap := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, hLv, map_zero]
    have hzero : v ∈ (⊥ : Submodule ℝ D) := hBot ▸ hz
    exact hv (by simpa using hzero)
  have h0 : ν (g '' A) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero ν
      (fun x hx ↦ (hD x hx).hasFDerivWithinAt) (fun x _ ↦ hDet x)
  apply le_antisymm _ zero_le
  rw [← h0]
  apply measure_mono
  rintro w ⟨t, ht, rfl⟩
  change (u,t) ∈ V at ht
  have hpt : p (e.symm (0,t)) = (u,t) := by rw [hp, e.apply_symm_apply]
  exact ⟨e.symm (0,t), by simpa only [A, mem_preimage, hpt] using ht,
    by simp only [g,comp_apply,hpt]⟩

section Product

variable {M E : Type*} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A material level covered by countably many genuine product charts
projects to a null set in a two-dimensional target. The same assertion
holds for every subset of such a level. -/
public theorem addHaar_projected_productLevel_image_eq_zero
    (ν : Measure D) [Measure.IsAddHaarMeasure ν] (hDim : Module.finrank ℝ D = 2)
    (F : M → E) (π : E →L[ℝ] D) (u : ℝ) {C : Set M}
    (e : ℕ → OpenPartialHomeomorph M Plane) (p : ℕ → Plane → M)
    (hCover : C ⊆ ⋃ i, (e i).source) (hInv : ∀ i, EqOn (p i) (e i).symm (e i).target)
    (hCoord : ∀ i x, x ∈ C → x ∈ (e i).source → (e i x).1 = u)
    (hF : ∀ i, ContDiffOn ℝ 1 (F ∘ p i) (e i).target) :
    ν ((π ∘ F) '' C) = 0 := by
  let A (i : ℕ) := (fun t : ℝ ↦ π (F (p i (u,t)))) '' {t : ℝ | (u,t) ∈ (e i).target}
  have hA (i : ℕ) : ν (A i) = 0 :=
    addHaar_productSection_image_eq_zero ν hDim (π ∘ F ∘ p i) (e i).open_target
      (π.contDiff.contDiffOn.comp (hF i) (fun _ _ ↦ mem_univ _)) u
  have hSub : (π ∘ F) '' C ⊆ ⋃ i, A i := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hCover hx)
    let z := e i x
    have hz : z ∈ (e i).target := (e i).map_source hi
    have hPair : (u,z.2) = z := Prod.ext (hCoord i x hx hi).symm rfl
    refine mem_iUnion.mpr ⟨i,z.2,show (u,z.2) ∈ (e i).target from hPair.symm ▸ hz,?_⟩
    change π (F (p i (u,z.2))) = π (F x)
    rw [hPair, hInv i hz, (e i).left_inv hi]
  apply le_antisymm _ zero_le
  exact (measure_mono hSub).trans ((measure_iUnion_le _).trans_eq (by simp only [hA,tsum_zero]))

end Product

section ProperSlice

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The actual projection of a regular ambient spherical cut of a
properly immersed material surface is compact and has zero planar Haar
measure. The hypotheses are the chart data of the normalized physical
radial selection with threshold `u ∈ (1,2)`. -/
public theorem ProperImmersedSurfaceSlice.isCompact_and_measure_projected_regular_radialSphere_eq_zero
    (S : ProperImmersedSurfaceSlice M E) (ν : Measure D) [Measure.IsAddHaarMeasure ν]
    (hDim : Module.finrank ℝ D = 2) (π : E →L[ℝ] D) (y : E)
    {R u : ℝ} (hR : 0 < R) (hu : u ∈ Ioo (1 : ℝ) 2)
    (e : ℕ → OpenPartialHomeomorph M Plane) (p : ℕ → Plane → M)
    (hCover : S.position ⁻¹' Metric.sphere y (R*u) ⊆ ⋃ i, (e i).source)
    (hInv : ∀ i, EqOn (p i) (e i).symm (e i).target)
    (hF : ∀ i, ContDiffOn ℝ 1 (S.position ∘ p i) (e i).target)
    (hRcoord : ∀ i x, x ∈ (e i).source → ‖S.position x-y‖/R ∈ Ioo 1 2 →
      (e i x).1 = ‖S.position x-y‖/R) :
    IsCompact ((π ∘ S.position) '' (S.position ⁻¹' Metric.sphere y (R*u))) ∧
      ν ((π ∘ S.position) '' (S.position ⁻¹' Metric.sphere y (R*u))) = 0 := by
  refine ⟨(S.proper.isCompact_preimage (isCompact_sphere _ _)).image
    (π.continuous.comp S.proper.continuous),?_⟩
  apply addHaar_projected_productLevel_image_eq_zero ν hDim S.position π u e p hCover hInv _ hF
  intro i x hx hxi
  have hRadius : ‖S.position x-y‖ / R = u := by
    have h := Metric.mem_sphere.mp hx
    rw [dist_eq_norm] at h
    rw [h,mul_comm R u,mul_div_cancel_right₀ _ hR.ne']
  rw [hRcoord i x hxi (hRadius.symm ▸ hu), hRadius]

end ProperSlice

end LeanGeometry.Ilmanen1995
