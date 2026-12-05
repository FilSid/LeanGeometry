module

public import LeanGeometry.GMT.MeanCurvatureFlow.InitialGaussianArea
public import LeanGeometry.GMT.MeanCurvatureFlow.GeneralGaussianDensity

/-! # Gaussian density for a half-open smooth flow

The initial slice is allowed to have only the one-sided time regularity of
`GeneralInitialFlow`. The terminal slice need not be regular or even exist.
-/

namespace LeanGeometry.GMT.MeanCurvatureFlow
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff
open LeanGeometry.Huisken1990

noncomputable section

private theorem antitoneOn_Ico_from_right {f : ℝ → ℝ} {a T : ℝ}
    (hanti : AntitoneOn f (Ioo a T))
    (hcont : Tendsto f (𝓝[>] a) (𝓝 (f a))) : AntitoneOn f (Ico a T) := by
  intro u hu v hv huv
  by_cases hau : a < u
  · exact hanti ⟨hau, hu.2⟩ ⟨hau.trans_le huv, hv.2⟩ huv
  · have hue : u = a := le_antisymm (le_of_not_gt hau) hu.1
    subst u
    by_cases hav : a < v
    · apply ge_of_tendsto hcont
      filter_upwards [Ioo_mem_nhdsGT hav] with x hx
      exact hanti ⟨hx.1, hx.2.trans hv.2⟩ ⟨hav, hv.2⟩ hx.2.le
    · have hve : v = a := le_antisymm (le_of_not_gt hav) hv.1
      subst v
      exact le_rfl

private theorem radius_bounds_iff {a T r : ℝ} (ha : a < T) (hr : 0 < r) :
    r ≤ Real.sqrt (T-a) ↔ a ≤ T-r^2 := by
  have h := Real.le_sqrt hr.le (sub_nonneg.mpr ha.le)
  constructor <;> intro hbound
  · have := h.mp hbound
    linarith
  · apply h.mpr
    linarith

private theorem initial_radius_time {a T : ℝ} (ha : a < T) :
    T - (Real.sqrt (T-a))^2 = a := by
  rw [Real.sq_sqrt (sub_nonneg.mpr ha.le)]
  ring

private theorem radius_monotone_up_to_initial {f : ℝ → ℝ} {a T : ℝ} (ha : a < T)
    (hanti : AntitoneOn f (Ioo a T)) (hcont : Tendsto f (𝓝[>] a) (𝓝 (f a))) :
    MonotoneOn (fun r : ℝ ↦ f (T-r^2)) (Ioc 0 (Real.sqrt (T-a))) := by
  have hanti' : AntitoneOn f (Ico a T) := antitoneOn_Ico_from_right hanti hcont
  intro r hr s hs hrs
  apply hanti'
  · exact ⟨(radius_bounds_iff ha hs.1).mp hs.2, sub_lt_self T (sq_pos_of_pos hs.1)⟩
  · exact ⟨(radius_bounds_iff ha hr.1).mp hr.2, sub_lt_self T (sq_pos_of_pos hr.1)⟩
  · exact sub_le_sub_left (pow_le_pow_left₀ hr.1.le hrs 2) T

namespace GeneralInitialFlow
local notation "V(" n ")" => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} {P : Type*} [TopologicalSpace P] [ChartedSpace V(n) P]
  [IsManifold 𝓘(ℝ, V(n)) ∞ P] [CompactSpace P] [T2Space P]
  [MeasurableSpace P] [BorelSpace P] {a T : ℝ}

/-- The nonnegative finite terminal Gaussian density of a smooth closed
half-open flow, at any spatial center. -/
public theorem exists_gaussianDensity (A : GeneralInitialFlow n P a T)
    (y : V(n+1)) (ha : a < T) :
    ∃ L : ℝ, 0 ≤ L ∧ Tendsto
      (fun t ↦ ∫ p, backwardGaussian n T (A.position (t,p) - y) t ∂(A.inducedArea t))
      (𝓝[<] T) (𝓝 L) :=
  A.toGeneralSmoothFlow.exists_gaussianDensity isOpen_Ioo y ha (fun _ ht ↦ ht)

/-- The same density is the limit of the Gaussian ratios as the positive
radius tends to zero. -/
public theorem exists_gaussianDensity_radius (A : GeneralInitialFlow n P a T)
    (y : V(n+1)) (ha : a < T) :
    ∃ L : ℝ, 0 ≤ L ∧ Tendsto
      (fun r : ℝ ↦ ∫ p, backwardGaussian n T
        (A.position (T-r^2,p) - y) (T-r^2) ∂(A.inducedArea (T-r^2)))
      (𝓝[>] 0) (𝓝 L) :=
  A.toGeneralSmoothFlow.exists_gaussianDensity_radius isOpen_Ioo y ha (fun _ ht ↦ ht)

/-- Gaussian ratios are nondecreasing on the entire available range of
positive radii, including `√(T-a)`, corresponding to the initial slice. -/
public theorem gaussianRatio_monotoneOn (A : GeneralInitialFlow n P a T)
    (y : V(n+1)) (ha : a < T) :
    MonotoneOn (fun r : ℝ ↦ ∫ p, backwardGaussian n T
      (A.position (T-r^2,p) - y) (T-r^2) ∂(A.inducedArea (T-r^2)))
      (Ioc 0 (Real.sqrt (T-a))) := by
  let f : ℝ → ℝ := fun t ↦ ∫ p, backwardGaussian n T
    (A.position (t,p) - y) t ∂(A.inducedArea t)
  have hanti : AntitoneOn f (Ioo a T) :=
    A.toGeneralSmoothFlow.gaussianAreaAt_antitoneOn isOpen_Ioo y T (convex_Ioo _ _)
      (fun _ ht ↦ ht) (fun _ ht ↦ ht.2)
  exact radius_monotone_up_to_initial ha hanti (A.tendsto_gaussianArea_initial ha y)

/-- Every available positive-radius Gaussian ratio is bounded by the
Gaussian area of the actual initial slice. -/
public theorem gaussianRatio_le_initialArea (A : GeneralInitialFlow n P a T)
    (y : V(n+1)) (ha : a < T) {r : ℝ} (hr : 0 < r)
    (hrmax : r ≤ Real.sqrt (T-a)) :
    (∫ p, backwardGaussian n T (A.position (T-r^2,p) - y) (T-r^2)
      ∂(A.inducedArea (T-r^2))) ≤
      ∫ p, backwardGaussian n T (A.position (a,p) - y) a ∂(A.inducedArea a) := by
  have hmono := A.gaussianRatio_monotoneOn y ha
  have hmaxpos : 0 < Real.sqrt (T-a) := Real.sqrt_pos.mpr (sub_pos.mpr ha)
  have h := hmono ⟨hr, hrmax⟩ ⟨hmaxpos, le_rfl⟩ hrmax
  simpa only [initial_radius_time ha] using h

end GeneralInitialFlow
end
end LeanGeometry.GMT.MeanCurvatureFlow
