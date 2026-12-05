module

public import LeanGeometry.Huisken1990.Translation

/-! # Gaussian density at a terminal time

GMT-stack, Corollary 14.4.4, tag EDEB2CF33691. The limit is for the
induced material area of a smooth closed flow before the terminal time;
no regularity at the terminal time is assumed.
-/

namespace LeanGeometry.Huisken1990.SmoothHypersurfaceFlow
open Set Filter Function Topology MeasureTheory
open scoped Manifold ContDiff InnerProductSpace

noncomputable section
local notation "V(" n ")" => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} {P : Type*} [TopologicalSpace P] [ChartedSpace V(n) P]
  [IsManifold 𝓘(ℝ, V(n)) ∞ P] [CompactSpace P] [T2Space P]
  [MeasurableSpace P] [BorelSpace P] {U : Set ℝ}

/-- The backward Gaussian integral, centered at `(y,t₀)`, with the actual
induced area of the original immersion and material multiplicity. -/
@[expose] public def gaussianAreaAt (A : SmoothHypersurfaceFlow n P U 0)
    (y : V(n+1)) (t₀ t : ℝ) : ℝ :=
  ∫ p, backwardGaussian n t₀ (A.position (t,p) - y) t ∂(A.inducedArea t)

omit [T2Space P] in
/-- The backward Gaussian area is nonnegative before the pole time. -/
public theorem gaussianAreaAt_nonneg (A : SmoothHypersurfaceFlow n P U 0)
    (y : V(n+1)) {t₀ t : ℝ} (ht : t < t₀) : 0 ≤ A.gaussianAreaAt y t₀ t := by
  exact integral_nonneg fun p ↦ (backwardGaussian_pos n ht _).le

/-- Monotonicity on any convex set of regular times strictly before the pole. -/
public theorem gaussianAreaAt_antitoneOn (A : SmoothHypersurfaceFlow n P U 0)
    (hU : IsOpen U) (y : V(n+1)) (t₀ : ℝ) {D : Set ℝ} (hD : Convex ℝ D)
    (hDU : D ⊆ U) (hDt : D ⊆ Iio t₀) : AntitoneOn (A.gaussianAreaAt y t₀) D := by
  by_cases hP : Nonempty P
  · let : Nonempty P := hP
    let d : ℝ → ℝ := fun t ↦ -(∫ p, backwardGaussian n t₀ (A.position (t,p) - y) t *
      (A.mean (t,p) - (2 * (t₀-t))⁻¹ * ⟪A.position (t,p) - y,A.normal (t,p)⟫_ℝ)^2
      ∂(A.inducedArea t))
    have hd (t) (ht : t ∈ D) : HasDerivAt (A.gaussianAreaAt y t₀) (d t) t :=
      A.gaussianArea_derivative_centered hU y (hDU ht) (hDt ht)
    apply antitoneOn_of_hasDerivWithinAt_nonpos hD
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt)
    intro t ht
    exact neg_nonpos.mpr (integral_nonneg fun p ↦ mul_nonneg
      (backwardGaussian_pos n (hDt (interior_subset ht)) _).le (sq_nonneg _))
  · let : IsEmpty P := not_nonempty_iff.mp hP
    intro x hx z hz hxz
    simp only [gaussianAreaAt, integral_of_isEmpty, le_refl]

/-- GMT-stack 14.4.4: a smooth closed flow on `(a,t₀)` has a finite,
nonnegative Gaussian density at any spatial center. The pole time need not
belong to the smooth time domain. -/
public theorem exists_gaussianDensity (A : SmoothHypersurfaceFlow n P U 0)
    (hU : IsOpen U) (y : V(n+1)) {a t₀ : ℝ} (ha : a < t₀) (hI : Ioo a t₀ ⊆ U) :
    ∃ L : ℝ, 0 ≤ L ∧ Tendsto (A.gaussianAreaAt y t₀) (𝓝[<] t₀) (𝓝 L) := by
  have hanti : AntitoneOn (A.gaussianAreaAt y t₀) (Ioo a t₀) :=
    A.gaussianAreaAt_antitoneOn hU y t₀ (convex_Ioo _ _) hI (fun _ ht ↦ ht.2)
  have hnonempty := (nonempty_Ioo.mpr ha).image (A.gaussianAreaAt y t₀)
  have hnonneg : ∀ z ∈ A.gaussianAreaAt y t₀ '' Ioo a t₀, 0 ≤ z := by
    rintro _ ⟨t, ht, rfl⟩
    exact A.gaussianAreaAt_nonneg y ht.2
  have hbdd : BddBelow (A.gaussianAreaAt y t₀ '' Ioo a t₀) := ⟨0, hnonneg⟩
  exact ⟨sInf (A.gaussianAreaAt y t₀ '' Ioo a t₀), le_csInf hnonempty hnonneg,
    hanti.tendsto_nhdsWithin_Ioo_left (nonempty_Ioo.mpr ha) hbdd⟩

/-- The terminal-time limit and the limit under the scale change
`t = t₀ - r²`, `r ↓ 0`, are equivalent. -/
public theorem radius_limit_iff (f : ℝ → ℝ) (t₀ L : ℝ) :
    Tendsto (fun r : ℝ ↦ f (t₀ - r^2)) (𝓝[>] 0) (𝓝 L) ↔
      Tendsto f (𝓝[<] t₀) (𝓝 L) := by
  constructor
  · intro hf
    have hs : Tendsto (fun t : ℝ ↦ Real.sqrt (t₀ - t)) (𝓝[<] t₀) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · have h : Tendsto (fun t : ℝ ↦ Real.sqrt (t₀ - t)) (𝓝 t₀) (𝓝 0) := by
          have hc : Continuous (fun t : ℝ ↦ Real.sqrt (t₀ - t)) := by fun_prop
          simpa using hc.tendsto t₀
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact Real.sqrt_pos.2 (sub_pos.mpr (show t < t₀ from ht))
    have h := hf.comp hs
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    dsimp only [Function.comp_apply]
    rw [Real.sq_sqrt (sub_nonneg.mpr (show t ≤ t₀ from le_of_lt ht))]
    simp
  · intro hf
    apply hf.comp
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h : Tendsto (fun r : ℝ ↦ t₀ - r^2) (𝓝 (0 : ℝ)) (𝓝 t₀) := by
        have hc : Continuous (fun r : ℝ ↦ t₀ - r^2) := by fun_prop
        simpa using hc.tendsto 0
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      show t₀ - r^2 < t₀
      exact sub_lt_self t₀ (sq_pos_of_pos hr)

/-- The Gaussian ratios are nondecreasing as the radius increases through
positive radii whose corresponding time belongs to `[a,t₀)`. -/
public theorem gaussianRatio_monotoneOn (A : SmoothHypersurfaceFlow n P U 0)
    (hU : IsOpen U) (y : V(n+1)) (a t₀ : ℝ) (hI : Ico a t₀ ⊆ U) :
    MonotoneOn (fun r : ℝ ↦ A.gaussianAreaAt y t₀ (t₀-r^2))
      {r : ℝ | 0 < r ∧ a ≤ t₀-r^2} := by
  have hanti : AntitoneOn (A.gaussianAreaAt y t₀) (Ico a t₀) :=
    A.gaussianAreaAt_antitoneOn hU y t₀ (convex_Ico _ _) hI (fun _ ht ↦ ht.2)
  intro r hr s hs hrs
  apply hanti
  · exact ⟨hs.2, sub_lt_self t₀ (sq_pos_of_pos hs.1)⟩
  · exact ⟨hr.2, sub_lt_self t₀ (sq_pos_of_pos hr.1)⟩
  · exact sub_le_sub_left (pow_le_pow_left₀ hr.1.le hrs 2) t₀

/-- The same nonnegative terminal density is the limit of Gaussian ratios
as the positive scale tends to zero. -/
public theorem exists_gaussianDensity_radius (A : SmoothHypersurfaceFlow n P U 0)
    (hU : IsOpen U) (y : V(n+1)) {a t₀ : ℝ} (ha : a < t₀) (hI : Ioo a t₀ ⊆ U) :
    ∃ L : ℝ, 0 ≤ L ∧
      Tendsto (fun r : ℝ ↦ A.gaussianAreaAt y t₀ (t₀-r^2)) (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨L, hL, hlim⟩ := A.exists_gaussianDensity hU y ha hI
  exact ⟨L, hL, (radius_limit_iff _ _ _).2 hlim⟩

end
end LeanGeometry.Huisken1990.SmoothHypersurfaceFlow
