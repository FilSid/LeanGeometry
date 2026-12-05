module

public import LeanGeometry.GMT.MeanCurvatureFlow.GeneralGaussianMonotonicity
public import LeanGeometry.GMT.MeanCurvatureFlow.GaussianDensity

/-! # Gaussian density for a smooth closed immersed flow

GMT-stack, Corollary 14.4.4, tag EDEB2CF33691. The immersion may have
nontrivial tangential material velocity; no global unit normal or smoothness
of the endpoint is assumed.
-/

namespace LeanGeometry.GMT.MeanCurvatureFlow.GeneralSmoothFlow
open Set Filter Function Topology MeasureTheory
open scoped Manifold ContDiff InnerProductSpace
open LeanGeometry.Huisken1990

noncomputable section
local notation "V(" n ")" => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} {P : Type*} [TopologicalSpace P] [ChartedSpace V(n) P]
  [IsManifold 𝓘(ℝ, V(n)) ∞ P] [CompactSpace P] [T2Space P]
  [MeasurableSpace P] [BorelSpace P] {U : Set ℝ}

/-- The Gaussian integral against the moving induced material area. -/
@[expose] public def gaussianAreaAt (A : GeneralSmoothFlow n P U)
    (y : V(n+1)) (t₀ t : ℝ) : ℝ :=
  ∫ p, backwardGaussian n t₀ (A.position (t,p) - y) t ∂(A.inducedArea t)

omit [T2Space P] in
/-- The Gaussian area is nonnegative before the pole time. -/
public theorem gaussianAreaAt_nonneg (A : GeneralSmoothFlow n P U)
    (y : V(n+1)) {t₀ t : ℝ} (ht : t < t₀) : 0 ≤ A.gaussianAreaAt y t₀ t :=
  integral_nonneg fun _ ↦ (backwardGaussian_pos n ht _).le

/-- The Gaussian area is antitone on each convex set of regular times
preceding the pole time. -/
public theorem gaussianAreaAt_antitoneOn (A : GeneralSmoothFlow n P U)
    (hU : IsOpen U) (y : V(n+1)) (t₀ : ℝ) {D : Set ℝ} (hD : Convex ℝ D)
    (hDU : D ⊆ U) (hDt : D ⊆ Iio t₀) : AntitoneOn (A.gaussianAreaAt y t₀) D := by
  have hderiv (t) (ht : t ∈ D) :
      ∃ d : ℝ, HasDerivAt (A.gaussianAreaAt y t₀) d t ∧ d ≤ 0 :=
    A.gaussianArea_has_nonpositive_derivative hU y (hDU ht) (hDt ht)
  apply antitoneOn_of_deriv_nonpos hD
  · intro t ht
    obtain ⟨_, hd, _⟩ := hderiv t ht
    exact hd.continuousAt.continuousWithinAt
  · intro t ht
    obtain ⟨_, hd, _⟩ := hderiv t (interior_subset ht)
    exact hd.differentiableAt.differentiableWithinAt
  · intro t ht
    obtain ⟨_, hd, hn⟩ := hderiv t (interior_subset ht)
    simpa only [hd.deriv] using hn

/-- GMT-stack 14.4.4 for the actual induced material area, any spatial
center, and a possibly singular terminal time. -/
public theorem exists_gaussianDensity (A : GeneralSmoothFlow n P U)
    (hU : IsOpen U) (y : V(n+1)) {a t₀ : ℝ} (ha : a < t₀) (hI : Ioo a t₀ ⊆ U) :
    ∃ L : ℝ, 0 ≤ L ∧ Tendsto
      (fun t ↦ ∫ p, backwardGaussian n t₀ (A.position (t,p) - y) t ∂(A.inducedArea t))
      (𝓝[<] t₀) (𝓝 L) := by
  change ∃ L : ℝ, 0 ≤ L ∧ Tendsto (A.gaussianAreaAt y t₀) (𝓝[<] t₀) (𝓝 L)
  have hanti : AntitoneOn (A.gaussianAreaAt y t₀) (Ioo a t₀) :=
    A.gaussianAreaAt_antitoneOn hU y t₀ (convex_Ioo _ _) hI (fun _ ht ↦ ht.2)
  have hnonempty := (nonempty_Ioo.mpr ha).image (A.gaussianAreaAt y t₀)
  have hnonneg : ∀ z ∈ A.gaussianAreaAt y t₀ '' Ioo a t₀, 0 ≤ z := by
    rintro _ ⟨t, ht, rfl⟩
    exact A.gaussianAreaAt_nonneg y ht.2
  have hbdd : BddBelow (A.gaussianAreaAt y t₀ '' Ioo a t₀) := ⟨0, hnonneg⟩
  exact ⟨sInf (A.gaussianAreaAt y t₀ '' Ioo a t₀), le_csInf hnonempty hnonneg,
    hanti.tendsto_nhdsWithin_Ioo_left (nonempty_Ioo.mpr ha) hbdd⟩

/-- The Gaussian ratios are nondecreasing in the positive radius on every
available slice, including the initial slice when it is regular. -/
public theorem gaussianRatio_monotoneOn (A : GeneralSmoothFlow n P U)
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
as the positive radius tends to zero. -/
public theorem exists_gaussianDensity_radius (A : GeneralSmoothFlow n P U)
    (hU : IsOpen U) (y : V(n+1)) {a t₀ : ℝ} (ha : a < t₀) (hI : Ioo a t₀ ⊆ U) :
    ∃ L : ℝ, 0 ≤ L ∧
      Tendsto (fun r : ℝ ↦ ∫ p, backwardGaussian n t₀
        (A.position (t₀-r^2,p) - y) (t₀-r^2) ∂(A.inducedArea (t₀-r^2)))
        (𝓝[>] 0) (𝓝 L) := by
  change ∃ L : ℝ, 0 ≤ L ∧
    Tendsto (fun r : ℝ ↦ A.gaussianAreaAt y t₀ (t₀-r^2)) (𝓝[>] 0) (𝓝 L)
  obtain ⟨L, hL, hlim⟩ := A.exists_gaussianDensity hU y ha hI
  exact ⟨L, hL, (Huisken1990.SmoothHypersurfaceFlow.radius_limit_iff _ _ _).2 hlim⟩

end
end LeanGeometry.GMT.MeanCurvatureFlow.GeneralSmoothFlow
