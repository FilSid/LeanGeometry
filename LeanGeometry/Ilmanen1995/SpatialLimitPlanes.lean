module

public import LeanGeometry.Ilmanen1995.MovingCenterDensity
import Mathlib.Tactic.Positivity

/-! # Simultaneous support and measure approximation by planes -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

variable {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
  {θ : E → ℝ} {x : E}

/-- The exact same finite family of planes describes the whole joint
limit and the local Hausdorff limit of the spatially rescaled supports. -/
public theorem IsWeakStaticSurfaceShrinker.planes_of_spatial_limit
    (hW : IsWeakStaticSurfaceShrinker W) (hθ : HasIntegralPlaneTangents W θ)
    (hx : x ∈ (surfaceVarifoldMass W).support)
    {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hz : Tendsto r atTop (𝓝 0))
    {V : Measure (SurfaceVarifoldPoint E)} [V.Regular]
    (hv : VagueMeasureTendsto (fun i ↦ parabolicSurfaceVarifoldRescale x (r i) W) atTop V) :
    ∃ (F : Finset (SurfacePlane E)) (n : SurfacePlane E → ℕ),
      (∀ Q, 0 < n Q ↔ Q ∈ F) ∧
      V = ∑ Q ∈ F, (n Q : ℝ≥0∞) • Q.markedArea ∧
      θ x = ((∑ Q ∈ F, n Q : ℕ) : ℝ) ∧
      (surfaceVarifoldMass V).support = ⋃ Q ∈ F, {z | Q.val z = z} ∧
      TendstoLocallyHausdorff (fun i ↦ {z | x + r i • z ∈ (surfaceVarifoldMass W).support})
        (⋃ Q ∈ F, {z | Q.val z = z}) := by
  obtain ⟨F,n,hn,he,hd⟩ := ((hθ x hx).2.2 r hr hz).2 V inferInstance hv
  have hs : (surfaceVarifoldMass V).support = ⋃ Q ∈ F, {z | Q.val z = z} := by
    rw [he,surfaceVarifoldMass_sum_markedArea,support_sum_plane_area F n
      (fun Q hQ ↦ (hn Q).mpr hQ)]
  refine ⟨F,n,hn,he,hd,hs,?_⟩
  let : IsFiniteMeasureOnCompacts (surfaceVarifoldMass V) :=
    isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  have hm := hv.surfaceVarifoldMass
  simp only [surfaceVarifoldMass_parabolicSurfaceVarifoldRescale] at hm
  have h := hW.tendstoLocallyHausdorff_spatial hθ (p := fun _ ↦ x) tendsto_const_nhds hr hz hm
  rw [hs] at h
  have ha (i : ℕ) : (parabolicAreaRescale x (r i) (surfaceVarifoldMass W)).support =
      {z | x + r i • z ∈ (surfaceVarifoldMass W).support} := by
    ext z
    exact mem_support_parabolicAreaRescale_iff _ _ _ (hr i)
  simpa only [ha] using h

/-- A relatively local minimum of the integer density admits only
single-plane tangents. Both mass and mark are determined by that plane.
The direction is still allowed to depend on the sequence. -/
public theorem IsWeakStaticSurfaceShrinker.flat_spatial_limit_of_local_min
    (hW : IsWeakStaticSurfaceShrinker W) (hθ : HasIntegralPlaneTangents W θ)
    (hx : x ∈ (surfaceVarifoldMass W).support)
    (hmin : ∀ᶠ y in 𝓝 x, y ∈ (surfaceVarifoldMass W).support → θ x ≤ θ y)
    {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hz : Tendsto r atTop (𝓝 0))
    {V : Measure (SurfaceVarifoldPoint E)} [V.Regular]
    (hv : VagueMeasureTendsto (fun i ↦ parabolicSurfaceVarifoldRescale x (r i) W) atTop V) :
    ∃ P : SurfacePlane E, V = ENNReal.ofReal (θ x) • P.markedArea ∧
      TendstoLocallyHausdorff (fun i ↦ {z | x + r i • z ∈ (surfaceVarifoldMass W).support})
        {z | P.val z = z} := by
  let : IsFiniteMeasureOnCompacts (surfaceVarifoldMass V) :=
    isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  have hm := hv.surfaceVarifoldMass
  simp only [surfaceVarifoldMass_parabolicSurfaceVarifoldRescale] at hm
  have hl := hW.lower_bound_on_spatial_limit hθ (p := fun _ ↦ x) tendsto_const_nhds hr hz hm hmin
  obtain ⟨⟨m,hpos,he⟩,_,ha⟩ := hθ x hx
  have hd : 0 < θ x := he.symm ▸ Nat.cast_pos.mpr hpos
  obtain ⟨P,hP⟩ := ((ha r hr hz).2 V inferInstance hv).eq_markedArea_of_lower_bound hd hl
  obtain ⟨F,n,_,_,_,hs,ht⟩ := hW.planes_of_spatial_limit hθ hx hr hz hv
  refine ⟨P,hP,?_⟩
  have hs' : (surfaceVarifoldMass V).support = {z | P.val z = z} := by
    classical
    have he' : V = ∑ Q ∈ ({P} : Finset (SurfacePlane E)), (m : ℝ≥0∞) • Q.markedArea := by
      rw [hP,he,ENNReal.ofReal_natCast,Finset.sum_singleton]
    rw [he',surfaceVarifoldMass_sum_markedArea _ (fun _ ↦ m),
      support_sum_plane_area _ (fun _ ↦ m) (fun _ _ ↦ hpos)]
    simp
  rwa [← hs,hs'] at ht

/-- At each relatively minimal-density point, every sufficiently small
scale admits one plane giving two-sided Hausdorff approximation on the
entire fixed window and weak approximation for any prescribed finite
family of joint tests, with the full central multiplicity. -/
public theorem IsWeakStaticSurfaceShrinker.eventually_flat_of_local_min
    (hW : IsWeakStaticSurfaceShrinker W) (hθ : HasIntegralPlaneTangents W θ)
    (hx : x ∈ (surfaceVarifoldMass W).support)
    (hmin : ∀ᶠ y in 𝓝 x, y ∈ (surfaceVarifoldMass W).support → θ x ≤ θ y)
    (K : Set E) (hK : IsCompact K) (T : Finset (SurfaceVarifoldPoint E → ℝ))
    (hT : ∀ f ∈ T, Continuous f ∧ HasCompactSupport f)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ P : SurfacePlane E,
      let A := {z | x + r • z ∈ (surfaceVarifoldMass W).support}
      let B := {z | P.val z = z}
      K ∩ A ⊆ Metric.thickening ε B ∧ K ∩ B ⊆ Metric.thickening ε A ∧
        ∀ f ∈ T, |(∫ q, f q ∂parabolicSurfaceVarifoldRescale x r W) -
          ∫ q, f q ∂(ENNReal.ofReal (θ x) • P.markedArea)| < ε := by
  by_contra hn
  obtain ⟨r,hr,hr'⟩ := exists_seq_forall_of_frequently
    ((not_eventually.mp hn).and_eventually (eventually_mem_set.mpr self_mem_nhdsWithin))
  have hp (j : ℕ) : 0 < r j := (hr' j).2
  have hz : Tendsto r atTop (𝓝 0) := hr.mono_right nhdsWithin_le_nhds
  obtain ⟨φ,V,hφ,hV,hv,_⟩ := ((hθ x hx).2.2 r hp hz).1
  obtain ⟨P,he,hs⟩ := hW.flat_spatial_limit_of_local_min hθ hx hmin
    (r := r ∘ φ) (fun i ↦ hp _) (hz.comp hφ.tendsto_atTop) hv
  have htests : ∀ᶠ j in atTop, ∀ f ∈ T, |(∫ q, f q ∂parabolicSurfaceVarifoldRescale
      x (r (φ j)) W) - ∫ q, f q ∂V| < ε := by
    refine T.eventually_all.mpr fun f hf ↦ ?_
    simpa only [Real.dist_eq] using
      Metric.tendsto_nhds.mp (hv f (hT f hf).1 (hT f hf).2) ε hε
  rw [he] at htests
  obtain ⟨j,⟨h1,h2⟩,h3⟩ := ((hs K hK ε hε).and htests).exists
  exact (hr' (φ j)).1 ⟨P,h1,h2,h3⟩

end LeanGeometry.Ilmanen1995
