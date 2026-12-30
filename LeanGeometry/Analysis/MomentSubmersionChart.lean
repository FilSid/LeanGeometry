module

public import LeanGeometry.Analysis.MomentConvexChart
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Implicit
import LeanGeometry.Analysis.MomentConvexChartTransport

/-! # Splitting off the regular directions of a moment map

The quadratic part only uses the transverse complex coordinates. Apply
the implicit function theorem to the regular part together with those
coordinates, so the latter remain unchanged. The extra kernel coordinates
then contribute a connected open factor to a convexity chart.
-/

public section
namespace LeanGeometry

open Filter Metric Set Topology

variable {ι F Y E : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem exists_chart_preserving_snd {g : F × (ι → ℂ) → Y} {D : F × (ι → ℂ) →L[ℝ] Y}
    (hg : HasStrictFDerivAt g D 0) (hs : Function.Surjective fun x : F ↦ D (x, 0)) :
    let A := D.prod (ContinuousLinearMap.snd ℝ F (ι → ℂ))
    ∃ e : OpenPartialHomeomorph (F × (ι → ℂ)) ((Y × (ι → ℂ)) × A.ker),
      0 ∈ e.source ∧ e 0 = ((g 0, 0), 0) ∧ ∀ p, (e p).1 = (g p, p.2) := by
  intro A
  let L := D.comp (ContinuousLinearMap.inl ℝ F (ι → ℂ))
  let : FiniteDimensional ℝ Y := FiniteDimensional.of_surjective L.toLinearMap hs
  let := FiniteDimensional.completeSpace ℝ F
  let H := fun p : F × (ι → ℂ) ↦ (g p, p.2)
  have hA : A.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    rintro ⟨y,z⟩
    obtain ⟨x,hx⟩ := hs (y - D (0,z))
    refine ⟨(x,z), Prod.ext ?_ rfl⟩
    change D (x,z) = y
    rw [show (x,z) = (x,0) + (0,z) by simp, map_add]
    exact eq_sub_iff_add_eq.mp hx
  have hH : HasStrictFDerivAt H A 0 := hg.prodMk hasStrictFDerivAt_snd
  exact ⟨hH.implicitToOpenPartialHomeomorph H A hA, hH.mem_implicitToOpenPartialHomeomorph_source hA,
    hH.implicitToOpenPartialHomeomorph_self hA, hH.implicitToOpenPartialHomeomorph_fst hA⟩

/-- A map whose germ pairs a regular component with a weighted sum of
squared moduli has arbitrarily small convexity charts when its regular
component is submersive in the directions leaving the moduli unchanged.
The regular component may depend on all variables and need not vanish at zero. -/
theorem exists_isConvexChart_momentSubmersion (α : ι → E) (μ : F × (ι → ℂ) → Y × E)
    {g : F × (ι → ℂ) → Y} {D : F × (ι → ℂ) →L[ℝ] Y}
    (hg : HasStrictFDerivAt g D 0) (hs : Function.Surjective fun x : F ↦ D (x, 0))
    (he : μ =ᶠ[𝓝 0] fun p ↦ (g p, ∑ i, ‖p.2 i‖ ^ 2 • α i))
    {W : Set (F × (ι → ℂ))} (hW : W ∈ 𝓝 0) :
    ∃ U ⊆ W, 0 ∈ U ∧ TauCeti.IsConvexChart μ U := by
  obtain ⟨e, h₀, hcenter, hfst⟩ := exists_chart_preserving_snd hg hs
  let M := fun p : Y × (ι → ℂ) ↦ (p.1, ∑ i, ‖p.2 i‖ ^ 2 • α i)
  refine exists_isConvexChart_of_openPartialHomeomorph (g := M ∘ Prod.fst) e h₀ ?_ ?_ W hW
  · filter_upwards [he] with p hp
    simp only [Function.comp_apply, hfst, M, hp]
  rw [hcenter]
  intro V hV
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨_, hsub, mem_ball_self hr, ?_⟩
  rw [← ball_prod_same]
  exact isConvexChart_comp_fst (isConvexChart_momentModel_ball α (g 0) hr)
    isOpen_ball ⟨⟨0, mem_ball_self hr⟩, (convex_ball _ _).isPreconnected⟩

end LeanGeometry
