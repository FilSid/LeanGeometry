module

public import LeanGeometry.Ilmanen1995.BoundaryPeriodEdges
public import LeanGeometry.Ilmanen1995.ClosedBoundaryArclength
public import LeanGeometry.Ilmanen1995.BoundaryErrorAssembly
public import LeanGeometry.Ilmanen1995.GenusComparison
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Boundary integrals of a triangulated cut

Boundary edges are consecutive subintervals of once-around component
parametrizations. Their actual signed curvature integrals sum to the
coarea-slice integral, and Fenchel uses the same slice measure.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace

/-- The coarea measure counts the separate closed components, and it
integrates the face boundary data with the actual arclength. The
edge list is tied to the periods by the finite subdivision equivalence. -/
public theorem boundary_integrals_of_material_boundary_periods
    {M E C EB : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [Fintype C] [Fintype EB]
    (slice : Measure M) (F : M → E) (c : C → ℝ → M) (a b : C → ℝ)
    (hc : ∀ i, Continuous (c i)) (hab : ∀ i, a i < b i)
    (hγ : ∀ i, ContDiff ℝ 2 (F ∘ c i))
    (hReg : ∀ i s, s ∈ Icc (a i) (b i) → deriv (F ∘ c i) s ≠ 0)
    (hClosed : ∀ i, (F ∘ c i) (b i) = (F ∘ c i) (a i))
    (hTangent : ∀ i, NormedSpace.normalize (deriv (F ∘ c i) (b i)) =
      NormedSpace.normalize (deriv (F ∘ c i) (a i)))
    (hArc : slice = Measure.sum fun i ↦ ((volume.restrict (Ioc (a i) (b i))).withDensity
      (fun s ↦ ENNReal.ofReal ‖deriv (F ∘ c i) s‖)).map (c i))
    (n : C → ℝ → E) (hn : ∀ i, ContinuousOn (n i) (Icc (a i) (b i)))
    (hnUnit : ∀ i s, s ∈ Ioc (a i) (b i) → ‖n i s‖ = 1)
    (kg κ : M → ℝ) (hkg : Measurable kg) (hκ : Measurable κ)
    (hkgChart : ∀ i s, s ∈ Ioc (a i) (b i) → kg (c i s) = geodesicCurvature (F ∘ c i) (n i) s)
    (hκChart : ∀ i s, s ∈ Ioc (a i) (b i) → κ (c i s) = ‖curveCurvatureVector (F ∘ c i) s‖)
    (m : C → ℕ) (nodes : ∀ i, Fin (m i + 1) → ℝ)
    (hNodes : ∀ i, StrictMono (nodes i))
    (hStart : ∀ i, nodes i 0 = a i) (hEnd : ∀ i, nodes i (Fin.last (m i)) = b i)
    (edges : (Σ i, Fin (m i)) ≃ EB) (boundary boundaryNormal : EB → ℝ → E)
    (hEdge : ∀ (i : C) (j : Fin (m i)),
      let l := nodes i j.castSucc
      let r := nodes i j.succ
      EqOn (boundary (edges ⟨i,j⟩)) (fun t ↦ F (c i (l + (r-l)*t))) (Icc 0 1))
    (hNormal : ∀ (i : C) (j : Fin (m i)),
      let l := nodes i j.castSucc
      let r := nodes i j.succ
      EqOn (boundaryNormal (edges ⟨i,j⟩)) (fun t ↦ n i (l + (r-l)*t)) (Icc 0 1)) :
    Integrable kg slice ∧ Integrable κ slice ∧
      (∀ᵐ x ∂slice, kg x ≤ κ x) ∧
      2 * Real.pi * (Fintype.card C : ℝ) ≤ (∫ x, κ x ∂slice) ∧
      (∑ e : EB, ∫ t in (0 : ℝ)..1, signedGeodesicEdgeDensity (boundary e) (boundaryNormal e) t) =
        ∫ x, kg x ∂slice := by
  obtain ⟨hκInt,hFenchel⟩ :=
    fenchel_total_material_arclength slice F c a b hc hab hγ hReg hClosed hTangent hArc κ hκ hκChart
  have hγ₁ (i : C) : ContDiff ℝ 1 (F ∘ c i) := (hγ i).of_le (by decide)
  have hDomination : ∀ᵐ x ∂slice, ‖kg x‖ ≤ κ x := by
    rw [hArc, Measure.ae_sum_iff]
    intro i
    rw [ae_map_iff (hc i).measurable.aemeasurable (measurableSet_le hkg.norm hκ)]
    apply (withDensity_absolutelyContinuous _ _).ae_le
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Ioc (a i) (b i)))]
      with s hs
    rw [hkgChart i s hs, hκChart i s hs, Real.norm_eq_abs, geodesicCurvature]
    simpa only [hnUnit i s hs, mul_one] using
      abs_real_inner_le_norm (curveCurvatureVector (F ∘ c i) s) (n i s)
  have hkgInt := hκInt.mono' hkg.aestronglyMeasurable hDomination
  refine ⟨hkgInt,hκInt,hDomination.mono (fun x hx ↦ (le_abs_self (kg x)).trans hx),
    hFenchel,?_⟩
  have hPeriod (i : C) :
      IntervalIntegrable (signedGeodesicEdgeDensity (F ∘ c i) (n i)) volume (a i) (b i) :=
    (((continuousOn_curveCurvatureVector_of_regular (hγ i) (hReg i)).inner (𝕜 := ℝ) (hn i)).mul
      ((hγ₁ i).continuous_deriv le_rfl).norm.continuousOn).intervalIntegrable_of_Icc (hab i).le
  rw [integral_material_arclength_eq_sum slice F c a b hc hγ₁ hArc kg hkg hkgInt,
    ← edges.sum_comp (fun e ↦ ∫ t in (0 : ℝ)..1, signedGeodesicEdgeDensity (boundary e) (boundaryNormal e) t),
    Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = ∑ j : Fin (m i), ∫ t in (0 : ℝ)..1, signedGeodesicEdgeDensity
          (fun u ↦ (F ∘ c i) (nodes i j.castSucc + (nodes i j.succ - nodes i j.castSucc)*u))
          (fun u ↦ n i (nodes i j.castSucc + (nodes i j.succ - nodes i j.castSucc)*u)) t :=
        Finset.sum_congr rfl fun j _ ↦ integral_signedGeodesicEdgeDensity_congr (hEdge i j) (hNormal i j)
    _ = ∫ t in (a i)..(b i), signedGeodesicEdgeDensity (F ∘ c i) (n i) t := by
      have hi := sum_integral_signedGeodesicEdgeDensity_affine_eq_period (F ∘ c i) (n i)
        (nodes i) (hNodes i) (by rw [hStart i,hEnd i]; exact hPeriod i)
      rwa [hStart i,hEnd i] at hi
    _ = ∫ s in Ioc (a i) (b i), kg (c i s) * ‖deriv (F ∘ c i) s‖ := by
      rw [intervalIntegral.integral_of_le (hab i).le]
      exact setIntegral_congr_fun measurableSet_Ioc (fun s hs ↦ by
        rw [signedGeodesicEdgeDensity, hkgChart i s hs])

/-- Supply the regular-cut hypotheses of the radial curvature estimate.
The integral furnished by the smooth material triangulation is transferred
to the coarea slice, and the Euler expression is written with the actual
carrier component count and the capped Euler defect. Comparisons with the
ambient genus and the components meeting the unit ball are explicit. -/
public theorem regular_cut_boundary_data_of_triangulation_and_periods
    {M E C EB : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [Fintype C] [Fintype EB]
    (μ slice : Measure M) (cut : Set M) [Finite (ConnectedComponents cut)] (K : M → ℝ) (χ : ℤ)
    (c₀ g₀ : ℝ)
    (hComponents : c₀ ≤ (Nat.card (ConnectedComponents cut) : ℝ))
    (hGenus : (cappedGenusDefect (Nat.card (ConnectedComponents cut)) (Fintype.card C) χ : ℝ) ≤ g₀)
    (F : M → E) (c : C → ℝ → M) (a b : C → ℝ)
    (hc : ∀ i, Continuous (c i)) (hab : ∀ i, a i < b i)
    (hγ : ∀ i, ContDiff ℝ 2 (F ∘ c i))
    (hReg : ∀ i s, s ∈ Icc (a i) (b i) → deriv (F ∘ c i) s ≠ 0)
    (hClosed : ∀ i, (F ∘ c i) (b i) = (F ∘ c i) (a i))
    (hTangent : ∀ i, NormedSpace.normalize (deriv (F ∘ c i) (b i)) =
      NormedSpace.normalize (deriv (F ∘ c i) (a i)))
    (hArc : slice = Measure.sum fun i ↦ ((volume.restrict (Ioc (a i) (b i))).withDensity
      (fun s ↦ ENNReal.ofReal ‖deriv (F ∘ c i) s‖)).map (c i))
    (n : C → ℝ → E) (hn : ∀ i, ContinuousOn (n i) (Icc (a i) (b i)))
    (hnUnit : ∀ i s, s ∈ Ioc (a i) (b i) → ‖n i s‖ = 1)
    (kg κ : M → ℝ) (hkg : Measurable kg) (hκ : Measurable κ)
    (hkgChart : ∀ i s, s ∈ Ioc (a i) (b i) → kg (c i s) = geodesicCurvature (F ∘ c i) (n i) s)
    (hκChart : ∀ i s, s ∈ Ioc (a i) (b i) → κ (c i s) = ‖curveCurvatureVector (F ∘ c i) s‖)
    (m : C → ℕ) (nodes : ∀ i, Fin (m i + 1) → ℝ)
    (hNodes : ∀ i, StrictMono (nodes i))
    (hStart : ∀ i, nodes i 0 = a i) (hEnd : ∀ i, nodes i (Fin.last (m i)) = b i)
    (edges : (Σ i, Fin (m i)) ≃ EB) (boundary : EB → ℝ → M) (boundaryNormal : EB → ℝ → E)
    (hEdge : ∀ (i : C) (j : Fin (m i)),
      let l := nodes i j.castSucc
      let r := nodes i j.succ
      EqOn (boundary (edges ⟨i,j⟩)) (fun t ↦ c i (l + (r-l)*t)) (Icc 0 1))
    (hNormal : ∀ (i : C) (j : Fin (m i)),
      let l := nodes i j.castSucc
      let r := nodes i j.succ
      EqOn (boundaryNormal (edges ⟨i,j⟩)) (fun t ↦ n i (l + (r-l)*t)) (Icc 0 1))
    (hTriangulated : (∫ x in cut, K x ∂μ) +
      (∑ e : EB, ∫ t in (0 : ℝ)..1, signedGeodesicEdgeDensity (F ∘ boundary e) (boundaryNormal e) t) =
      2 * Real.pi * (χ : ℝ)) :

    let components : ℝ := Nat.card (ConnectedComponents cut)
    let genus : ℝ := cappedGenusDefect (Nat.card (ConnectedComponents cut)) (Fintype.card C) χ
    Integrable kg slice ∧ Integrable κ slice ∧
      (∫ x in cut, K x ∂μ) + (∫ x, kg x ∂slice) =
        2 * Real.pi * (2 * components - 2 * genus - (Fintype.card C : ℝ)) ∧
      2 * Real.pi * (Fintype.card C : ℝ) ≤ (∫ x, κ x ∂slice) ∧
      (∀ᵐ x ∂slice, kg x ≤ κ x) ∧ c₀ ≤ components ∧ genus ≤ g₀ := by
  intro components genus
  obtain ⟨hkgInt,hκInt,hDom,hFenchel,hPeriod⟩ :=
    boundary_integrals_of_material_boundary_periods slice F c a b hc hab hγ hReg hClosed hTangent
      hArc n hn hnUnit kg κ hkg hκ hkgChart hκChart m nodes hNodes hStart hEnd edges
      (fun e ↦ F ∘ boundary e) boundaryNormal
      (fun i j t ht ↦ congrArg F (hEdge i j ht)) hNormal
  have hEuler : 2 * components - 2 * genus - (Fintype.card C : ℝ) = (χ : ℝ) := by
    dsimp only [components,genus,cappedGenusDefect]
    push_cast
    ring
  rw [hPeriod] at hTriangulated
  exact ⟨hkgInt,hκInt,by rwa [hEuler],hFenchel,hDom,hComponents,hGenus⟩

end LeanGeometry.Ilmanen1995
