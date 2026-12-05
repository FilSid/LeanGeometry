module

public import LeanGeometry.Ilmanen1995.CurvedTriangleGaussBonnet
public import LeanGeometry.Ilmanen1995.MaterialCutGaussBonnet
public import LeanGeometry.Ilmanen1995.MaterialGaussTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! # Gauss–Bonnet on a smooth material triangulation

The hypotheses specify a finite geometric triangulation of a given cut.
Each face is given in a material chart, with a smooth representative
of the immersion and a positively oriented induced frame. The seams are
matched in the material manifold, even if multiple sheets have the same
ambient image. A closed-cut formulation uses its actual union of faces.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function InnerProductGeometry MeasureTheory Set
open LeanGeometry.Huisken1990 (surfaceDensity)
open scoped BigOperators ContDiff Topology

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

/-- Intrinsic Gauss–Bonnet for a cut presented by smooth chart triangles.
The curvature is the one recovered from the material vector mean curvature
and the actual squared second fundamental form. The conclusion includes
the combinatorial Euler characteristic of the supplied triangulation.
The chart data, matching face seams, and vertex fan geometry are inputs. -/
public theorem integral_gauss_add_boundary_eq_euler_of_smooth_material_triangles
    {M E V T EI EB VI VB : Type*} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (Module.finrank ℝ V = 2)]
    [Fintype T] [Fintype EI] [Fintype EB] [Fintype VI] [Fintype VB]
    (μ : Measure M) [IsFiniteMeasureOnCompacts μ] (X : M → E)
    (a : T → OpenPartialHomeomorph M Plane) (p : T → Plane → M)
    (hp : ∀ i, Measurable (p i)) (hInv : ∀ i, EqOn (p i) (a i).symm (a i).target)
    (F : T → Plane → E) (hF : ∀ i, ContDiff ℝ 3 (F i))
    (hImmersion : ∀ i, EqOn (F i) (X ∘ p i) (a i).target)
    (hμ : ∀ i,
      μ.restrict (a i).source = (volume.withDensity (coareaAreaDensity (F i) (a i).target)).map (p i))
    (q : T → Plane → Plane) (hq : ∀ i, ContDiff ℝ 2 (q i))
    (hqInj : ∀ i, InjOn (q i) standardCoordinateTriangle)
    (hImage : ∀ i, MapsTo (q i) standardCoordinateTriangle (a i).target)
    (hDisjoint : Pairwise (Disjoint on fun i ↦ (p i ∘ q i) '' interior standardCoordinateTriangle))
    (cut : Set M) (hCover : cut = ⋃ i, (p i ∘ q i) '' standardCoordinateTriangle)
    (B : T → Plane → Module.Basis (Fin 2) ℝ Plane) (P : T → Fin 2 → Plane → Plane)
    (hP : ∀ i j, ContDiff ℝ 2 (P i j))
    (hPVal : ∀ i, ∀ z ∈ q i '' standardCoordinateTriangle, ∀ j, P i j z = B i z j)
    (hFrame : ∀ i, ∀ z ∈ q i '' standardCoordinateTriangle,
      ∀ᶠ y in 𝓝 z, Orthonormal ℝ (fun j ↦ fderiv ℝ (F i) y (P i j y)))
    (hOrient : ∀ i, ∀ z ∈ standardCoordinateTriangle,
      0 < (B i (q i z)).det (fun j ↦ fderiv ℝ (q i) z (frame j)))
    (H : M → E) (A₂ : M → ℝ) (hHMeas : Measurable H) (hAMeas : Measurable A₂)
    (hHCont : ContinuousOn H cut) (hACont : ContinuousOn A₂ cut)
    (hH : ∀ i, ∀ z ∈ q i '' standardCoordinateTriangle,
      H (p i z) = chartMeanCurvatureVector (F i) frame z)
    (hA : ∀ i, ∀ z ∈ q i '' standardCoordinateTriangle,
      A₂ (p i z) = chartSecondFundamentalSq (F i) (Module.Basis.finTwoProd ℝ) z)
    (sides : T × Fin 3 ≃ (EI × Fin 2) ⊕ EB)
    (inside : EI → ℝ → M) (insideNormal : EI → ℝ → E)
    (boundary : EB → ℝ → M) (boundaryNormal : EB → ℝ → E)
    (hMaterialSeam : ∀ i j, EqOn (p i ∘ q i ∘ coordinateTriangleEdge j)
      (match sides (i,j) with
        | Sum.inl (e,k) => if k = 0 then inside e else fun t ↦ inside e (1-t)
        | Sum.inr e => boundary e) (Icc 0 1))
    (tail : EB → VB) (hTail : ∀ v : VB, ∃! e, tail e = v)
    (vertex : T × Fin 3 → VI ⊕ VB) (o : Orientation ℝ V (Fin 2)) :
    let σ (i : T) (j : Fin 3) := q i ∘ coordinateTriangleEdge j
    let γ (i : T) (j : Fin 3) := F i ∘ σ i j
    let U (i : T) (z : Plane) := fderiv ℝ (F i) z (P i 0 z)
    let W (i : T) (z : Plane) := fderiv ℝ (F i) z (P i 1 z)
    let n (i : T) (j : Fin 3) := orientedEdgeConormal (γ i j) (U i ∘ σ i j) (W i ∘ σ i j)
    let α (c : T × Fin 3) := angle (-(deriv (γ c.1 c.2) 1)) (deriv (γ c.1 (c.2+1)) 0)
    (∀ i j, EqOn (n i j) (match sides (i,j) with
      | Sum.inl (e,k) => if k = 0 then insideNormal e else fun t ↦ -insideNormal e (1-t)
      | Sum.inr e => boundaryNormal e) (Icc 0 1)) →
    (∀ v : VI, InteriorVertexFan (C := {c // vertex c = Sum.inl v}) o (fun c ↦ α c.1)) →
    (∀ v : VB, BoundaryVertexFan (C := {c // vertex c = Sum.inr v}) o (fun c ↦ α c.1)) →
    (∫ x in cut, (‖H x‖ ^ 2 - A₂ x) / 2 ∂μ) +
      (∑ e : EB, ∫ t in (0 : ℝ)..1, signedGeodesicEdgeDensity (X ∘ boundary e) (boundaryNormal e) t) =
      2 * Real.pi * ((Fintype.card VI : ℝ) + Fintype.card VB -
        Fintype.card EI - Fintype.card EB + Fintype.card T) := by
  intro σ γ U W n α hn hIntFan hBdFan
  let K (x : M) := (‖H x‖ ^ 2 - A₂ x) / 2
  have hKMeas : Measurable K := (hHMeas.norm.pow_const 2 |>.sub hAMeas).div_const _
  have hK : ContinuousOn K cut := ((hHCont.norm.pow 2).sub hACont).div_const _
  have hSide (i : T) (j : Fin 3) : EqOn (γ i j) (match sides (i,j) with
      | Sum.inl (e,k) => if k = 0 then X ∘ inside e else fun t ↦ (X ∘ inside e) (1-t)
      | Sum.inr e => X ∘ boundary e) (Icc 0 1) := by
    intro t ht
    have hChart := hImmersion i (hImage i (coordinateTriangleEdge_mem j ht))
    change F i (q i (coordinateTriangleEdge j t)) = _
    rw [hChart]
    have hEq := hMaterialSeam i j ht
    generalize sides (i,j) = side at *
    obtain ⟨e,k⟩ | e := side
    · by_cases hk : k = 0 <;> simpa only [hk, ite_true, ite_false, comp_apply] using congrArg X hEq
    · exact congrArg X hEq
  have hBasis : ⇑(Module.Basis.finTwoProd ℝ) = frame := by
    funext j
    fin_cases j <;> simp
  have hFace (i : T) :
      (∫ z in q i '' standardCoordinateTriangle, K (p i z) * surfaceDensity (F i) frame z) +
        (∑ j : Fin 3, ∫ t in (0 : ℝ)..1, signedGeodesicEdgeDensity (γ i j) (n i j) t) +
        (∑ j : Fin 3, (Real.pi - α (i,j))) = 2 * Real.pi := by
    have hRecon (z : Plane) (hz : z ∈ q i '' standardCoordinateTriangle) :
        K (p i z) = chartCurvatureNumerator (inducedChartMetric (F i)) z (B i z) := by
      have hOrtho : Orthonormal ℝ (fun j ↦ fderiv ℝ (F i) z (B i z j)) := by
        simpa only [hPVal i z hz] using (hFrame i z hz).self_of_nhds
      have h := chart_mean_sq_sub_secondFundamentalSq_eq_twice_intrinsic_curvature
        (hF i).contDiffAt (Module.Basis.finTwoProd ℝ) (B i z) hOrtho
      rw [← hA i z hz, hBasis, ← hH i z hz] at h
      dsimp only [K]
      linarith only [h]
    have hSet : MeasurableSet (q i '' standardCoordinateTriangle) :=
      (isCompact_standardCoordinateTriangle.image (hq i).continuous).isClosed.measurableSet
    rw [setIntegral_congr_fun hSet (fun z hz ↦ congrArg (· * surfaceDensity (F i) frame z) (hRecon z hz))]
    exact integral_gaussBonnet_curvedTriangle (hF i) (B i) (P i) (hP i)
      (q i) (hq i) (hqInj i) (hPVal i) (hFrame i) (hOrient i)
  have hResult := integral_gauss_add_boundary_eq_euler_of_material_triangles μ a p hp hInv F
    (fun i ↦ ((hF i).of_le (show (1 : ℕ∞ω) ≤ 3 by decide)).contDiffOn) hμ q
    (fun i ↦ ((hq i).differentiable (by decide)).differentiableOn)
    hImage hDisjoint cut hCover.subset (by rw [← hCover, Set.sdiff_self]; exact empty_subset _)
    K hKMeas (hCover ▸ hK) sides (fun e ↦ X ∘ inside e) insideNormal
    (fun e ↦ X ∘ boundary e) boundaryNormal γ n hSide hn tail hTail vertex α o hIntFan hBdFan hFace
  exact hResult

end LeanGeometry.Ilmanen1995
