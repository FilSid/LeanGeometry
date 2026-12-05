module

public import LeanGeometry.Ilmanen1995.ImmersedCollarBoundary
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Shared-edge Gauss–Bonnet with the actual zero-section integral -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Function InnerProductGeometry MeasureTheory Set
open scoped BigOperators ContDiff InnerProductSpace

local notation "Plane" => ℝ × ℝ
local notation "Circle₁" => AddCircle (1 : ℝ)
local notation "Δ" => standardCoordinateTriangle
local notation "I" => Icc (0 : ℝ) 1
local notation "std" => Module.Basis.finTwoProd ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {V E T EI EB VI VB : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype T] [Fintype EI] [Fintype EB] [Fintype VI] [Fintype VB]

/-- The planar shared-edge Gauss–Bonnet equality with the sum of its
true external sides replaced by the integral on the zero section of
the collar. The external index and paths identify the mesh's actual
boundary sides with the refined upper collar sides. All conormals,
the induced area and the boundary period integral are computed from
the common immersion. The two vertex sum conditions are still inputs. -/
public theorem integral_planarImmersion_gauss_add_collarPeriod_eq_euler
    (o : V ≃L[ℝ] Plane) (e : OpenPartialHomeomorph V (Circle₁ × ℝ))
    (hZero : ∀ θ : Circle₁, (θ,0) ∈ e.target)
    (hAngle : ContDiffOn ℝ 1
      (fun x ↦ (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero) (e x).1 : ℂ))
      e.source)
    (hHeight : ContDiffOn ℝ 1 (fun x ↦ (e x).2) e.source)
    (hInv : ContDiffOn ℝ 2 (fun z : Plane ↦ e.symm ((z.1 : Circle₁),z.2))
      {z : Plane | ((z.1 : Circle₁),z.2) ∈ e.target})
    (X : Plane → E) (hX : ContDiff ℝ 3 X) (hImm : ∀ x, Injective (fderiv ℝ X x))
    {m : ℕ} (nodes : Fin (m+1) → ℝ) (hNodes : StrictMono nodes)
    (p q : Fin m → V) (r : Fin m → ℕ) (f : ∀ i, Fin (r i+1) → ℝ)
    (hf : ∀ i, StrictMono (f i) ∧ f i 0 = 0 ∧ f i (Fin.last (r i)) = 1)
    (θ : Fin m → V → ℝ)
    (hθ : ∀ i, ContinuousOn (θ i ∘ lineMap (p i) (q i)) I ∧
      StrictMonoOn (θ i ∘ lineMap (p i) (q i)) I ∧
      θ i (p i) = nodes i.castSucc ∧ θ i (q i) = nodes i.succ ∧
      ∀ t ∈ I, ((θ i (lineMap (p i) (q i) t) : ℝ) : Circle₁) = (e (lineMap (p i) (q i) t)).1)
    (param : T → Plane → Plane) (hParam : ∀ i, ContDiff ℝ 2 (param i))
    (hInj : ∀ i, InjOn (param i) Δ)
    (hPos : ∀ i, ∀ z ∈ Δ, 0 < (std).det (fun j ↦ fderiv ℝ (param i) z (frame j)))
    (hDisjoint : Pairwise (Disjoint on fun i ↦ param i '' interior Δ))
    (cut : Set Plane) (hInside : cut ⊆ ⋃ i, param i '' Δ)
    (hRemoved : (⋃ i, param i '' Δ) \ cut ⊆ ⋃ i, param i '' frontier Δ)
    (sides : T × Fin 3 ≃ (EI × Fin 2) ⊕ EB) (outer : (Σ i, Fin (r i)) ≃ EB)
    (tail : EB → VB) (hTail : ∀ v : VB, ∃! e, tail e = v)
    (vertex : T × Fin 3 → VI ⊕ VB) :
    let u (i : Fin m) (j : Fin (r i)) := lineMap (p i) (q i) (f i j.castSucc)
    let v (i : Fin m) (j : Fin (r i)) := lineMap (p i) (q i) (f i j.succ)
    let face (i : Fin m) (j : Fin (r i)) :=
      orientPeriodicCollarChart o e (periodicCollarBandFace e (u i j) (v i j) true)
    let side := (periodicCollarOrientationSidePerm o e).symm 0
    let outerEdge (i : Fin m) (j : Fin (r i)) := o ∘ face i j ∘ coordinateTriangleEdge side
    let z (s : ℝ) := o (e.symm ((s : Circle₁),0))
    let J := orientedPlaneJacobian o (fun w : Plane ↦ e.symm ((w.1 : Circle₁),w.2)) 0
    let edge (c : T × Fin 3) := param c.1 ∘ coordinateTriangleEdge c.2
    let angles (c : T × Fin 3) := angle (-(deriv (X ∘ edge c) 1)) (deriv (X ∘ edge (c.1,c.2+1)) 0)
    (∀ i j, ∃ U, IsOpen U ∧ Δ ⊆ U ∧ ContDiffOn ℝ 2 (face i j) U ∧
      ∀ x ∈ Δ, Injective (fderiv ℝ (face i j) x)) →
    (∀ i j, EqOn (edge (sides.symm (Sum.inr (outer ⟨i,j⟩)))) (outerEdge i j) I) →
    (∀ a : EI,
      EqOn (edge (sides.symm (Sum.inl (a,1)))) (fun t ↦ edge (sides.symm (Sum.inl (a,0))) (1-t)) I) →
    (∀ v : VI, vertexAngleSum vertex angles (Sum.inl v) = 2 * Real.pi) →
    (∀ v : VB, vertexAngleSum vertex angles (Sum.inr v) = Real.pi) →
    (∫ x in cut, planarImmersionGaussCurvature X x ∂(volume.withDensity (coareaAreaDensity X univ))) +
      (∫ t in (nodes 0)..(nodes (Fin.last m)),
        signedGeodesicEdgeDensity (X ∘ z)
          (fun t ↦ (if 0 < J then (-1 : ℝ) else 1) • planarImmersionPathConormal X z t) t) =
      2 * Real.pi * ((Fintype.card VI : ℝ) + Fintype.card VB -
        Fintype.card EI - Fintype.card EB + Fintype.card T) := by
  intro u v face side outerEdge z J edge angles hFace hBoundary hSeam hIntFan hBdFan
  have hGB := integral_planarImmersion_gauss_add_edges_eq_euler X hX hImm param hParam hInj hPos
    hDisjoint cut hInside hRemoved sides tail hTail vertex hSeam hIntFan hBdFan
  let path (b : EB) := edge (sides.symm (Sum.inr b))
  let term (b : EB) := ∫ t in (0 : ℝ)..1,
    signedGeodesicEdgeDensity (X ∘ path b) (planarImmersionPathConormal X (path b)) t
  have hSum : (∑ b, term b) =
      (if 0 < J then (-1 : ℝ) else 1) *
        ∫ t in (nodes 0)..(nodes (Fin.last m)),
          signedGeodesicEdgeDensity (X ∘ z) (planarImmersionPathConormal X z) t := by
    calc
      (∑ b, term b) = ∑ ij : Σ i, Fin (r i), term (outer ij) := (outer.sum_comp term).symm
      _ = ∑ i : Fin m, ∑ j : Fin (r i), ∫ t in (0 : ℝ)..1,
          signedGeodesicEdgeDensity (X ∘ outerEdge i j) (planarImmersionPathConormal X (outerEdge i j)) t := by
        rw [Fintype.sum_sigma]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          integral_planarImmersionPath_geodesic_eq_of_eqOn X (hBoundary i j)
      _ = _ := integral_immersed_periodicCollar_outer_sides_eq_zero_section
        o e hZero hAngle hHeight hInv X hX hImm nodes hNodes p q r f hf θ hθ hFace
  change (∫ x in cut, planarImmersionGaussCurvature X x ∂(volume.withDensity (coareaAreaDensity X univ))) +
    (∑ b, term b) = _ at hGB
  rw [hSum] at hGB
  simp only [signedGeodesicEdgeDensity,geodesicCurvature,real_inner_smul_right,mul_assoc,
    intervalIntegral.integral_const_mul] at ⊢ hGB
  exact hGB

end LeanGeometry.Ilmanen1995
