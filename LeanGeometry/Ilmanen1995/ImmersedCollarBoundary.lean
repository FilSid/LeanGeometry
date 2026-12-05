module

public import LeanGeometry.Ilmanen1995.CollarBoundaryTrace
public import LeanGeometry.Ilmanen1995.PlanarImmersedGaussBonnet
public import LeanGeometry.Ilmanen1995.NonlinearBoundaryPeriod
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FinCases

/-! # Regularity of the material boundary paths in an immersed plane chart -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Function MeasureTheory Set
open scoped BigOperators ContDiff Topology

local notation "Plane" => ℝ × ℝ
local notation "Circle₁" => AddCircle (1 : ℝ)
local notation "Δ" => standardCoordinateTriangle
local notation "I" => Icc (0 : ℝ) 1
local notation "I°" => Ioo (0 : ℝ) 1

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The actual lift of the collar's zero section remains a regular C²
periodic curve after application of the single material immersion. -/
public theorem immersed_periodicCollar_zero_section_regular
    (o : V ≃L[ℝ] Plane) (e : OpenPartialHomeomorph V (Circle₁ × ℝ))
    (hZero : ∀ θ : Circle₁, (θ,0) ∈ e.target)
    (hAngle : ContDiffOn ℝ 1
      (fun x ↦ (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero) (e x).1 : ℂ))
      e.source)
    (hHeight : ContDiffOn ℝ 1 (fun x ↦ (e x).2) e.source)
    (hInv : ContDiffOn ℝ 2 (fun z : Plane ↦ e.symm ((z.1 : Circle₁),z.2))
      {z : Plane | ((z.1 : Circle₁),z.2) ∈ e.target})
    (X : Plane → E) (hX : ContDiff ℝ 2 X) (hImm : ∀ x, Injective (fderiv ℝ X x)) :
    let γ (t : ℝ) := X (o (e.symm ((t : Circle₁),0)))
    ContDiff ℝ 2 γ ∧ (∀ t, deriv γ t ≠ 0) ∧ Function.Periodic γ 1 := by
  intro γ
  let A (z : Plane) := e.symm ((z.1 : Circle₁),z.2)
  let W : Set Plane := {z | ((z.1 : Circle₁),z.2) ∈ e.target}
  let L (t : ℝ) : Plane := (t,0)
  have hOpen : IsOpen W := e.open_target.preimage
    (((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_fst).prodMk continuous_snd)
  have hL : ContDiff ℝ 2 L := contDiff_id.prodMk contDiff_const
  have hMem (t : ℝ) : L t ∈ W := hZero (t : Circle₁)
  have hOA : ContDiffOn ℝ 2 (o ∘ A) W :=
    o.contDiff.comp_contDiffOn hInv
  have hOAL : ContDiff ℝ 2 ((o ∘ A) ∘ L) :=
    contDiffOn_univ.mp (hOA.comp hL.contDiffOn (fun t _ ↦ hMem t))
  refine ⟨hX.comp hOAL, ?_, ?_⟩
  · intro t
    have hDet : orientedPlaneJacobian o A (L t) ≠ 0 :=
      realLift_periodicCollar_inverse_jacobian_ne_zero o e hAngle hHeight
        (hInv.of_le (by decide)) (hMem t)
    have hReg : Injective (fderiv ℝ (o ∘ A) (L t)) := by
      unfold orientedPlaneJacobian at hDet
      rw [Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not] at hDet
      exact LinearMap.ker_eq_bot.mp hDet
    have hA' := ((hOA (L t) (hMem t)).contDiffAt (hOpen.mem_nhds (hMem t))).differentiableAt
      (by decide : (2 : ℕ∞ω) ≠ 0)
    have hL' : HasDerivAt L (1,0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ))
    have hDer := (hX.differentiable (by decide) (o (A (L t)))).hasFDerivAt.comp_hasDerivAt t
      (hA'.hasFDerivAt.comp_hasDerivAt t hL')
    change deriv (X ∘ (o ∘ A) ∘ L) t ≠ 0
    rw [hDer.deriv]
    intro h
    have h0 : fderiv ℝ (o ∘ A) (L t) (1,0) = 0 :=
      hImm (o (A (L t))) (h.trans (map_zero _).symm)
    have h1 : ((1,0) : Plane) = 0 := hReg (h0.trans (map_zero _).symm)
    exact one_ne_zero (congrArg Prod.fst h1)
  · intro t
    change X (o (e.symm (((t+1 : ℝ) : Circle₁),0))) =
      X (o (e.symm ((t : Circle₁),0)))
    rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]

private theorem coordinateEdge_velocity_nonzero (j : Fin 3) : coordinateTriangleEdgeVelocity j ≠ 0 := by
  intro h
  fin_cases j
  · exact one_ne_zero (congrArg Prod.fst h)
  · exact neg_ne_zero.mpr one_ne_zero (congrArg Prod.fst h)
  · exact neg_ne_zero.mpr one_ne_zero (congrArg Prod.snd h)

/-- An actual face side is a regular immersed C² curve on its physical
closed interval, even when the face chart is only defined smoothly
near the closed parameter triangle. -/
public theorem immersed_chart_side_regular
    (Q : Plane → V) {U : Set Plane} (hU : IsOpen U) (hTriangle : Δ ⊆ U)
    (hQ : ContDiffOn ℝ 2 Q U) (hReg : ∀ z ∈ Δ, Injective (fderiv ℝ Q z))
    (o : V ≃L[ℝ] Plane) (X : Plane → E) (hX : ContDiff ℝ 2 X)
    (hImm : ∀ x, Injective (fderiv ℝ X x)) (j : Fin 3) :
    let γ := X ∘ o ∘ Q ∘ coordinateTriangleEdge j
    (∀ t ∈ I, ContDiffAt ℝ 2 γ t) ∧ ∀ t ∈ I, deriv γ t ≠ 0 := by
  intro γ
  have hEdge : ContDiff ℝ 2 (coordinateTriangleEdge j) := by
    fin_cases j <;> simp [coordinateTriangleEdge] <;> fun_prop
  have hAt (t : ℝ) (ht : t ∈ I) : ContDiffAt ℝ 2 Q (coordinateTriangleEdge j t) :=
    (hQ _ (hTriangle (coordinateTriangleEdge_mem j ht))).contDiffAt
      (hU.mem_nhds (hTriangle (coordinateTriangleEdge_mem j ht)))
  refine ⟨fun t ht ↦ hX.contDiffAt.comp t (o.contDiff.contDiffAt.comp t
    ((hAt t ht).comp t hEdge.contDiffAt)), ?_⟩
  intro t ht
  let z := coordinateTriangleEdge j t
  have hD := (hX.differentiable (by decide) (o (Q z))).hasFDerivAt.comp_hasDerivAt t
    (o.hasFDerivAt.comp_hasDerivAt t
      (((hAt t ht).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_coordinateTriangleEdge j t)))
  change deriv (X ∘ o ∘ Q ∘ coordinateTriangleEdge j) t ≠ 0
  rw [hD.deriv]
  intro h
  have h1 : o (fderiv ℝ Q z (coordinateTriangleEdgeVelocity j)) = 0 :=
    hImm _ (h.trans (map_zero _).symm)
  have h2 : fderiv ℝ Q z (coordinateTriangleEdgeVelocity j) = 0 :=
    o.injective (h1.trans (map_zero o).symm)
  have h3 : coordinateTriangleEdgeVelocity j = 0 :=
    hReg z (coordinateTriangleEdge_mem j ht) (h2.trans (map_zero _).symm)
  exact coordinateEdge_velocity_nonzero j h3

/-- The exact outer sides of all refined collar triangles integrate
to the actual zero-section arclength curvature, in the direction
induced by the positive material orientation. The chord subdivision
may be nonuniform, and the angular parameter need not be affine. -/
public theorem integral_immersed_periodicCollar_outer_sides_eq_zero_section
    (o : V ≃L[ℝ] Plane) (e : OpenPartialHomeomorph V (Circle₁ × ℝ))
    (hZero : ∀ θ : Circle₁, (θ,0) ∈ e.target)
    (hAngle : ContDiffOn ℝ 1
      (fun x ↦ (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero) (e x).1 : ℂ))
      e.source)
    (hHeight : ContDiffOn ℝ 1 (fun x ↦ (e x).2) e.source)
    (hInv : ContDiffOn ℝ 2 (fun z : Plane ↦ e.symm ((z.1 : Circle₁),z.2))
      {z : Plane | ((z.1 : Circle₁),z.2) ∈ e.target})
    (X : Plane → E) (hX₃ : ContDiff ℝ 3 X) (hImm : ∀ x, Injective (fderiv ℝ X x))
    {m : ℕ} (nodes : Fin (m+1) → ℝ) (hNodes : StrictMono nodes)
    (p q : Fin m → V) (r : Fin m → ℕ) (f : ∀ i, Fin (r i+1) → ℝ)
    (hf : ∀ i, StrictMono (f i) ∧ f i 0 = 0 ∧ f i (Fin.last (r i)) = 1)
    (θ : Fin m → V → ℝ)
    (hθ : ∀ i, ContinuousOn (θ i ∘ lineMap (p i) (q i)) I ∧
      StrictMonoOn (θ i ∘ lineMap (p i) (q i)) I ∧
      θ i (p i) = nodes i.castSucc ∧ θ i (q i) = nodes i.succ ∧
      ∀ t ∈ I, ((θ i (lineMap (p i) (q i) t) : ℝ) : Circle₁) = (e (lineMap (p i) (q i) t)).1) :
    let u (i : Fin m) (j : Fin (r i)) := lineMap (p i) (q i) (f i j.castSucc)
    let v (i : Fin m) (j : Fin (r i)) := lineMap (p i) (q i) (f i j.succ)
    let face (i : Fin m) (j : Fin (r i)) :=
      orientPeriodicCollarChart o e (periodicCollarBandFace e (u i j) (v i j) true)
    let side := (periodicCollarOrientationSidePerm o e).symm 0
    let edge (i : Fin m) (j : Fin (r i)) := o ∘ face i j ∘ coordinateTriangleEdge side
    let z (t : ℝ) := o (e.symm ((t : Circle₁),0))
    let J := orientedPlaneJacobian o (fun w : Plane ↦ e.symm ((w.1 : Circle₁),w.2)) 0
    (∀ i j, ∃ U, IsOpen U ∧ Δ ⊆ U ∧ ContDiffOn ℝ 2 (face i j) U ∧
      ∀ x ∈ Δ, Injective (fderiv ℝ (face i j) x)) →
    (∑ i : Fin m, ∑ j : Fin (r i), ∫ t in (0 : ℝ)..1,
      signedGeodesicEdgeDensity (X ∘ edge i j) (planarImmersionPathConormal X (edge i j)) t) =
      (if 0 < J then (-1 : ℝ) else 1) *
        ∫ t in (nodes 0)..(nodes (Fin.last m)),
          signedGeodesicEdgeDensity (X ∘ z) (planarImmersionPathConormal X z) t := by
  intro u v face side edge z J hFace
  classical
  have hX : ContDiff ℝ 2 X := hX₃.of_le (by decide)
  let reverse := decide (0 < J)
  let sub (i : Fin m) (j : Fin (r i+1)) := θ i (lineMap (p i) (q i) (f i j))
  let φ (i : Fin m) (j : Fin (r i)) (s : ℝ) :=
    θ i (lineMap (u i j) (v i j) (1-periodicCollarOrientationSideParameter o e s))
  have hData (i : Fin m) :=
    periodicCollar_refined_outer_angle_nodes o e (p i) (q i) (f i) (hf i).1 (hf i).2.1
      (hf i).2.2 (θ i) (hθ i).1 (hθ i).2.1 (hθ i).2.2.2.2
  have hSub (i : Fin m) : StrictMono (sub i) := (hData i).1
  have hSubEnds (i : Fin m) :
      sub i 0 = nodes i.castSucc ∧ sub i (Fin.last (r i)) = nodes i.succ :=
    ⟨(hData i).2.1.trans (hθ i).2.2.1,(hData i).2.2.1.trans (hθ i).2.2.2.1⟩
  have hC (i : Fin m) (j : Fin (r i)) : ContinuousOn (φ i j) I :=
    ((hData i).2.2.2 j).2.1
  have hPhase (i : Fin m) (j : Fin (r i)) :
      (if 0 < J then StrictAntiOn (φ i j) I ∧ φ i j 0 = sub i j.succ ∧ φ i j 1 = sub i j.castSucc
        else StrictMonoOn (φ i j) I ∧ φ i j 0 = sub i j.castSucc ∧ φ i j 1 = sub i j.succ) :=
    ((hData i).2.2.2 j).2.2
  have hM (i : Fin m) (j : Fin (r i)) :
      if reverse then StrictAntiOn (φ i j) I else StrictMonoOn (φ i j) I := by
    simp only [reverse, decide_eq_true_eq]
    by_cases hj : 0 < J
    · rw [ite_eq_left hj]
      have h := hPhase i j
      rw [ite_eq_left hj] at h
      exact h.1
    · rw [ite_eq_right hj]
      have h := hPhase i j
      rw [ite_eq_right hj] at h
      exact h.1
  have hEnds (i : Fin m) (j : Fin (r i)) :
      if reverse then φ i j 0 = sub i j.succ ∧ φ i j 1 = sub i j.castSucc
      else φ i j 0 = sub i j.castSucc ∧ φ i j 1 = sub i j.succ := by
    simp only [reverse, decide_eq_true_eq]
    by_cases hj : 0 < J
    · rw [ite_eq_left hj]
      have h := hPhase i j
      rw [ite_eq_left hj] at h
      exact h.2
    · rw [ite_eq_right hj]
      have h := hPhase i j
      rw [ite_eq_right hj] at h
      exact h.2
  have hPath (i : Fin m) (j : Fin (r i)) : EqOn (edge i j) (z ∘ φ i j) I° := by
    intro s hs
    exact congrArg o (((hData i).2.2.2 j).1 (Ioo_subset_Icc_self hs))
  have hRegular (i : Fin m) (j : Fin (r i)) :
      (∀ t ∈ I, ContDiffAt ℝ 2 (X ∘ edge i j) t) ∧ ∀ t ∈ I, deriv (X ∘ edge i j) t ≠ 0 := by
    obtain ⟨U,hU,hT,hQ,hReg⟩ := hFace i j
    exact immersed_chart_side_regular (face i j) hU hT hQ hReg o X hX hImm side
  have hSmooth (i : Fin m) (j : Fin (r i)) : ContDiffOn ℝ 2 (X ∘ edge i j) I° :=
    fun t ht ↦ ((hRegular i j).1 t (Ioo_subset_Icc_self ht)).contDiffWithinAt
  have hSpeed (i : Fin m) (j : Fin (r i)) (t : ℝ) (ht : t ∈ I°) : deriv (X ∘ edge i j) t ≠ 0 :=
    (hRegular i j).2 t (Ioo_subset_Icc_self ht)
  obtain ⟨hG,hGV,_⟩ :=
    immersed_periodicCollar_zero_section_regular o e hZero hAngle hHeight hInv X hX hImm
  have hzC : Continuous z := by
    have hL : ContDiff ℝ 2 (fun t : ℝ ↦ (t,(0 : ℝ))) := contDiff_id.prodMk contDiff_const
    exact (o.contDiff.comp (contDiffOn_univ.mp
      (hInv.comp hL.contDiffOn (fun t _ ↦ hZero (t : Circle₁)))) : ContDiff ℝ 2 z).continuous
  let B (i : Fin 2) (x : Plane) := fderiv ℝ X x (chartGramSchmidtFrame X i x)
  have hBC (i : Fin 2) : Continuous (B i) :=
    (hX.continuous_fderiv (by decide)).clm_apply (contDiffOn_univ.mp
      (contDiffOn_chartGramSchmidtFrame isOpen_univ
        hX₃.contDiffOn (fun x _ ↦ hImm x) i)).continuous
  have hγ : ContDiff ℝ 2 (X ∘ z) := hG
  have hVel (t : ℝ) : deriv (X ∘ z) t ≠ 0 := hGV t
  have hNC : ContinuousOn (planarImmersionPathConormal X z) (univ : Set ℝ) :=
    continuousOn_orientedEdgeConormal_of_regular isOpen_univ hγ.contDiffOn (fun t _ ↦ hVel t)
      ((hBC 0).comp hzC).continuousOn ((hBC 1).comp hzC).continuousOn
  have hInt : IntervalIntegrable
      (signedGeodesicEdgeDensity (X ∘ z) (planarImmersionPathConormal X z)) volume
      (nodes 0) (nodes (Fin.last m)) :=
    intervalIntegrable_signedGeodesicEdgeDensity_of_regular isOpen_univ (subset_univ _)
      hγ.contDiffOn (fun t _ ↦ hVel t) (hNC.mono (subset_univ _))
  have hCurve (i : Fin m) (j : Fin (r i)) : EqOn (X ∘ edge i j) ((X ∘ z) ∘ φ i j) I° :=
    fun t ht ↦ congrArg X (hPath i j ht)
  have hNorm (i : Fin m) (j : Fin (r i)) :
      EqOn (planarImmersionPathConormal X (edge i j))
        (fun t ↦ (if reverse then (-1 : ℝ) else 1) • planarImmersionPathConormal X z (φ i j t)) I° := by
    exact orientedEdgeConormal_monotone_reparam zero_lt_one (hSub i j.castSucc_lt_succ)
      reverse (hC i j) (hM i j) (hEnds i j) (hSmooth i j) hγ.contDiffOn
      (hSpeed i j) (fun t _ ↦ hVel t) (hCurve i j)
      (fun t ht ↦ congrArg (B 0) (hPath i j ht)) (fun t ht ↦ congrArg (B 1) (hPath i j ht))
  simpa only [reverse, decide_eq_true_eq] using
    sum_integral_signedGeodesicEdgeDensity_eq_period_of_monotone_refinement
      (X ∘ z) (planarImmersionPathConormal X z) nodes hNodes hγ.contDiffOn
      (fun t _ ↦ hVel t) hInt r sub hSub hSubEnds reverse
      (fun i j ↦ X ∘ edge i j) (fun i j ↦ planarImmersionPathConormal X (edge i j)) φ
      hC hM hEnds hSmooth hSpeed hCurve hNorm

end LeanGeometry.Ilmanen1995
