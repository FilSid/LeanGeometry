module

public import LeanGeometry.Topology.TorusDirection
public import LeanGeometry.Bridges.Kahler.HolomorphicFlowGenerator
public import Mathlib.Geometry.Manifold.Algebra.SMul
public import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! # Smoothness of holomorphic torus actions

Apply the real flow theorem to each basis direction, then compose these
flows. This gives joint smoothness in exponential coordinates and a single
real linear map at each point computing the chart velocities in all
directions. For an abelian Lie group the local logarithm transfers the
result to the smooth structure of the group itself.
-/

public section
namespace LeanGeometry.Kahler

open KAWA IsManifold Multiplicative Filter
open scoped Manifold ContDiff Topology

section Flow

variable (X : Type*) [TopologicalSpace X] {G : Type*} [TopologicalSpace G] [Group G]
    [MulAction G X] [ContinuousSMul G X] {k : ℕ}

/-- The real flow induced by a specified direction in circle coordinates. -/
@[expose] noncomputable def torusFlow (e : G ≃ₜ* (Fin k → Circle)) (ξ : Fin k → ℝ) :
    Flow ℝ X where
  toFun t x := e.symm (torusOneParameter ξ (ofAdd t)) • x
  cont' := (e.symm.continuous.comp ((torusOneParameter ξ).continuous.comp
    (continuous_ofAdd.comp continuous_fst))).smul continuous_snd
  map_add' s t x := by rw [ofAdd_add, map_mul, map_mul, mul_smul]
  map_zero' x := by rw [ofAdd_zero, map_one, map_one, one_smul]

@[simp] theorem torusFlow_apply (e : G ≃ₜ* (Fin k → Circle)) (ξ : Fin k → ℝ) (t : ℝ) (x : X) :
    torusFlow X e ξ t x = e.symm (torusOneParameter ξ (ofAdd t)) • x := rfl

end Flow

variable {n k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X]
    {G : Type*} [TopologicalSpace G] [Group G] [MulAction G X] [ContinuousSMul G X]

local notation "V" => (Fin n → ℂ)
local notation "M" => 𝓘(ℂ, V)
local notation "J" => 𝓘(ℝ, V)

private theorem contMDiff_parameter_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (π : F → G) (hc : Continuous π)
    (h0 : π 0 = 1) (ha : ∀ v w, π (v + w) = π v * π w)
    (hh : ∀ g : G, ContMDiff M M ω (fun x : X ↦ g • x)) :
    ContMDiff (𝓘(ℝ, F).prod J) J ∞ (fun p : F × X ↦ π p.1 • p.2) := by
  have hr (v : F) : ContMDiff (𝓘(ℝ).prod J) J ∞
      (fun p : ℝ × X ↦ π (p.1 • v) • p.2) := by
    let Φ : Flow ℝ X := {
      toFun := fun t x ↦ π (t • v) • x
      cont' := (hc.comp (continuous_fst.smul continuous_const)).smul continuous_snd
      map_add' := fun s t x ↦ by rw [add_smul, ha, mul_smul]
      map_zero' := fun x ↦ by rw [zero_smul, h0, one_smul] }
    have h := contMDiff_of_holomorphic_flow Φ (fun t ↦ hh (π (t • v)))
    have hs : ContMDiff (𝓘(ℝ).prod J) (realEuclideanModel n) ∞ (@Prod.snd ℝ X) := by
      rw [realEuclideanModel, ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_right]
      exact contMDiff_snd
    have h' := h.comp (contMDiff_fst.prodMk hs)
    rw [realEuclideanModel, ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_right] at h'
    exact h'
  let b := Module.finBasis ℝ F
  have hs (s : Finset (Fin (Module.finrank ℝ F))) :
      ContMDiff (𝓘(ℝ, F).prod J) J ∞
        (fun p : F × X ↦ π (∑ i ∈ s, b.repr p.1 i • b i) • p.2) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, h0, one_smul]
      exact contMDiff_snd
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi, ha, mul_smul]
      have hcoord : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ (b.coord i) :=
        (b.coord i).toContinuousLinearMap.contDiff.contMDiff
      exact (hr (b i)).comp ((hcoord.comp contMDiff_fst).prodMk ih)
  simpa only [b.sum_repr] using hs Finset.univ

/-- A continuous torus action by holomorphic maps is jointly smooth in angular
coordinates, including for a zero-dimensional torus. -/
theorem contMDiff_torus_smul (e : G ≃ₜ* (Fin k → Circle))
    (hh : ∀ g : G, ContMDiff M M ω (fun x : X ↦ g • x)) :
    ContMDiff (𝓘(ℝ, Fin k → ℝ).prod J) J ∞
      (fun p : (Fin k → ℝ) × X ↦ e.symm (fun i ↦ Circle.exp (p.1 i)) • p.2) := by
  refine contMDiff_parameter_smul (fun v : Fin k → ℝ ↦ e.symm (fun i ↦ Circle.exp (v i)))
    (e.symm.continuous.comp (continuous_pi fun i ↦ Circle.exp.continuous.comp
      (continuous_apply i))) ?_ ?_ hh
  · change e.symm (fun _ ↦ Circle.exp 0) = 1
    rw [Circle.exp_zero]
    exact map_one e.symm
  · intro v w
    rw [← map_mul]
    exact congrArg e.symm (funext fun i ↦ Circle.exp_add (v i) (w i))

/-- The derivative of the chart orbit map at zero computes the velocity of
every real one-parameter subgroup, linearly in its angular velocities. -/
theorem hasDerivAt_torus_smul (e : G ≃ₜ* (Fin k → Circle))
    (hh : ∀ g : G, ContMDiff M M ω (fun x : X ↦ g • x))
    (q : Chart n X) {x : X} (hx : x ∈ q.val.source) (ξ : Fin k → ℝ) :
    HasDerivAt (fun t : ℝ ↦ q.val (e.symm (torusOneParameter ξ (ofAdd t)) • x))
      (fderiv ℝ (fun v : Fin k → ℝ ↦ q.val (e.symm (fun i ↦ Circle.exp (v i)) • x)) 0 ξ) 0 := by
  let : IsManifold J ∞ X := real_smooth_manifold
  let F := fun v : Fin k → ℝ ↦ e.symm (fun i ↦ Circle.exp (v i)) • x
  have hF : ContMDiff 𝓘(ℝ, Fin k → ℝ) J ∞ F :=
    (contMDiff_torus_smul e hh).comp (contMDiff_id.prodMk (contMDiff_const (c := x)))
  have h0 : F 0 ∈ q.val.source := by
    change e.symm (fun _ ↦ Circle.exp 0) • x ∈ _
    rw [Circle.exp_zero, show (fun _ : Fin k ↦ (1 : Circle)) = 1 from rfl, map_one, one_smul]
    exact hx
  have hq := contMDiffAt_of_mem_maximalAtlas (subset_maximalAtlas (I := J) (n := ∞) q.property) h0
  have hd := (contMDiffAt_iff_contDiffAt.mp (hq.comp 0 (hF 0))).differentiableAt (by simp)
  have hr := (hasDerivAt_id' (0 : ℝ)).smul_const ξ
  rw [one_smul] at hr
  have h := hd.hasFDerivAt
  rw [← zero_smul ℝ ξ] at h
  have h' := h.comp_hasDerivAt 0 hr
  rw [zero_smul] at h'
  exact h'

/-- The linear map from angular velocities to velocities in a holomorphic chart.
Its geometric interpretation is on the target of the chart. -/
@[expose] noncomputable def torusGenerator (e : G ≃ₜ* (Fin k → Circle)) (q : Chart n X)
    (z : V) : (Fin k → ℝ) →L[ℝ] V :=
  fderiv ℝ (fun v : Fin k → ℝ ↦ q.val (e.symm (fun i ↦ Circle.exp (v i)) • q.val.symm z)) 0

/-- The generators in all torus directions are holomorphic vector fields,
and the corresponding real flows integrate them at every time. -/
theorem torusGenerator_spec (e : G ≃ₜ* (Fin k → Circle))
    (hh : ∀ g : G, ContMDiff M M ω (fun x : X ↦ g • x)) (ξ : Fin k → ℝ) :
    IsSmoothChartField (fun (q : Chart n X) z ↦ torusGenerator e q z ξ) ∧
      (∀ (q : Chart n X) z, z ∈ q.val.target →
        ContDiffAt ℂ ω (fun y ↦ torusGenerator e q y ξ) z) ∧
      ∀ (x : X) (t : ℝ) (q : Chart n X), torusFlow X e ξ t x ∈ q.val.source →
        HasDerivAt (fun s ↦ q.val (torusFlow X e ξ s x))
          (torusGenerator e q (q.val (torusFlow X e ξ t x)) ξ) t := by
  obtain ⟨η, hη, ha, hd⟩ := exists_holomorphic_flow_generator (torusFlow X e ξ)
    (fun t ↦ hh (e.symm (torusOneParameter ξ (ofAdd t))))
  have he (q : Chart n X) (z : V) (hz : z ∈ q.val.target) :
      torusGenerator e q z ξ = η q z := by
    have h := hd (q.val.symm z) 0 q (by rw [Flow.map_zero_apply]; exact q.val.map_target hz)
    rw [Flow.map_zero_apply, q.val.right_inv hz] at h
    exact (hasDerivAt_torus_smul e hh q (q.val.map_target hz) ξ).unique h
  have hm (q : Chart n X) (z : V) (hz : z ∈ q.val.target) :
      ContDiffAt ℂ ω (fun y ↦ torusGenerator e q y ξ) z :=
    (ha q z hz).congr_of_eventuallyEq ((q.val.open_target.eventually_mem hz).mono (he q))
  refine ⟨⟨fun q z hz ↦ ((hm q z hz).of_le (m := ∞) (by simp)).restrict_scalars ℝ,
    ?_⟩, hm, ?_⟩
  · intro q r z hz hr
    rw [he q z hz, he r _ (r.val.map_source hr), hη.change q r z hz hr]
  · intro x t q hx
    rw [he q _ (q.val.map_source hx)]
    exact hd x t q hx

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- A continuous action of a finite-dimensional abelian Lie group by
holomorphic maps is smooth. Compactness and connectedness are unnecessary. -/
theorem contMDiffSMul_of_holomorphic {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H G] [LieGroup I ∞ G]
    [IsMulCommutative G] [T2Space G]
    (hh : ∀ g : G, ContMDiff M M ω (fun x : X ↦ g • x)) :
    ContMDiffSMul I J ∞ G X := by
  let : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
  let : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have he := contMDiff_parameter_smul (lieExp (I := I) (G := G))
    contMDiff_lieExp.continuous lieExp_zero TauCeti.lieExp_add hh
  have hs (g : G) : ContMDiff J J ∞ (fun x : X ↦ g • x) := by
    intro x
    obtain ⟨hc, hd⟩ := contMDiffAt_iff.mp (hh g x)
    exact contMDiffAt_iff.mpr ⟨hc, (hd.of_le (m := ∞) (by simp)).restrict_scalars ℝ⟩
  constructor
  rintro ⟨g, x⟩
  let A : G × X → G := fun p ↦ p.1 * g⁻¹
  have hA : ContMDiffAt (I.prod J) I ∞ A (g, x) :=
    contMDiffAt_fst.mul contMDiffAt_const
  have h1 : A (g, x) = 1 := mul_inv_cancel g
  have hl := contMDiffAt_lieLog_one (I := I) (G := G)
  have hi := eventually_lieExp_lieLog (I := I) (G := G)
  rw [← h1] at hl hi
  have h := (hl.comp (g, x) hA).prodMk ((hs g).comp contMDiff_snd (g, x))
  apply ((he _).comp (g, x) h).congr_of_eventuallyEq
  filter_upwards [hA.continuousAt.eventually hi] with p hp
  change p.1 • p.2 = lieExp (lieLog (I := I) (A p)) • g • p.2
  rw [hp, ← mul_smul, show A p * g = p.1 from inv_mul_cancel_right p.1 g]

end LeanGeometry.Kahler
