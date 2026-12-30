module

public import LeanGeometry.Bridges.Kahler.ShrinkerTorusSmooth
public import LeanGeometry.Geometry.Kahler.FlowPairing
import LeanGeometry.Bridges.Kahler.ShrinkerKillingClosureVariation
import LeanGeometry.Bridges.Kahler.CompleteGradientFlow
import LeanGeometry.Geometry.Kahler.FlowVariation
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! # Linearization of a holomorphic torus action at a fixed point

Differentiate the holomorphic generators in the preferred chart. For
directions fixing p the resulting operators are the velocities of the
tangent action at p. In particular they commute, and preserving the
Kähler pairing makes them infinitesimally symplectic.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter Multiplicative
open scoped Manifold ContDiff Topology

attribute [local instance] KAWA.real_smooth_manifold

variable {n k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X]
    {G : Type*} [TopologicalSpace G] [Group G] [MulAction G X] [ContinuousSMul G X]
local notation "V" => (Fin n → ℂ)
local notation "IC" => 𝓘(ℂ, V)
local notation "J" => 𝓘(ℝ, V)

variable (e : G ≃ₜ* (Fin k → Circle))
    (hh : ∀ g : G, ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω (fun x : X ↦ g • x))
    (p : X) (H : Submodule ℝ (Fin k → ℝ))

/-- Complex derivatives of the infinitesimal fields, linear over the
real space of angular velocities. -/
@[expose] noncomputable def torusLinearization : H →L[ℝ] (V →L[ℂ] V) := by
  let q := achart V p
  let z := q.val p
  let F (ξ : H) (y : V) := torusGenerator e q y ξ.val
  have hz : z ∈ q.val.target := q.val.map_source (mem_chart_source _ _)
  have hd (ξ : H) : DifferentiableAt ℂ (F ξ) z :=
    ((torusGenerator_spec e hh ξ.val).2.1 q z hz).differentiableAt (by simp)
  let A : H →ₗ[ℝ] (V →L[ℂ] V) := {
    toFun := fun ξ ↦ fderiv ℂ (F ξ) z
    map_add' := by
      intro ξ η
      have he : F (ξ + η) = F ξ + F η := funext fun y ↦ map_add (torusGenerator e q y) _ _
      rw [he, fderiv_add (hd ξ) (hd η)]
    map_smul' := by
      intro c ξ
      have he : F (c • ξ) = c • F ξ := funext fun y ↦ map_smul (torusGenerator e q y) _ _
      rw [he, ((hd ξ).hasFDerivAt.const_smul c).fderiv]
      rfl }
  exact A.toContinuousLinearMap

theorem torusLinearization_apply (ξ : H) :
    torusLinearization e hh p H ξ =
      fderiv ℂ (fun y ↦ torusGenerator e (achart V p) y ξ.val) (chartAt V p p) := rfl

variable (hfix : ∀ (ξ : H) (t : ℝ), torusFlow X e ξ.val t p = p)

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [TopologicalSpace G] [ContinuousSMul G X] in
include hh in
private theorem smul_contMDiff_real (g : G) : ContMDiff J J ∞ (fun x : X ↦ g • x) := by
  intro x
  obtain ⟨hc, hd⟩ := contMDiffAt_iff.mp (hh g x)
  exact contMDiffAt_iff.mpr ⟨hc, (hd.of_le (m := ∞) (by simp)).restrict_scalars ℝ⟩

include hfix in
/-- At a fixed point the tangent action differentiates to the chart
derivative of the corresponding holomorphic generator. -/
theorem hasDerivAt_torusLinearization (ξ : H) (v : V) :
    HasDerivAt (fun t ↦ (mfderiv J J (torusFlow X e ξ.val t) p v : V))
      (torusLinearization e hh p H ξ v) 0 := by
  let Φ := torusFlow X e ξ.val
  let q := achart V p
  let z := q.val p
  let U := fun y ↦ torusGenerator e q y ξ.val
  let F := fun t ↦ q.val ∘ Φ t ∘ q.val.symm
  have hx : p ∈ q.val.source := mem_chart_source _ _
  have hz : z ∈ q.val.target := q.val.map_source hx
  have h0 : F 0 =ᶠ[𝓝 z] id := by
    filter_upwards [q.val.open_target.eventually_mem hz] with y hy
    simp only [F, Function.comp_apply, Φ.map_zero_apply, q.val.right_inv hy, id_eq]
  have hF : F 0 z = z := h0.eq_of_nhds
  have hD : fderiv ℝ (F 0) z v = v := by
    rw [h0.fderiv_eq (𝕜 := ℝ), fderiv_id]
    rfl
  have hΦ (t : ℝ) : ContMDiff IC IC ω (Φ t) := hh (e.symm (torusOneParameter ξ.val (ofAdd t)))
  have hsm := contMDiff_of_holomorphic_flow Φ hΦ
  obtain ⟨_, hhol, hv⟩ := torusGenerator_spec e hh ξ.val
  have hvel : ∀ᶠ y in 𝓝 z, HasDerivAt (fun s ↦ F s y) (U (F 0 y)) 0 := by
    filter_upwards [q.val.open_target.eventually_mem hz] with y hy
    exact hv _ 0 q (by rw [Flow.map_zero_apply]; exact q.val.map_target hy)
  have hU : DifferentiableAt ℂ U z := (hhol q z hz).differentiableAt (by simp)
  have hq : Φ 0 (q.val.symm z) ∈ q.val.source := by
    rw [Φ.map_zero_apply]
    exact q.val.map_target hz
  have h := hasDerivAt_flow_fderiv F U
    ((contDiffAt_flow_in_charts hsm q q z 0 hz hq).of_le (by simp))
    (by rw [hF]; exact hU.restrictScalars ℝ) hvel v
  rw [hF, hD, hU.fderiv_restrictScalars ℝ] at h
  apply h.congr_of_eventuallyEq
  filter_upwards with t
  have ht : MDifferentiableAt J J (Φ t) p :=
    (smul_contMDiff_real hh (e.symm (torusOneParameter ξ.val (ofAdd t)))).mdifferentiable
      (by simp) p
  rw [ht.mfderiv_abuse, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  have htp : Φ t p = p := hfix ξ t
  unfold writtenInExtChartAt
  rw [htp]
  rfl

include hh in
/-- The vanishing of a generator at p removes the derivative of the
form coefficients from its Lie derivative there. -/
theorem torusLinearization_skew {w : ↥(closedForms n X)}
    (hzero : ∀ ξ : H, torusGenerator e (achart V p) (chartAt V p p) ξ.val = 0)
    (hp : ∀ (g : G) (q : Chart n X) z, z ∈ q.val.target →
      ∀ u v, pullbackPairing w (fun x : X ↦ g • x) q z u v = w.val q z ![u,v])
    (ξ : H) (u v : V) :
    w.val (achart V p) (chartAt V p p) ![torusLinearization e hh p H ξ u,v] +
      w.val (achart V p) (chartAt V p p) ![u,torusLinearization e hh p H ξ v] = 0 := by
  let Φ := torusFlow X e ξ.val
  let q := achart V p
  have hz : q.val p ∈ q.val.target := q.val.map_source (mem_chart_source _ _)
  have hΦ (t : ℝ) : ContMDiff IC IC ω (Φ t) := hh (e.symm (torusOneParameter ξ.val (ofAdd t)))
  obtain ⟨hA, hhol, hv⟩ := torusGenerator_spec e hh ξ.val
  have h := infinitesimal_pairing_of_flow w Φ (contMDiff_of_holomorphic_flow Φ hΦ) hΦ
    (fun t ↦ hp (e.symm (torusOneParameter ξ.val (ofAdd t)))) _
    (fun r z hr ↦ (hA.smooth r z hr).differentiableAt (by simp)) hv q _ hz u v
  have hz0 : torusGenerator e q (q.val p) ξ.val = 0 := hzero ξ
  rw [hz0, map_zero, show (0 : V [⋀^Fin 2]→L[ℝ] ℝ) ![u,v] = 0 from rfl, zero_add,
    ((hhol q _ hz).differentiableAt (by simp)).fderiv_restrictScalars ℝ] at h
  exact h.symm

private theorem linearization_commutes {F G : ℝ → V →L[ℝ] V} {A B : V →L[ℂ] V}
    (hF : ∀ v, HasDerivAt (fun t ↦ F t v) (A v) 0)
    (hG : ∀ v, HasDerivAt (fun t ↦ G t v) (B v) 0)
    (hc : ∀ s t v, F s (G t v) = G t (F s v)) (v : V) :
    A (B v) = B (A v) := by
  have h (t : ℝ) : A (G t v) = G t (A v) := by
    apply (hF (G t v)).unique
    apply ((G t).hasFDerivAt.comp_hasDerivAt 0 (hF v)).congr_of_eventuallyEq
    exact Eventually.of_forall fun s ↦ hc s t v
  apply ((A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (hG v)).unique
  apply (hG (A v)).congr_of_eventuallyEq
  exact Eventually.of_forall h

include hfix in
/-- The infinitesimal tangent maps of any two fixed directions commute. -/
theorem torusLinearization_commute (ξ η : H) (v : V) :
    torusLinearization e hh p H ξ (torusLinearization e hh p H η v) =
      torusLinearization e hh p H η (torusLinearization e hh p H ξ v) := by
  let Φ (ζ : H) := torusFlow X e ζ.val
  let D (ζ : H) (t : ℝ) : V →L[ℝ] V := mfderiv J J (Φ ζ t) p
  have hd (ζ : H) (t : ℝ) : MDifferentiableAt J J (Φ ζ t) p :=
    (smul_contMDiff_real hh (e.symm (torusOneParameter ζ.val (ofAdd t)))).mdifferentiable
      (by simp) p
  refine linearization_commutes (F := D ξ) (G := D η)
    (hasDerivAt_torusLinearization e hh p H hfix ξ)
    (hasDerivAt_torusLinearization e hh p H hfix η) ?_ v
  intro s t u
  have hc : Φ ξ s ∘ Φ η t = Φ η t ∘ Φ ξ s := by
    funext x
    dsimp only [Φ, Function.comp_apply, torusFlow_apply]
    rw [← mul_smul, ← mul_smul, ← map_mul, ← map_mul, mul_comm]
  exact (mfderiv_comp_apply_of_eq p (hd ξ s) (hd η t) (hfix η t) u).symm.trans
    (by rw [hc]; exact mfderiv_comp_apply_of_eq p (hd η t) (hd ξ s) (hfix ξ s) u)

end LeanGeometry.Kahler
