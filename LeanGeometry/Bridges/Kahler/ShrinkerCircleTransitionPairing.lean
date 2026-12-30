module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleTransitionLevelGraph
public import LeanGeometry.Bridges.Kahler.ShrinkerCircleRotationPairing
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Analysis.Normed.Module.Alternating.Bilinear
import Mathlib.Tactic.FinCases

/-! # Agreement of the reduced form on holomorphic quotient charts

The graph representatives over a transition differ by a variable phase.
The Hamiltonian level condition removes the derivative of this phase.
Hence the real two-forms pull back to each other on the transverse spaces,
including along the fixed loci of the finite stabilizers.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open Filter Set KAWA IsManifold MulAction
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart n X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x)

local notation "E" => (Fin (n - 1) → ℂ)
local notation "V" => (Fin n → ℂ)
local notation "M" => 𝓘(ℂ, V)

/-- The real two-form obtained by pulling back the Kähler form along the
level representative in this transverse chart. -/
@[expose] noncomputable def sectionPairing (z : E) : E [⋀^Fin 2]→L[ℝ] ℝ :=
  let S := fun a ↦ C.q.val (C.σ a).val
  (w.val C.q (S z)).compContinuousLinearMap (fderiv ℝ S z)

/-- The whole level section lies in the chosen ambient chart. -/
theorem σ_mem_source {z : E} (hz : z ∈ C.U) : (C.σ z).val ∈ C.q.val.source := by
  rw [C.σ_eq z hz]
  exact (C.generator_on _ (C.graph_mem z hz)).1

/-- The level section is real smooth in ambient coordinates. -/
theorem contDiffAt_section {z : E} (hz : z ∈ C.U) :
    ContDiffAt ℝ ∞ (fun a ↦ C.q.val (C.σ a).val) z := by
  let G := fun a : E ↦ (C.y (t, a) • Complex.I, a)
  have hG : ContDiffAt ℝ ∞ G z :=
    (((C.smooth_height z hz).comp (f := fun a ↦ (t, a)) z
      (contDiffAt_const.prodMk contDiffAt_id)).smul contDiffAt_const).prodMk contDiffAt_id
  have hm : G z ∈ C.box.source := C.graph_mem z hz
  have hq : C.box (G z) ∈ C.q.val.source := by
    rw [← C.F_eq hm]
    exact (C.generator_on _ hm).1
  have hd : ContDiffAt ℂ ω (C.q.val ∘ C.box) (G z) :=
    contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_of_mem_maximalAtlas (subset_maximalAtlas C.q.property) hq).comp _
        (C.holomorphic.contMDiffAt (C.box.open_source.mem_nhds hm)))
  apply (((hd.of_le (m := ∞) (by simp)).restrict_scalars ℝ).comp z hG).congr_of_eventuallyEq
  filter_upwards [C.isOpen_U.eventually_mem hz] with a ha
  exact congrArg C.q.val ((C.σ_eq a ha).trans (C.F_eq (C.graph_mem a ha)))

variable [T2Space X] (D : hw.CircleQuotientChart u hgen t x')
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω fun b : X ↦ g • b)
    (hp : ∀ (g : Circle) (q : Chart n X) b, b ∈ q.val.target →
      ∀ v p, pullbackPairing w (fun y : X ↦ g • y) q b v p = w.val q b ![v, p])

include hh hp

/-- The section form is unchanged by a differentiable change of phase,
with a differentiable transverse parameter map. -/
theorem sectionPairing_eq_of_rotation {z : E} {A : E → E} {θ : E → ℝ}
    (hz : z ∈ C.U) (ha : A z ∈ D.U) (hA : DifferentiableAt ℝ A z)
    (hθ : DifferentiableAt ℝ θ z)
    (he : ∀ᶠ a in 𝓝 z, D.σ (A a) = Circle.exp (θ a) • C.σ a) :
    C.sectionPairing z = (D.sectionPairing (A z)).compContinuousLinearMap (fderiv ℝ A z) := by
  let s := fun a ↦ (C.σ a).val
  let r := fun a ↦ (D.σ a).val
  have hc : ContinuousAt s z :=
    continuous_subtype_val.continuousAt.comp (C.continuousOn.continuousAt (C.isOpen_U.mem_nhds hz))
  have ht : ∀ᶠ a in 𝓝 z, u ((r ∘ A) a) = t := Eventually.of_forall fun a ↦ (D.σ (A a)).property
  have he' : ∀ᶠ a in 𝓝 z, (r ∘ A) a = Circle.exp (θ a) • s a :=
    he.mono fun _ h ↦ congrArg Subtype.val h
  have hr : DifferentiableAt ℝ (D.q.val ∘ r) (A z) :=
    (D.contDiffAt_section ha).differentiableAt (by simp)
  refine ContinuousAlternatingMap.ext fun b ↦ ?_
  have hb : b = ![b 0, b 1] := by ext i; fin_cases i <;> rfl
  rw [hb, ContinuousAlternatingMap.compContinuousLinearMap_apply_vecCons_two]
  have h := hw.chartPairing_eq_of_circle_rotation u hgen hh hp
    (σ := s) (τ := r ∘ A) (z := z) C.q D.q
    (C.σ_mem_source hz) (D.σ_mem_source ha) hc
    ((C.contDiffAt_section hz).differentiableAt (by simp)) hθ ht he' (b 0) (b 1)
  rw [← Function.comp_assoc, fderiv_comp z hr hA] at h
  unfold sectionPairing
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply_vecCons_two,
    ContinuousAlternatingMap.compContinuousLinearMap_apply_vecCons_two]
  exact h

/-- On an overlap the two-forms agree as germs after pullback through the
holomorphic change of transverse coordinates. -/
theorem eventually_sectionPairing_transition {z v : E} {g : Circle}
    (hz : z ∈ C.U) (hv : v ∈ D.U) (hg : g • C.σ z = D.σ v)
    {A : E → E} {B : E → ℂ} (ha : ContDiffAt ℂ ω A z) (hb : ContDiffAt ℂ ω B z)
    (htr : ∀ᶠ p in 𝓝 (C.y (t, z) • Complex.I, z),
      D.box.symm (g • C.F p) = (p.1 + B p.2, A p.2)) :
    ∀ᶠ a in 𝓝 z,
      C.sectionPairing a = (D.sectionPairing (A a)).compContinuousLinearMap (fderiv ℝ A a) := by
  obtain ⟨r, rfl⟩ := Circle.exp_surjective g
  have hl := C.level_of_transition D hz hv hg htr
  let θ := fun a ↦ r - (B a).re
  have he : ∀ᶠ a in 𝓝 z, D.σ (A a) = Circle.exp (θ a) • C.σ a := by
    filter_upwards [hl] with a h
    have hph := h.2.2.2.1
    dsimp only [θ]
    rw [sub_eq_neg_add, Circle.exp_add, Circle.exp_neg, mul_smul, hph, inv_smul_smul]
  filter_upwards [hl, ha.eventually (by simp), hb.eventually (by simp), he.eventually_nhds]
    with a h ha' hb' he'
  have hθ : DifferentiableAt ℝ θ a :=
    (differentiableAt_const r).sub
      (Complex.reCLM.differentiableAt.comp a ((hb'.differentiableAt (by simp)).restrictScalars ℝ))
  exact C.sectionPairing_eq_of_rotation D hh hp h.1 h.2.1
    ((ha'.differentiableAt (by simp)).restrictScalars ℝ) hθ he'

/-- Evaluate the transition law on a pair of vectors using the complex
differential of the holomorphic change of coordinates. -/
theorem sectionPairing_transition {z v : E} {g : Circle}
    (hz : z ∈ C.U) (hv : v ∈ D.U) (hg : g • C.σ z = D.σ v)
    {A : E → E} {B : E → ℂ} (ha : ContDiffAt ℂ ω A z) (hb : ContDiffAt ℂ ω B z)
    (htr : ∀ᶠ p in 𝓝 (C.y (t, z) • Complex.I, z),
      D.box.symm (g • C.F p) = (p.1 + B p.2, A p.2)) (a b : E) :
    C.sectionPairing z ![a, b] =
      D.sectionPairing (A z) ![fderiv ℂ A z a, fderiv ℂ A z b] := by
  rw [(C.eventually_sectionPairing_transition D hh hp hz hv hg ha hb htr).self_of_nhds,
    ContinuousAlternatingMap.compContinuousLinearMap_apply_vecCons_two,
    (ha.differentiableAt (by simp)).fderiv_restrictScalars ℝ]
  rfl

/-- The two-form on each transverse domain is invariant under its finite
linear stabilizer representation. -/
theorem sectionPairing_invariant {z : E} (hz : z ∈ C.U) (h : stabilizer Circle x.val) :
    C.sectionPairing z =
      (C.sectionPairing (C.ρ h z)).compContinuousLinearMap ((C.ρ h).restrictScalars ℝ) := by
  let : SMul (stabilizer Circle x.val) E := (linearSliceAction C.ρ).toSMul
  obtain ⟨r, hr⟩ := Circle.exp_surjective h.val
  have he : ∀ᶠ a in 𝓝 z, C.σ (C.ρ h a) = Circle.exp r • C.σ a :=
    (C.isOpen_U.eventually_mem hz).mono fun _ ha ↦ by rw [hr]; exact C.σ_equivariant _ ha h
  have hd := (C.ρ h).hasFDerivAt (x := z) |>.restrictScalars ℝ
  rw [← hd.fderiv]
  exact C.sectionPairing_eq_of_rotation C hh hp hz (C.U.smul_mem' h hz)
    hd.differentiableAt (differentiableAt_const r) he

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
