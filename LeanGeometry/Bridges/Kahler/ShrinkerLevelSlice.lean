module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleReduction
public import LeanGeometry.Bridges.Kahler.ShrinkerLevelSliceGraph
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! # A transverse section of a Hamiltonian circle level

In a complex flow chart the imaginary velocity is minus the gradient
of the Hamiltonian. Its derivative on the Hamiltonian is strictly
negative at a nonstationary point, so the height construction applies.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Filter Complex
open scoped Manifold Topology ContDiff

attribute [local instance] KAWA.real_smooth_manifold

variable {n m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => (Fin m → ℂ)
local notation "J" => 𝓘(ℝ, V)

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] in
private theorem smooth_level_in_flow_chart (u : C^∞⟮J, X; ℝ⟯)
    (F : ℂ × E → X)
    (hF : IsLocalDiffeomorphAt 𝓘(ℂ, ℂ × E) 𝓘(ℂ, V) ω F 0) :
    ∀ᶠ v in 𝓝 (0 : ℂ × E), ContDiffAt ℝ ∞ (u ∘ F) v := by
  let e := hF.localInverse.symm
  have he : (0 : ℂ × E) ∈ e.source := hF.localInverse_mem_target
  have heq : Set.EqOn F e e.source := by
    intro z hz
    exact (congrArg F (e.left_inv hz)).symm.trans (hF.localInverse_right_inv (e.map_source hz))
  filter_upwards [e.open_source.eventually_mem he] with v hv
  have hf : ContMDiffAt 𝓘(ℂ, ℂ × E) 𝓘(ℂ, V) ω F v :=
    ((e.contMDiffOn_toFun).congr heq).contMDiffAt (e.open_source.mem_nhds hv)
  obtain ⟨hc, hd⟩ := contMDiffAt_iff.mp hf
  have hreal : ContMDiffAt 𝓘(ℝ, ℂ × E) J ∞ F v :=
    contMDiffAt_iff.mpr ⟨hc, (hd.of_le (m := ∞) (by simp)).restrict_scalars ℝ⟩
  exact contMDiffAt_iff_contDiffAt.mp ((u.contMDiff (F v)).comp v hreal)

/-- In complex time for the rotated gradient, increasing the imaginary
part strictly decreases the Hamiltonian at a nonstationary point. -/
theorem flow_chart_imaginary_derivative_neg (hw : IsPositiveForm w)
    (u : C^∞⟮J, X; ℝ⟯) (x : X) (q : Chart n X) (hx : x ∈ q.val.source)
    (F : ℂ × E → X) (h0 : F 0 = x)
    (hF : IsLocalDiffeomorphAt 𝓘(ℂ, ℂ × E) 𝓘(ℂ, V) ω F 0)
    (hder : HasDerivAt (fun t : ℂ ↦ q.val (F (t, 0)))
      (I • hw.chartGradient u q (q.val x)) 0)
    (hne : I • hw.chartGradient u q (q.val x) ≠ 0) :
    fderiv ℝ (u ∘ F) 0 (I, 0) < 0 := by
  let L := ContinuousLinearMap.inl ℝ ℂ E
  let g := fun t : ℂ ↦ q.val (F (t, 0))
  let U := u ∘ q.val.symm
  have hz := q.val.map_source hx
  have hs := ((smooth_level_in_flow_chart u F hF).self_of_nhds).differentiableAt (by simp)
  have hd : DifferentiableAt ℝ U (g 0) := by
    change DifferentiableAt ℝ U (q.val (F 0))
    rw [h0]
    exact (smooth_in_chart u q hz).differentiableAt (by simp)
  have he : (u ∘ F) ∘ L =ᶠ[𝓝 (0 : ℂ)] U ∘ g := by
    have ht : Tendsto (F ∘ L) (𝓝 0) (𝓝 x) := by
      have hL : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
      rw [← h0]
      exact Tendsto.comp hF.contMDiffAt.continuousAt hL
    filter_upwards [ht.eventually (q.val.open_source.eventually_mem hx)] with t ht'
    exact congrArg u (q.val.left_inv ht').symm
  have h1 := hs.hasFDerivAt.comp (0 : ℂ) L.hasFDerivAt
  have h2 := hd.hasFDerivAt.comp (0 : ℂ) (hder.hasFDerivAt.restrictScalars ℝ)
  have h := DFunLike.congr_fun ((h1.congr_of_eventuallyEq he.symm).unique h2) I
  have hneg : hw.chartGradient u q (q.val x) ≠ 0 := fun hv ↦ hne (by rw [hv, smul_zero])
  change fderiv ℝ (u ∘ F) 0 (I, 0) =
    fderiv ℝ (u ∘ q.val.symm) (q.val (F 0))
      (I • I • hw.chartGradient u q (q.val x)) at h
  rw [h0, smul_smul, I_mul_I, neg_one_smul, map_neg, ← hw.chartGradient_pairing u q hz] at h
  rw [h]
  exact neg_neg_of_pos (hw q _ hz _ hneg)

variable [MulAction Circle X] [ContinuousSMul Circle X]

/-- A complex flow chart at a nonstationary point gives a smooth family
of invariant heights and a transverse slice of the original circle level.
The slice carries the prescribed linear action of the finite subgroup. -/
theorem exists_circleLevel_slice (hw : IsPositiveForm w) (u : C^∞⟮J, X; ℝ⟯)
    (hgen : ∀ (b : X) (e : Chart n X), b ∈ e.val.source →
      HasDerivAt (fun s ↦ e.val (Circle.exp s • b)) (I • hw.chartGradient u e (e.val b)) 0)
    (t : ℝ) (x : hw.circleLevel u hgen t)
    (H : Subgroup Circle) [Finite H] (ρ : ContRepresentation ℂ H E)
    (q : Chart n X) (hx : x.val ∈ q.val.source)
    (F : ℂ × E → X) (h0 : F 0 = x.val)
    (hF : IsLocalDiffeomorphAt 𝓘(ℂ, ℂ × E) 𝓘(ℂ, V) ω F 0)
    (hder : HasDerivAt (fun s : ℂ ↦ q.val (F (s, 0)))
      (I • hw.chartGradient u q (q.val x.val)) 0)
    (hne : I • hw.chartGradient u q (q.val x.val) ≠ 0)
    (hact : ∀ᶠ v in 𝓝 (0 : ℂ × E), F v = Circle.exp v.1.re • F (v.1.im • I, v.2))
    (he : ∀ h : H, ∀ᶠ v in 𝓝 (0 : ℂ × E), F (v.1, ρ h v.2) = h.val • F v) :
    ∃ y : ℝ × E → ℝ, y (t, 0) = 0 ∧
      (∀ᶠ p in 𝓝 (t, (0 : E)), ContDiffAt ℝ ∞ y p ∧
        u (F (y p • I, p.2)) = p.1 ∧ ∀ h : H, y (p.1, ρ h p.2) = y p) ∧
      (∀ᶠ v in 𝓝 ((t, (0 : E)), (0 : ℝ)), u (F (v.2 • I, v.1.2)) = v.1.1 ↔ y v.1 = v.2) ∧
      ∃ σ : E → hw.circleLevel u hgen t, σ 0 = x ∧
        (∀ᶠ z in 𝓝 (0 : E), (σ z : X) = F (y (t, z) • I, z)) ∧
        (∀ᶠ z in 𝓝 (0 : E), ∀ h : H, σ (ρ h z) = h.val • σ z) ∧
        IsLocalHomeomorphOn (fun p : Circle × E ↦ p.1 • σ p.2) {(1, 0)} := by
  have hl : IsLocalDiffeomorphOn 𝓘(ℂ, ℂ × E) 𝓘(ℂ, V) ω F {0} := by
    rintro ⟨z, hz⟩
    change z = 0 at hz
    subst z
    exact hF
  exact exists_equivariant_level_slice u t (hw.potential_circle_smul u hgen)
    (hw.circleLevel u hgen t) (fun _ ↦ Iff.rfl) x H ρ F h0 hl.isLocalHomeomorphOn
    (smooth_level_in_flow_chart u F hF)
    (hw.flow_chart_imaginary_derivative_neg u x.val q hx F h0 hF hder hne).ne hact he

end LeanGeometry.Kahler.IsPositiveForm
