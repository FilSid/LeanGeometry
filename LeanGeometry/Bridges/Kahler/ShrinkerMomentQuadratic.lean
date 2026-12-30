module

public import LeanGeometry.Bridges.Kahler.ShrinkerMomentQuadraticKernel
public import LeanGeometry.Bridges.Kahler.KahlerSymplecticTorus
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring

/-! # Hamiltonians in equivariant Darboux coordinates

At a fixed point of a subtorus the generators become complex linear.
The differential of each Hamiltonian in the Darboux chart is its
negative contraction with the constant symplectic form. Restriction
to radial segments gives the exact quadratic formula.
-/

public section
namespace LeanGeometry.Kahler

open KAWA TauCeti Filter Set Multiplicative
open scoped ContDiff Manifold Topology

attribute [local instance] KAWA.real_smooth_manifold

variable {n k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "J" => 𝓘(ℝ, V)

private theorem radial_quadratic (F : V → ℝ) (v : V) (B : ℝ)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ F (s • v)) (-(t * B)) t) :
    F v = F 0 - B / 2 := by
  let g := fun t : ℝ ↦ F (t • v) + t ^ 2 * B / 2
  have hg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt g 0 t := by
    convert (hd t ht).add ((((hasDerivAt_id' t).pow 2).mul_const B).div_const 2) using 1
    ring
  have he : g 1 = g 0 := by
    apply (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
      (𝕜 := ℝ) (fun t ht ↦ (hg t ht).differentiableAt.differentiableWithinAt) _
      (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
    intro t ht
    rw [(hg t ht).hasFDerivAt.hasFDerivWithinAt.fderivWithin
      (uniqueDiffOn_Icc zero_lt_one t ht)]
    simp
  exact eq_sub_iff_add_eq.mpr (by simpa [g] using he)

private theorem fderiv_darboux (hw : IsPositiveForm w) (u : C^∞⟮J, X; ℝ⟯)
    (c : PartialDiffeomorph J J X V ∞) (p : X)
    (hω : ∀ x ∈ c.source, ∀ a b : TangentSpace J x,
      (kahlerTwoForm w).eval₂ x a b =
        (kahlerTwoForm w).eval₂ p (mvfderiv J c x a) (mvfderiv J c x b))
    (z : V) (hz : z ∈ c.target) (v : V) :
    fderiv ℝ (u ∘ c.symm) z v =
      -w.val (achart V p) (chartAt V p p)
        ![mvfderiv J c (c.symm z) (Complex.I • hw.chartGradient u (achart V (c.symm z))
          (chartAt V (c.symm z) (c.symm z))), v] := by
  have hh := hw.kahlerTwoForm_rotated_gradient u (c.symm z) (mfderiv J J c.symm z v)
  erw [hω _ (c.map_target hz), kahlerTwoForm_eval₂,
    mvfderiv_apply_eq_mfderiv_apply c _ (mfderiv J J c.symm z v),
    c.mfderiv_apply_mfderiv_symm_apply (by simp) hz v,
    ← mvfderiv_comp_apply z (u.contMDiff.mdifferentiable (by simp) _)
      (c.symm.mdifferentiableAt (by simp) hz) v,
    mvfderiv_eq_fderiv_apply] at hh
  exact neg_eq_iff_eq_neg.mp hh.symm

variable [T2Space X] {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [MulAction G X] [ContinuousSMul G X] (e : G ≃ₜ* (Fin k → Circle))
    (hh : ∀ g : G, ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω (fun x : X ↦ g • x))
    (p : X) (H : Submodule ℝ (Fin k → ℝ))

private theorem chart_velocity (hw : IsPositiveForm w)
    (hzero : ∀ ξ : H, torusGenerator e (achart V p) (chartAt V p p) ξ.val = 0)
    (c : PartialDiffeomorph J J X V ∞)
    (he : ∀ g : torusIsotropy e H, ∀ x ∈ c.source,
      g • x ∈ c.source ∧ c (g • x) = mfderiv J J (g • ·) p (c x))
    (ξ : H) (u : C^∞⟮J, X; ℝ⟯) (hγ : ∀ (q : Chart n X) z, z ∈ q.val.target →
      torusGenerator e q z ξ.val = Complex.I • hw.chartGradient u q z)
    (x : X) (hx : x ∈ c.source) :
    mvfderiv J c x (Complex.I • hw.chartGradient u (achart V x) (chartAt V x x)) =
      torusLinearization e hh p H ξ (c x) := by
  let Φ := torusFlow X e ξ.val
  let γ := fun t ↦ Φ t x
  have h0 : γ 0 = x := Φ.map_zero_apply x
  let q := achart V (γ 0)
  let b := Complex.I • hw.chartGradient u q (q.val (γ 0))
  have hq : γ 0 ∈ q.val.source := mem_chart_source _ _
  have hvel := (torusGenerator_spec e hh ξ.val).2.2 x 0 q hq
  rw [hγ q _ (q.val.map_source hq)] at hvel
  have hC : Continuous γ := Φ.continuous continuous_id continuous_const
  have hM : HasMFDerivAt 𝓘(ℝ) J γ 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (b : TangentSpace J (γ 0))) :=
    ⟨hC.continuousAt, hvel.hasFDerivAt.hasFDerivWithinAt⟩
  have hv : mfderiv 𝓘(ℝ) J γ 0 (1 : ℝ) =
      Complex.I • hw.chartGradient u (achart V x) (chartAt V x x) := by
    rw [hM.mfderiv]
    change (1 : ℝ) • (Complex.I • hw.chartGradient u (achart V (γ 0))
      (chartAt V (γ 0) (γ 0))) = _
    rw [one_smul, h0]
  have hf := torusIsotropy.torusFlow_eq_self e H hh (achart V p) (mem_chart_source _ p) hzero
  have hd : HasDerivAt (c ∘ γ) (torusLinearization e hh p H ξ (c x)) 0 :=
    (hasDerivAt_torusLinearization e hh p H hf ξ (c x)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ (he (torusIsotropy.ray e H ξ (ofAdd t)) x hx).2)
  erw [← hv, ← mvfderiv_comp_apply_of_eq 0 (c.mdifferentiableAt (by simp) hx)
    hM.mdifferentiableAt h0 (1 : ℝ), mvfderiv_eq_fderiv_apply, hd.hasFDerivAt.fderiv]
  exact one_smul ℝ _

variable (hw : IsPositiveForm w)
    (hzero : ∀ ξ : H, torusGenerator e (achart (Fin n → ℂ) p) (chartAt (Fin n → ℂ) p p) ξ.val = 0)
    (μ : X → (Fin k → ℝ) →L[ℝ] ℝ)
    (hm : ∀ ξ : Fin k → ℝ, ∃ u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯, (∀ x, μ x ξ = u x) ∧
      ∀ (q : Chart n X) z, z ∈ q.val.target →
        torusGenerator e q z ξ = Complex.I • hw.chartGradient u q z)
    (c : PartialDiffeomorph 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) X (Fin n → ℂ) ∞)
    (hcp : p ∈ c.source) (hc0 : c p = 0)
    (he : ∀ g : torusIsotropy e H, ∀ x ∈ c.source,
      g • x ∈ c.source ∧ c (g • x) = mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (g • ·) p (c x))
    (hω : ∀ x ∈ c.source, ∀ a b : TangentSpace 𝓘(ℝ, Fin n → ℂ) x,
      (kahlerTwoForm w).eval₂ x a b = (kahlerTwoForm w).eval₂ p
        (mvfderiv 𝓘(ℝ, Fin n → ℂ) c x a) (mvfderiv 𝓘(ℝ, Fin n → ℂ) c x b))

include hzero hm hcp hc0 he hω in
/-- In a Darboux chart linearizing the subgroup, each component in a direction
fixing the base point is an exact quadratic on every segment from the origin. -/
theorem IsPositiveForm.moment_quadratic_of_equivariant_chart (v : V)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, t • v ∈ c.target) (ξ : H) :
    μ (c.symm v) ξ.val = μ p ξ.val -
      w.val (achart V p) (chartAt V p p) ![torusLinearization e hh p H ξ v, v] / 2 := by
  obtain ⟨u, hu, hγ⟩ := hm ξ.val
  have h0 : c.symm 0 = p := by rw [← hc0]; exact c.left_inv hcp
  rw [hu, hu]
  let A := torusLinearization e hh p H ξ
  let B := w.val (achart V p) (chartAt V p p)
  have hq := radial_quadratic (u ∘ c.symm) v (B ![A v, v])
  suffices hr : (u ∘ c.symm) v = (u ∘ c.symm) 0 - B ![A v, v] / 2 by
    simpa only [Function.comp_apply, h0] using hr
  apply hq
  intro t ht
  have hz := hseg t ht
  have hF : DifferentiableAt ℝ (u ∘ c.symm) (t • v) :=
    mdifferentiableAt_iff_differentiableAt.mp
      ((u.contMDiff.mdifferentiable (by simp) _).comp _ (c.symm.mdifferentiableAt (by simp) hz))
  have hd := hF.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).smul_const v)
  erw [one_smul, fderiv_darboux hw u c p hω _ hz v,
    chart_velocity e hh p H hw hzero c he ξ u hγ _ (c.map_target hz),
    c.right_inv hz] at hd
  have hA : A (t • v) = t • A v := map_smul (A.restrictScalars ℝ) t v
  have hB : B ![A (t • v), v] = t * B ![A v, v] := by
    rw [hA]
    change B.curryLeft (t • A v) ![v] = _
    rw [map_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    rfl
  rw [← hB]
  exact hd

include hzero hm hcp hc0 he hω in
/-- A single ball in Darboux coordinates works for every infinitesimal
stabilizer direction, with the original normalization at the center. -/
theorem IsPositiveForm.moment_quadratic_of_equivariant_chart_ball :
    ∃ r > 0, Metric.ball (0 : V) r ⊆ c.target ∧ ∀ v ∈ Metric.ball (0 : V) r, ∀ ξ : H,
      μ (c.symm v) ξ.val = μ p ξ.val -
        w.val (achart V p) (chartAt V p p) ![torusLinearization e hh p H ξ v, v] / 2 := by
  have h0 : (0 : V) ∈ c.target := by rw [← hc0]; exact c.map_source hcp
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp c.open_target 0 h0
  refine ⟨r, hr, hsub, fun v hv ↦
    hw.moment_quadratic_of_equivariant_chart e hh p H hzero μ hm c hcp hc0 he hω v ?_⟩
  intro t ht
  apply hsub
  rw [Metric.mem_ball, dist_zero_right] at hv ⊢
  rw [norm_smul, Real.norm_of_nonneg ht.1]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2)
    hv

end LeanGeometry.Kahler
