module

public import LeanGeometry.Geometry.Kahler.SubmersionRegular
public import LeanGeometry.Geometry.Kahler.ConstantScalarGradient

/-! # Radial flow on the base of a submersion

The projected gradient of the limit generates dilations. Their center
fiber is fixed by the negative-time endpoint retraction, using only
compactness of that one fiber. There is no base metric in these results.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Filter Set
open scoped ContDiff Manifold Topology
open Real (exp)

local notation "V(" j ")" => (Fin j → ℂ)
variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold 𝓘(ℂ, V(n)) ω X] {w : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯

/-- If the differential of a holomorphic map ignores the vertical part
of a gradient, the normalized projected gradient generates scalar
dilations of its values. -/
theorem IsPositiveForm.dilation_of_projected_gradient (hw : IsPositiveForm w)
    (f G p : FunR) {a : ℝ} (ha : a ≠ 0) (hp : ∀ x, p x = G x / a)
    (Ψ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn p (fun t ↦ Ψ t x) univ)
    {Z : X → V(d)} (hh : ContMDiff 𝓘(ℂ, V(n)) 𝓘(ℂ, V(d)) ω Z)
    (hRate : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ i,
      fderiv ℂ (Z ∘ e.val.symm) z (hw.chartGradient f e z) i = (a : ℂ) * Z (e.val.symm z) i)
    (hproj : ∀ (e : Chart n X) z, z ∈ e.val.target →
      fderiv ℂ (Z ∘ e.val.symm) z (hw.chartGradient G e z) =
      fderiv ℂ (Z ∘ e.val.symm) z (hw.chartGradient f e z)) :
    ∀ t x, Z (Ψ t x) = exp t • Z x := by
  have h (e : Chart n X) z (hz : z ∈ e.val.target) (i : Fin d) :
      fderiv ℂ (Z ∘ e.val.symm) z (hw.chartGradient p e z) i =
        (1 : ℂ) * Z (e.val.symm z) i := by
    have hd := (hasDerivAt_id' (G (e.val.symm z))).div_const a
    rw [hw.chartGradient_comp_of_eventuallyEq G p (g := fun x ↦ x / a) e hz (Eventually.of_forall hp) hd,
      ← Complex.coe_smul, map_smul, hproj e z hz, Pi.smul_apply, hRate e z hz i,
      smul_eq_mul, Complex.ofReal_div, Complex.ofReal_one, ← mul_assoc,
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr ha)]
  intro t x
  rw [hw.diagonalFlow_equivariant_of_gradient Ψ hγ hh (fun _ ↦ 1) h]
  funext i
  simp [diagonalFlow, Complex.real_smul, Complex.ofReal_exp]

/-- For a contracting flow, a positive-weight scalar vanishes over the
center if the center fiber is compact. The endpoint retracts onto
precisely that fiber. -/
theorem retraction_of_dilations {Y E : Type*} [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (Ψ : Flow ℝ Y)
    {Z : Y → E} (hc : Continuous Z) (hk : IsCompact (Z ⁻¹' {0}))
    (hZ : ∀ t x, Z (Ψ t x) = exp t • Z x) {p : Y → ℝ} (hp : Continuous p)
    {b : ℝ} (hb : 0 < b) (hscale : ∀ t x, p (Ψ t x) = exp (b * t) * p x)
    {R : Y → Y} (ht : ∀ x, Tendsto (fun t ↦ Ψ t x) atBot (𝓝 (R x)))
    (hfix : ∀ x, p x = 0 → R x = x) :
    (∀ x, Z (R x) = 0) ∧ (∀ x, Z x = 0 → p x = 0 ∧ R x = x) := by
  constructor
  · intro x
    have h := (hc.tendsto _).comp (ht x)
    simp only [Function.comp_def, hZ] at h
    exact tendsto_nhds_unique h (by simpa using (Real.tendsto_exp_atBot.smul_const (Z x)))
  intro x hx
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn hp.continuousOn
  have hzero : p x = 0 := by
    by_contra hne
    have h : Tendsto (fun t : ℝ ↦ exp (b * t) * ‖p x‖) atTop atTop :=
      (Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos hb).mpr tendsto_id)
        ).atTop_mul_const (norm_pos_iff.mpr hne)
    obtain ⟨t, ht⟩ := (h.eventually (eventually_gt_atTop C)).exists
    have ht' := hC (Ψ t x) (show Z (Ψ t x) = 0 by rw [hZ, hx, smul_zero])
    rw [hscale, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le] at ht'
    exact (not_lt.mpr ht') ht
  exact ⟨hzero, hfix x hzero⟩

end LeanGeometry.Kahler
