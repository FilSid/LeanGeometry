module

public import LeanGeometry.Geometry.Kahler.VolumeRicci

/-! # Ricci-flat volume of a nonvanishing pluricanonical form

In the chart convention for positive volumes, taking the positive m-th root of
the squared norm of the local coefficient leaves one squared Jacobian factor.
Pluriharmonicity of the logarithm gives zero Ricci form on the regular locus.
-/

public section

namespace LeanGeometry.Kahler

open KAWA Filter
open scoped ContDiff Manifold Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
local notation "V" => (Fin n → ℂ)

/-- A holomorphic frame of the m-th canonical power, specified by its chart
coefficients, determines a positive volume with zero Ricci form. -/
theorem exists_canonical_density (m : ℕ) (hm : 0 < m) (τ : Chart n X → V → ℂ)
    (hτ : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (τ e) z)
    (hn : ∀ (e : Chart n X) z, z ∈ e.val.target → τ e z ≠ 0)
    (hc : ∀ (e g : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ g.val.source →
      τ e z = τ g (g.val (e.val.symm z)) * chartJac e g z ^ m) :
    ∃ Ω : PositiveVolume n X, ricciVolume Ω = 0 ∧
      ∀ e z, z ∈ e.val.target →
        Real.log (Ω.density e z) = Real.log (Complex.normSq (τ e z)) / (m : ℝ) := by
  classical
  let ρ (e : Chart n X) (z : V) :=
    if z ∈ e.val.target then Real.exp (Real.log (Complex.normSq (τ e z)) / (m : ℝ)) else 0
  have hρ (e : Chart n X) (z : V) (hz : z ∈ e.val.target) :
      ρ e z = Real.exp (Real.log (Complex.normSq (τ e z)) / (m : ℝ)) := ite_eq_left hz
  have hs (e : Chart n X) (z : V) (hz : z ∈ e.val.target) : ContDiffAt ℝ ∞ (ρ e) z := by
    have hd := contDiffAt_log_normSq (hτ e z hz) (hn e z hz)
    exact (hd.div_const (m : ℝ)).exp.congr_of_eventuallyEq
      ((e.val.open_target.eventually_mem hz).mono (hρ e))
  have hchange (e g : Chart n X) (z : V) (hz : z ∈ e.val.target)
      (hx : e.val.symm z ∈ g.val.source) :
      ρ e z = Complex.normSq (chartJac e g z) * ρ g (g.val (e.val.symm z)) := by
    have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hj := Complex.normSq_pos.mpr (chartJac_ne_zero e g hz hx)
    have hp := Complex.normSq_pos.mpr (hn g _ (g.val.map_source hx))
    rw [hρ e z hz, hρ g _ (g.val.map_source hx), hc e g z hz hx, map_mul, map_pow,
      Real.log_mul hp.ne' (pow_ne_zero _ hj.ne'), Real.log_pow, add_div,
      mul_div_cancel_left₀ _ hm', add_comm, Real.exp_add, Real.exp_log hj]
  let Ω : PositiveVolume n X := {
    density := ρ
    off := fun _ _ hz ↦ ite_eq_right hz
    positive := fun e z hz ↦ by rw [hρ e z hz]; exact Real.exp_pos _
    smooth := hs
    change := hchange }
  have hlog (e : Chart n X) (z : V) (hz : z ∈ e.val.target) :
      Real.log (Ω.density e z) = Real.log (Complex.normSq (τ e z)) / (m : ℝ) := by
    change Real.log (ρ e z) = _
    rw [hρ e z hz, Real.log_exp]
  refine ⟨Ω, ?_, hlog⟩
  apply closedForm_ext
  intro e z hz
  have he : Real.log ∘ Ω.density e =ᶠ[𝓝 z]
      (m : ℝ)⁻¹ • (fun y ↦ Real.log (Complex.normSq (τ e y))) := by
    filter_upwards [e.val.open_target.eventually_mem hz] with y hy
    rw [Function.comp_apply, hlog e y hy, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  rw [ricciVolume_apply Ω e hz, localDDC_congr he]
  unfold localDDC
  rw [extDeriv_dC_smul, extDeriv_dC_log_normSq_zero (hτ e z hz) (hn e z hz), smul_zero, neg_zero]
  rfl

end LeanGeometry.Kahler
