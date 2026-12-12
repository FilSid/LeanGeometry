module

public import LeanGeometry.GMT.QValued.DLSHeight

/-! # Radial square completion and the equality case

The same full-measure set of radii works for every real multiplier,
so the multiplier may subsequently be chosen as D(r)/H(r).
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Set Metric Bornology
open scoped Topology ContDiff RealInnerProductSpace
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω : Opens (Source m)} {f : Source m → Sym (Source n) Q}
  {a : Source m → Fin Q → Source n} {L : Source m → Fin Q → Source m →L[ℝ] Source n}
  {x : Source m} {r R : ℝ}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))
local notation "X" => Source m
local notation "S" => sphere (0:X) 1
local notation "σ" => Measure.toSphere (volume : Measure X)

private theorem radial_square {y : X} {u : Fin Q → Source n}
    {M : Fin Q → Source m →L[ℝ] Source n}
    (hy : HasApproxQFDerivAt f u M y) (x : X) (c : ℝ) :
    dlsNormalEnergy x y M - 2 * c * dlsNormalPairing x y u M +
      c^2 * matchingDist (f y) (Sym.replicate Q 0)^2 =
      ∑ i, ‖M i (dlsRadialUnit x y) - c • u i‖ ^ 2 := by
  rw [(hasApproxQFDerivAt_iff.mp hy).1,dls_matching_zero_sq,
    dlsNormalEnergy,dlsNormalPairing,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

private theorem surface_square {N P V : Source m → ℝ}
    (hN : Integrable (fun θ : S => N (x + r • (θ : X))) σ)
    (hP : Integrable (fun θ : S => P (x + r • (θ : X))) σ)
    (hV : Integrable (fun θ : S => V (x + r • (θ : X))) σ) (c : ℝ) :
    let G := fun θ : S => N (x + r • (θ : X)) - 2*c*P (x + r • (θ : X)) +
      c^2 * V (x + r • (θ : X))
    Integrable G σ ∧
    dlsSurfaceIntegral x r N - 2*c*dlsSurfaceIntegral x r P + c^2*dlsSurfaceIntegral x r V =
      r^(m-1) * ∫ θ, G θ ∂σ := by
  intro G
  have hi := hN.sub (hP.const_mul (2*c))
  refine ⟨hi.add (hV.const_mul (c^2)),?_⟩
  dsimp only [dlsSurfaceIntegral,G]
  simp only [Pi.sub_def] at hi
  rw [integral_add hi (hV.const_mul (c^2)),
    integral_sub hN (hP.const_mul (2*c)),integral_const_mul,integral_const_mul]
  ring

/-- The integrated radial error is nonnegative. It vanishes precisely
when almost every sheet solves the same radial equation. -/
theorem dls_ae_radial_defect [NeZero m] (hb : IsBounded (Ω : Set X))
    (hmin : IsDirMinimizing Ω f) (hd : ∀ᵐ y ∂μΩ, HasApproxQFDerivAt f (a y) (L y) y)
    (hx : ball x R ⊆ (Ω : Set X)) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 R), ∀ c : ℝ,
      let E := dlsSurfaceIntegral x r (fun y => dlsNormalEnergy x y (L y)) -
        2 * c * dlsBallEnergy f x r + c^2 * dlsHeight f x r
      0 ≤ E ∧ (E = 0 ↔ ∀ᵐ θ : S ∂σ,
        let y := x + r • (θ : X)
        ∀ i, L y i (dlsRadialUnit x y) = c • a y i) := by
  have hf := hmin.sobolev
  let N := fun y => dlsNormalEnergy x y (L y)
  let P := fun y => dlsNormalPairing x y (a y) (L y)
  let V := fun y => matchingDist (f y) (Sym.replicate Q 0) ^ 2
  have hN : IntegrableOn N (ball x R) := (integrableOn_dlsNormalEnergy hb hf hd x).mono_set hx
  have hP : IntegrableOn P (ball x R) := (integrableOn_dlsNormalPairing hb hf hd x).mono_set hx
  have hV : IntegrableOn V (ball x R) := ((hf.mono hx).probe_memLp _).integrable_sq
  filter_upwards [ae_restrict_mem measurableSet_Ioo,dls_ball_flux hb hmin hd hx,
    dls_ae_spheres (ae_restrict_of_ae_restrict_of_subset hx hd),
    (dls_integrable_spheres hN).1,(dls_integrable_spheres hP).1,(dls_integrable_spheres hV).1]
    with r hr he hθ hn hp hv c
  let y := fun θ : S => x + r • (θ : X)
  let G := fun θ : S => N (y θ) - 2*c*P (y θ) + c^2*V (y θ)
  obtain ⟨hi,hg⟩ := surface_square (x := x) (N := N) (P := P) (V := V) hn hp hv c
  have hn' : 0 ≤ᵐ[σ] G := by
    filter_upwards [hθ] with θ h
    exact (Finset.sum_nonneg fun i _ => sq_nonneg _).trans_eq (radial_square h x c).symm
  dsimp only [dlsHeight]
  rw [he,hg]
  have hs := pow_pos hr.1 (m-1)
  refine ⟨mul_nonneg hs.le (integral_nonneg_of_ae hn'),?_⟩
  rw [mul_eq_zero,or_iff_right hs.ne',integral_eq_zero_iff_of_nonneg_ae hn' hi]
  have heq (θ : S) (h : HasApproxQFDerivAt f (a (y θ)) (L (y θ)) (y θ)) :
      G θ = 0 ↔ ∀ i, L (y θ) i (dlsRadialUnit x (y θ)) = c • a (y θ) i := by
    unfold G N P V
    rw [radial_square h x c,Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)]
    simp [sub_eq_zero]
  exact ⟨fun h => (h.and hθ).mono fun θ hh => (heq θ hh.2).mp hh.1,
    fun h => (h.and hθ).mono fun θ hh => (heq θ hh.2).mpr hh.1⟩

end LeanGeometry.QValued
