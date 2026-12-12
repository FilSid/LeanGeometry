module

public import LeanGeometry.GMT.QValued.DLSFlux
public import LeanGeometry.GMT.QValued.DLSVariationRadialInner

/-! # DLS Proposition 3.2, ball identities

The results use any derivative labels on any full-measure set. Positive
radii run up to the boundary, with no trace assumed on the outer sphere.
The corrected planar factor in (3.22) follows from equipartition.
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

theorem dls_surface_sub_mul {g k : Source m → ℝ}
    (hg : Integrable (fun θ : S => g (x + r • (θ : X))) σ)
    (hk : Integrable (fun θ : S => k (x + r • (θ : X))) σ) (c : ℝ) :
    dlsSurfaceIntegral x r (fun y => g y - c * k y) =
      dlsSurfaceIntegral x r g - c * dlsSurfaceIntegral x r k := by
  simp only [dlsSurfaceIntegral,integral_sub hg (hk.const_mul c),integral_const_mul]
  ring

variable [NeZero m]

/-- DLS Proposition 3.2, (3.6) and (3.7), on the same full-measure
set of radii. In particular one may take R equal to the distance to
the complement. -/
theorem dls_proposition_3_2 (hb : IsBounded (Ω : Set X))
    (hmin : IsDirMinimizing Ω f)
    (hd : ∀ᵐ y ∂μΩ, HasApproxQFDerivAt f (a y) (L y) y)
    (hx : ball x R ⊆ (Ω : Set X)) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 R),
      ((m:ℝ) - 2) * dlsBallEnergy f x r =
        r * dlsSurfaceIntegral x r (fun y => dlsSheetEnergy (L y)) -
        2 * r * dlsSurfaceIntegral x r (fun y => dlsNormalEnergy x y (L y)) ∧
      dlsBallEnergy f x r =
        dlsSurfaceIntegral x r (fun y => dlsNormalPairing x y (a y) (L y)) := by
  refine Eventually.and ?_ (dls_ball_flux hb hmin hd hx)
  apply dls_ae_radii
  intro t ht ht'
  have hsub := (ball_subset_ball ht'.le).trans hx
  let g := fun y => dlsSheetEnergy (L y)
  let k := fun y => dlsNormalEnergy x y (L y)
  have hg : IntegrableOn g (ball x t) :=
    (dls_dirichlet_of_approx hb hmin.sobolev hd).1.mono_set hsub
  have hk : IntegrableOn k (ball x t) :=
    (integrableOn_dlsNormalEnergy hb hmin.sobolev hd x).mono_set hsub
  have hi : IntegrableOn (fun y => g y - 2 * k y) (ball x t) := hg.sub (hk.const_mul 2)
  have h := dls_radial_testing Ω.isOpen.measurableSet ht hsub (hg.const_mul ((m:ℝ)-2))
    (dls_integrable_dist_mul hi) (by
      intro φ hφ h0 h1
      refine Eq.trans (integral_congr_ae ?_) (dls_radial_inner_variation hb hmin hd ht
        ((closedBall_subset_ball ht').trans hx) (hφ.of_le (by simp)) h0 h1)
      filter_upwards with y
      dsimp only [g,k]
      ring)
  filter_upwards [h,ae_restrict_mem measurableSet_Ioo,
    (dls_integrable_spheres hg).1,(dls_integrable_spheres hk).1] with r hr hr' hgr hkr
  rw [integral_const_mul,dls_surface_dist_mul x hr'.1.le,
    dls_surface_sub_mul (g := g) (k := k) hgr hkr] at hr
  rw [dls_ball_energy_eq hmin.sobolev hd ((ball_subset_ball hr'.2.le).trans hsub)]
  exact hr.trans (by dsimp only [g,k]; ring)

/-- Surface integral of the tangential part in the discussion of (3.21). -/
@[expose] def dlsTangentialEnergy (x : Source m) (r : ℝ)
    (L : Source m → Fin Q → Source m →L[ℝ] Source n) : ℝ :=
  dlsSurfaceIntegral x r (fun y => dlsSheetEnergy (L y) - dlsNormalEnergy x y (L y))

/-- Total boundary energy density splits into normal and tangential terms. -/
theorem dls_ae_tangential_energy (hb : IsBounded (Ω : Set X))
    (hf : MemMetricSobolev Ω 2 f)
    (hd : ∀ᵐ y ∂μΩ, HasApproxQFDerivAt f (a y) (L y) y)
    (hx : ball x R ⊆ (Ω : Set X)) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 R), dlsTangentialEnergy x r L =
      dlsSurfaceIntegral x r (fun y => dlsSheetEnergy (L y)) -
      dlsSurfaceIntegral x r (fun y => dlsNormalEnergy x y (L y)) := by
  have hg : IntegrableOn (fun y => dlsSheetEnergy (L y)) (ball x R) :=
    (dls_dirichlet_of_approx hb hf hd).1.mono_set hx
  have hk := (integrableOn_dlsNormalEnergy hb hf hd x).mono_set hx
  filter_upwards [(dls_integrable_spheres hg).1,(dls_integrable_spheres hk).1] with r hgr hkr
  simpa only [one_mul,dlsTangentialEnergy] using dls_surface_sub_mul
    (x := x) (r := r) (g := fun y => dlsSheetEnergy (L y))
    (k := fun y => dlsNormalEnergy x y (L y)) hgr hkr 1

/-- Corrected DLS (3.22). In two dimensions the derivative equals
twice the tangential energy. -/
theorem dls_planar_equipartition {Ω : Opens (Source 2)} {f : Source 2 → Sym (Source n) Q}
    {a : Source 2 → Fin Q → Source n} {L : Source 2 → Fin Q → Source 2 →L[ℝ] Source n}
    {x : Source 2} (hb : IsBounded (Ω : Set (Source 2))) (hmin : IsDirMinimizing Ω f)
    (hd : ∀ᵐ y ∂volume.restrict (Ω : Set (Source 2)), HasApproxQFDerivAt f (a y) (L y) y)
    (hR : 0 < R) (hx : ball x R ⊆ (Ω : Set (Source 2))) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 R),
      HasDerivAt (dlsBallEnergy f x) (2 * dlsTangentialEnergy x r L) r := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo,dls_proposition_3_2 hb hmin hd hx,
    dls_ae_tangential_energy hb hmin.sobolev hd hx,
    (dls_ball_energy_ac hmin.sobolev hd hR.le hx).2] with r hr h hT hD
  have he := h.1
  norm_num at he
  rw [hT]
  convert hD using 1
  apply mul_left_cancel₀ hr.1.ne'
  linarith

end LeanGeometry.QValued
