module

public import LeanGeometry.GMT.QValued.DLSFrequencyData
public import LeanGeometry.GMT.QValued.DLSRadialTesting
public import LeanGeometry.GMT.QValued.DLSVariationRadialOuter

/-! # Surface flux and energy of concentric balls, DLS (3.7) -/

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

/-- Exhaust an open interval of radii by closed subintervals with
rational right endpoint. -/
theorem dls_ae_radii {P : ℝ → Prop}
    (h : ∀ t, 0 < t → t < R → ∀ᵐ r ∂volume.restrict (Ioo 0 t), P r) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 R), P r := by
  have hh (t : ℚ) : ∀ᵐ r, (0 : ℝ) < t → (t:ℝ) < R → r ∈ Ioo (0:ℝ) t → P r := by
    by_cases ht : (0 : ℝ) < t ∧ (t:ℝ) < R
    · exact ((ae_restrict_iff' measurableSet_Ioo).mp (h t ht.1 ht.2)).mono
        fun _ hr _ _ => hr
    exact Eventually.of_forall fun _ h0 h1 => False.elim (ht ⟨h0,h1⟩)
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [ae_all_iff.mpr hh] with r hr hu
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hu.2
  exact hr q (hu.1.trans hq) hq' ⟨hu.1,hq⟩

/-- DLS Proposition 3.2, (3.7). The ambient ball need not have its
closure in the domain. -/
theorem dls_ball_flux [NeZero m] (hb : IsBounded (Ω : Set X))
    (hmin : IsDirMinimizing Ω f) (hd : ∀ᵐ y ∂μΩ, HasApproxQFDerivAt f (a y) (L y) y)
    (hx : ball x R ⊆ (Ω : Set X)) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 R), dlsBallEnergy f x r =
      dlsSurfaceIntegral x r (fun y => dlsNormalPairing x y (a y) (L y)) := by
  apply dls_ae_radii
  intro t ht ht'
  have hsub := (ball_subset_ball ht'.le).trans hx
  have he : IntegrableOn (fun y => dlsSheetEnergy (L y)) (ball x t) :=
    (dls_dirichlet_of_approx hb hmin.sobolev hd).1.mono_set hsub
  have hk := (integrableOn_dlsNormalPairing hb hmin.sobolev hd x).mono_set hsub
  have h := dls_radial_testing Ω.isOpen.measurableSet ht hsub he hk
    (fun _ hφ h0 h1 => dls_radial_outer_variation hb hmin hd ht
      ((closedBall_subset_ball ht').trans hx) (hφ.of_le (by simp)) h0 h1)
  filter_upwards [h,ae_restrict_mem measurableSet_Ioo] with r hr hr'
  exact (dls_ball_energy_eq hmin.sobolev hd ((ball_subset_ball hr'.2.le).trans hsub)).trans hr

/-- Multiplication by the distance becomes multiplication by the
radius in a surface integral. -/
theorem dls_surface_dist_mul (x : X) (hr : 0 ≤ r) (k : X → ℝ) :
    dlsSurfaceIntegral x r (fun y => dist y x * k y) = r * dlsSurfaceIntegral x r k := by
  simp only [dlsSurfaceIntegral,dls_dist_polar x hr,integral_const_mul]
  ring

theorem dls_integrable_dist_mul {k : Source m → ℝ} (hk : IntegrableOn k (ball x R)) :
    IntegrableOn (fun y => dist y x * k y) (ball x R) :=
  Integrable.bdd_mul hk (by fun_prop) ((ae_restrict_mem measurableSet_ball).mono
    fun _ hy => by rw [Real.norm_of_nonneg dist_nonneg]; exact (mem_ball.mp hy).le)

end LeanGeometry.QValued
