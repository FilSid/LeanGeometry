module

import LeanGeometry.GMT.QValued.DLSVariationLocal
import LeanGeometry.GMT.QValued.DLSVariationRadialInner
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedVariation
open LeanGeometry.QValued MeasureTheory Filter Metric Set Topology TopologicalSpace Bornology
open scoped ENNReal NNReal RealInnerProductSpace
attribute [local instance] matchingMetric
variable {m n Q : ℕ} {Ω : Opens (Source m)} {f : Source m → Sym (Source n) Q}
  {a : Source m → Fin Q → Source n} {L : Source m → Fin Q → Source m →L[ℝ] Source n}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))

example (hb : IsBounded (Ω : Set (Source m))) (hf : MemMetricSobolev Ω 2 f) :
    ∃ (b : Source m → Fin Q → Source n) (M : Source m → Fin Q → Source m →L[ℝ] Source n),
      (∀ i, MemLp (fun x => b x i) 2 μΩ) ∧
      (∀ i, MemLp (fun x => M x i) 2 μΩ) ∧
      ∀ᵐ x ∂μΩ, HasApproxQFDerivAt f (b x) (M x) x :=
  dls_memLp_derivative_labels hb hf

example (hb : IsBounded (Ω : Set (Source m)))
    (hmin : IsDirMinimizing Ω f)
    (hd : ∀ᵐ y ∂μΩ, HasApproxQFDerivAt f (a y) (L y) y)
    {φ : Source m → Source m} (hφ : ContDiff ℝ 1 φ)
    {S : Set (Source m)} (hs : IsCompact S) (hsΩ : S ⊆ (Ω : Set (Source m)))
    (hvan : ∀ x ∉ S, φ x = 0) :
    Integrable (fun y => dlsInnerIntegrand (fderiv ℝ φ y) (L y)) μΩ ∧
    (∫ y, dlsInnerIntegrand (fderiv ℝ φ y) (L y) ∂μΩ) = 0 :=
  dls_inner_variation hb hmin hd hφ hs hsΩ hvan

example (hb : IsBounded (Ω : Set (Source m))) (hmin : IsDirMinimizing Ω f)
    (hd : ∀ᵐ y ∂μΩ, HasApproxQFDerivAt f (a y) (L y) y)
    {ψ : Source m × Source n → Source n} {C : ℝ≥0}
    (hψ : ContDiff ℝ 1 ψ)
    (h1 : ∀ x u, ‖ψ (x,u)‖ + ‖fderiv ℝ (fun y => ψ (y,u)) x‖ ≤ C * (1 + ‖u‖))
    (h2 : ∀ x u, ‖fderiv ℝ (fun v => ψ (x,v)) u‖ ≤ C)
    {S : Set (Source m)} (hs : IsCompact S) (hsΩ : S ⊆ (Ω : Set (Source m)))
    (hvan : ∀ x ∉ S, ∀ u, ψ (x,u) = 0) :
    (∫ x, dlsOuterSpatial ψ x (a x) (L x) ∂μΩ) +
      (∫ x, dlsOuterVertical ψ x (a x) (L x) ∂μΩ) = 0 :=
  dls_outer_variation hb hmin hd (ψ := ψ) (C := C)
    ⟨hψ,fun x u => (le_add_of_nonneg_left (norm_nonneg _)).trans (h1 x u),h2⟩ hs hsΩ hvan

example (hb : IsBounded (Ω : Set (Source m))) (hf : MemMetricSobolev Ω 2 f)
    (hd : ∀ᵐ y ∂μΩ, HasApproxQFDerivAt f (a y) (L y) y) (x : Source m) :
    IntegrableOn (fun y => dlsNormalEnergy x y (L y)) (Ω : Set (Source m)) ∧
    IntegrableOn (fun y => dlsNormalPairing x y (a y) (L y)) (Ω : Set (Source m)) :=
  ⟨integrableOn_dlsNormalEnergy hb hf hd x, integrableOn_dlsNormalPairing hb hf hd x⟩

example (hb : IsBounded (Ω : Set (Source m))) (hmin : IsDirMinimizing Ω f)
    (hd : ∀ᵐ y ∂μΩ, HasApproxQFDerivAt f (a y) (L y) y)
    {R : ℝ} {x : Source m} {φ : ℝ → ℝ}
    (hR : 0 < R) (hball : closedBall x R ⊆ (Ω : Set (Source m))) (hφ : ContDiff ℝ 1 φ)
    (h0 : ∀ᶠ t in 𝓝 (0:ℝ), φ t = φ 0) (h1 : ∀ t, R ≤ t → φ t = 0) :
    (∫ y, ((m:ℝ)-2) * dlsSheetEnergy (L y) * φ (dist y x) +
      dist y x * deriv φ (dist y x) *
        (dlsSheetEnergy (L y) - 2 * dlsNormalEnergy x y (L y)) ∂μΩ) = 0 ∧
    (∫ y, dlsSheetEnergy (L y) * φ (dist y x) +
      deriv φ (dist y x) * dlsNormalPairing x y (a y) (L y) ∂μΩ) = 0 :=
  ⟨dls_radial_inner_variation hb hmin hd hR hball hφ h0 h1,
    dls_radial_outer_variation hb hmin hd hR hball hφ h0 h1⟩

example (hb : IsBounded (Ω : Set (Source m))) {U : Opens (Source m)}
    (hU : U ≤ Ω) (hmin : IsDirMinimizing Ω f) : IsDirMinimizing U f :=
  hmin.mono hb hU

example (hb : IsBounded (Ω : Set (Source m))) {U : Opens (Source m)}
    (hU : U ≤ Ω) {g : Source m → Sym (Source n) Q} {D d e : ℝ}
    (hf : HasDirichletEnergy Ω f D) (hd : HasDirichletEnergy U f d)
    (hg : HasDirichletEnergy U g e) (ht : SameSobolevTrace U g f) :
    HasDirichletEnergy Ω (dlsPaste U f g) (D - d + e) :=
  hf.paste hb hU hd hg ht

assert_no_sorry LeanGeometry.QValued.SameSobolevTrace.of_eq_off_compact
assert_no_sorry LeanGeometry.QValued.dlsSheetEnergy
assert_no_sorry LeanGeometry.QValued.dlsSheetEnergy_nonneg
assert_no_sorry LeanGeometry.QValued.IsDirMinimizing.le_of_compact_variation
assert_no_sorry LeanGeometry.QValued.DLSOuterField
assert_no_sorry LeanGeometry.QValued.dlsOuterVariation
assert_no_sorry LeanGeometry.QValued.dlsOuterDifferential
assert_no_sorry LeanGeometry.QValued.DLSOuterField.lipschitz_right
assert_no_sorry LeanGeometry.QValued.DLSOuterField.lipschitz_left
assert_no_sorry LeanGeometry.QValued.DLSOuterField.sobolev
assert_no_sorry LeanGeometry.QValued.DLSOuterField.injective
assert_no_sorry LeanGeometry.QValued.DLSOuterField.approx
assert_no_sorry LeanGeometry.QValued.dlsPaste
assert_no_sorry LeanGeometry.QValued.dlsPaste_of_mem
assert_no_sorry LeanGeometry.QValued.dlsPaste_of_notMem
assert_no_sorry LeanGeometry.QValued.SameSobolevTrace.paste
assert_no_sorry LeanGeometry.QValued.IsSobolevBound.paste
assert_no_sorry LeanGeometry.QValued.dlsDivergence
assert_no_sorry LeanGeometry.QValued.dlsInnerIntegrand
assert_no_sorry LeanGeometry.QValued.dls_inner_variation
assert_no_sorry LeanGeometry.QValued.dls_memLp_derivative_labels
assert_no_sorry LeanGeometry.QValued.integrableOn_dls_sheet_sum
assert_no_sorry LeanGeometry.QValued.dls_memLp_apply_bounded
assert_no_sorry LeanGeometry.QValued.dls_integrable_inner
assert_no_sorry LeanGeometry.QValued.integrableOn_dlsNormalEnergy
assert_no_sorry LeanGeometry.QValued.integrableOn_dlsNormalPairing
assert_no_sorry LeanGeometry.QValued.dls_aemeasurable_sheet_deriv
assert_no_sorry LeanGeometry.QValued.dls_measurable_derivative_labels
assert_no_sorry LeanGeometry.QValued.IsLeastSobolevBound.mono
assert_no_sorry LeanGeometry.QValued.IsLeastSobolevBound.sq_sum_eq_on_eq
assert_no_sorry LeanGeometry.QValued.HasDirichletEnergy.paste
assert_no_sorry LeanGeometry.QValued.IsDirMinimizing.mono
assert_no_sorry LeanGeometry.QValued.dls_lipschitz_sym_map
assert_no_sorry LeanGeometry.QValued.dls_norm_sheet_le
assert_no_sorry LeanGeometry.QValued.MemMetricSobolev.map_of_growth
assert_no_sorry LeanGeometry.QValued.DLSScalarBound.add
assert_no_sorry LeanGeometry.QValued.DLSScalarBound.min_of_active
assert_no_sorry LeanGeometry.QValued.MemMetricSobolev.moving_target
assert_no_sorry LeanGeometry.QValued.dls_outer_variation
assert_no_sorry LeanGeometry.QValued.dlsOuterSpatial
assert_no_sorry LeanGeometry.QValued.dlsOuterVertical
assert_no_sorry LeanGeometry.QValued.DLSOuterField.integrable_spatial
assert_no_sorry LeanGeometry.QValued.DLSOuterField.integrable_vertical
assert_no_sorry LeanGeometry.QValued.DLSOuterField.integrable_quadratic
assert_no_sorry LeanGeometry.QValued.MemMetricSobolev.dls_pullback
assert_no_sorry LeanGeometry.QValued.dlsRadialUnit
assert_no_sorry LeanGeometry.QValued.dlsNormalEnergy
assert_no_sorry LeanGeometry.QValued.dlsNormalPairing
assert_no_sorry LeanGeometry.QValued.dlsRadialUnit_measurable
assert_no_sorry LeanGeometry.QValued.dlsRadialUnit_norm_le
assert_no_sorry LeanGeometry.QValued.dls_radial_inner_variation
assert_no_sorry LeanGeometry.QValued.dls_scalar_outer_variation
assert_no_sorry LeanGeometry.QValued.dls_radial_outer_variation
assert_no_sorry LeanGeometry.QValued.dls_contDiff_radial
assert_no_sorry LeanGeometry.QValued.dls_fderiv_radial
assert_no_sorry LeanGeometry.QValued.dls_hasCompactSupport_radial
assert_no_sorry LeanGeometry.QValued.dls_radial_inner_sum
assert_no_sorry LeanGeometry.QValued.dlsShear
assert_no_sorry LeanGeometry.QValued.dlsShear_apply
assert_no_sorry LeanGeometry.QValued.dlsShear_det
assert_no_sorry LeanGeometry.QValued.dlsShear_equiv
assert_no_sorry LeanGeometry.QValued.dls_shear_homeo
assert_no_sorry LeanGeometry.QValued.dls_shear_compare
assert_no_sorry LeanGeometry.QValued.dlsShearLinear
assert_no_sorry LeanGeometry.QValued.dls_shear_variation
assert_no_sorry LeanGeometry.QValued.dls_shear_diffeomorphism

end LeanGeometryTests.QValuedVariation
