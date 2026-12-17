module

import LeanGeometry.GMT.QValued.DLSApproxDiffChainRule
import LeanGeometry.GMT.QValued.DLSApproxDiffChange
import LeanGeometry.GMT.QValued.DLSApproxDiffOrthonormal
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedApproxDiff
open LeanGeometry.QValued MeasureTheory Filter Metric Set Topology TopologicalSpace
open scoped ENNReal NNReal
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω : Opens (Source m)} {p : ℝ≥0∞} {x : Source m}
  {f : Source m → Sym (Source n) Q} {a : Fin Q → Source n}
  {L : Fin Q → Source m →L[ℝ] Source n}
local notation "U" => (Ω : Set (Source m))
local notation "ν" => volume.restrict U

example (hf : MemMetricSobolev Ω p f) :
    ∀ᵐ y ∂ν, ∃ b M, HasApproxQFDerivAt f b M y := dls_corollary_2_7_open hf

example {φ ψ : Source m → Source m} (hf : HasApproxQFDerivAt f a L (φ x))
    (hφ : ContDiffAt ℝ 1 φ x) (hψ : ContDiffAt ℝ 1 ψ (φ x))
    (hi : ∀ᶠ y in 𝓝 x, ψ (φ y) = y) :
    HasApproxQFDerivAt (f ∘ φ) a (fun i => (L i).comp (fderiv ℝ φ x)) x :=
  hf.comp hφ hψ hi

example (hf : HasApproxQFDerivAt f a L x) {Ψ : Source m × Source n → ℝ}
    {D : Fin Q → (Source m × Source n) →L[ℝ] ℝ}
    (hΨ : ∀ i, HasFDerivAt Ψ (D i) (x,a i))
    (hc : ∀ i j, Ψ (x,a i) = Ψ (x,a j) →
      (D i).comp ((ContinuousLinearMap.id ℝ (Source m)).prod (L i)) =
        (D j).comp ((ContinuousLinearMap.id ℝ (Source m)).prod (L j))) :
    HasApproxQFDerivAt (fun y => (f y).map (fun v => Ψ (y,v))) (fun i => Ψ (x,a i))
      (fun i => (D i).comp ((ContinuousLinearMap.id ℝ (Source m)).prod (L i))) x :=
  (hf.map_iff hΨ).mpr hc

example (hf : HasApproxQFDerivAt f a L x)
    {G : (Fin Q → Source n) → ℝ} {D : (Fin Q → Source n) →L[ℝ] ℝ}
    (hsym : ∀ v (q : Equiv.Perm (Fin Q)), G (v ∘ q) = G v) (hG : HasFDerivAt G D a) :
    ∃ V, DLSDensityOne V x ∧ HasFDerivWithinAt (fun y => G (sheets (f y)))
      (D.comp (ContinuousLinearMap.pi L)) V x := hf.symmetric_comp hsym hG

example (hb : Bornology.IsBounded U) (hf : MemMetricSobolev Ω p f)
    {b : Fin m → Source m → ℝ} (hc : IsLeastSobolevBound Ω p f b) :
    ∀ᵐ y ∂ν, ∀ a' L', HasApproxQFDerivAt f a' L' y → ∀ j, b j y ^ 2 =
      ∑ i, ‖L' i (EuclideanSpace.single j 1)‖ ^ 2 := dls_partial_sq_eq_sheet_sum hb hf hc

example (hb : Bornology.IsBounded U) (hf : MemMetricSobolev Ω 2 f) :
    ∃ (c : Fin m → Source m → ℝ) (b : Source m → Fin Q → Source n)
        (M : Source m → Fin Q → Source m →L[ℝ] Source n),
      IsLeastSobolevBound Ω 2 f c ∧
      (∀ᵐ y ∂ν, HasApproxQFDerivAt f (b y) (M y) y ∧
        ∀ j, c j y ^ 2 = ∑ i, ‖M y i (EuclideanSpace.single j 1)‖ ^ 2) ∧
      IntegrableOn (fun y => ∑ j, ∑ i, ‖M y i (EuclideanSpace.single j 1)‖ ^ 2) U ∧
      HasDirichletEnergy Ω f (∫ y in U,
        ∑ j, ∑ i, ‖M y i (EuclideanSpace.single j 1)‖ ^ 2) := dls_proposition_2_17 hb hf

example {ι : Type} [Fintype ι] (e : OrthonormalBasis ι ℝ (Source m)) :
    ∑ j, ∑ i, ‖L i (e j)‖ ^ 2 = ∑ i, ‖dlsSheetMatrix (L i)‖ ^ 2 :=
  dls_remark_2_18 L e

example (hb : Bornology.IsBounded U) (hf : MemMetricSobolev Ω p f)
    {b : Fin m → Source m → ℝ} (hc : IsLeastSobolevBound Ω p f b) :
    ∀ᵐ y ∂ν, ∀ a' L', HasApproxQFDerivAt f a' L' y →
      (∀ j, matchingDist (unorderedTuple (fun i => L' i (EuclideanSpace.single j 1)))
        (Sym.replicate Q 0) = b j y) ∧
      matchingDist (unorderedTuple (fun i => dlsSheetMatrix (L' i))) (Sym.replicate Q 0) =
        dlsGradientSize b y := dls_remark_2_19 hb hf hc

assert_no_sorry LeanGeometry.QValued.HasApproxQFDerivAt
assert_no_sorry LeanGeometry.QValued.hasApproxQFDerivAt_iff
assert_no_sorry LeanGeometry.QValued.HasApproxQFDerivAt.eq_of_eq
assert_no_sorry LeanGeometry.QValued.HasApproxQFDerivAt.unique
assert_no_sorry LeanGeometry.QValued.dls_corollary_2_7
assert_no_sorry LeanGeometry.QValued.dls_density_one_univ
assert_no_sorry LeanGeometry.QValued.HasQFDerivAt.approx
assert_no_sorry LeanGeometry.QValued.HasApproxQFDerivAt.map_iff
assert_no_sorry LeanGeometry.QValued.HasApproxQFDerivAt.symmetric_comp
assert_no_sorry LeanGeometry.QValued.dls_proposition_2_8_counterexample
assert_no_sorry LeanGeometry.QValued.DLSDensityOne.preimage
assert_no_sorry LeanGeometry.QValued.HasApproxQFDerivAt.comp
assert_no_sorry LeanGeometry.QValued.DLSDensityOne
assert_no_sorry LeanGeometry.QValued.dls_ae_density_one
assert_no_sorry LeanGeometry.QValued.dls_density_one_iff
assert_no_sorry LeanGeometry.QValued.DLSDensityOne.inter
assert_no_sorry LeanGeometry.QValued.DLSDensityOne.uniqueDiff
assert_no_sorry LeanGeometry.QValued.MemMetricSobolev.ae_of_differentiable_coincidences
assert_no_sorry LeanGeometry.QValued.dls_corollary_2_7_open
assert_no_sorry LeanGeometry.QValued.dls_partial_sq_eq_sheet_sum
assert_no_sorry LeanGeometry.QValued.dls_dirichlet_of_approx
assert_no_sorry LeanGeometry.QValued.dls_proposition_2_17
assert_no_sorry LeanGeometry.QValued.IsWeakPartial.mono
assert_no_sorry LeanGeometry.QValued.MemMetricSobolev.mono
assert_no_sorry LeanGeometry.QValued.IsLeastSobolevBound.ae_eq_on_eq
assert_no_sorry LeanGeometry.QValued.MemMetricSobolev.ae_of_lipschitz_coincidences
assert_no_sorry LeanGeometry.QValued.dlsSheetMatrix
assert_no_sorry LeanGeometry.QValued.dls_sheet_matrix_norm_sq
assert_no_sorry LeanGeometry.QValued.dls_remark_2_18
assert_no_sorry LeanGeometry.QValued.dls_dirichlet_of_frame
assert_no_sorry LeanGeometry.QValued.dls_matching_zero_sq
assert_no_sorry LeanGeometry.QValued.dls_remark_2_19
assert_no_sorry LeanGeometry.QValued.HasQFDerivAt.metric_speed
assert_no_sorry LeanGeometry.QValued.HasQFDerivAt.sq_norm_comp
assert_no_sorry LeanGeometry.QValued.dls_lipschitz_sheet_energy

end LeanGeometryTests.QValuedApproxDiff
