module

import LeanGeometry.GMT.QValued.DLSSmallFilling
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedSmallFilling
open LeanGeometry.QValued Metric MeasureTheory Set
variable {d n Q : ℕ}
local notation "X" => Source (d+1)
local notation "S" => (sphere (0:X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "𝔹" => ball (0:X) 1
example (hd : 3 ≤ d+1) (Q n : ℕ) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ C < 1 / (((d+1:ℕ):ℝ)-2) ∧
      ∀ (g : S → Sym (Source n) Q) (G : ℝ), HasSphereDirichletEnergy 1 g G →
      ∀ P : Source n, (∫ θ : S, matchingDist (g θ) (Sym.replicate Q P) ^ 2 ∂σ) ≤ M * G →
      ∃ (h : X → Sym (Source n) Q) (D : ℝ),
        HasDirichletEnergy 𝔹 h D ∧
        HasSobolevTrace ⟨𝔹,isOpen_ball⟩ h (g ∘ dlsDirection 0) ∧ D ≤ C * G :=
  dls_small_filling hd Q n M hM
example (hd : 3 ≤ d+1) (g : S → Sym (Source n) Q) (G : ℝ)
    (hg : HasSphereDirichletEnergy 1 g G) (P : Source n) {δ : ℝ} (hδ : δ ∈ Ioo (0:ℝ) 1) :
    ∃ D, HasDirichletEnergy 𝔹 (dlsCompress δ P (g ∘ dlsDirection 0)) D ∧
      D ≤ ((1-δ)*(1/(((d+1:ℕ):ℝ)-2)) + δ*(1/((d+1:ℕ):ℝ))) * G +
        4*δ^2*(1/((d+1:ℕ):ℝ)) * ∫ θ : S, matchingDist (g θ) (Sym.replicate Q P)^2 ∂σ :=
  hg.compression hd P hδ

assert_no_sorry LeanGeometry.QValued.dls_radial_normal_zero
assert_no_sorry LeanGeometry.QValued.dlsCompressionFactor
assert_no_sorry LeanGeometry.QValued.dlsCompress
assert_no_sorry LeanGeometry.QValued.dlsCompressionLinear
assert_no_sorry LeanGeometry.QValued.dls_compression_factor_range
assert_no_sorry LeanGeometry.QValued.dls_compression_target_short
assert_no_sorry LeanGeometry.QValued.MemMetricSobolev.compress
assert_no_sorry LeanGeometry.QValued.HasApproxQFDerivAt.compress
assert_no_sorry LeanGeometry.QValued.dls_compression_sheet
assert_no_sorry LeanGeometry.QValued.dls_integral_direction
assert_no_sorry LeanGeometry.QValued.HasSphereDirichletEnergy.compression
assert_no_sorry LeanGeometry.QValued.dls_compression_trace
assert_no_sorry LeanGeometry.QValued.dls_small_filling

end LeanGeometryTests.QValuedSmallFilling
