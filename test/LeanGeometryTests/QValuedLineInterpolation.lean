module

import LeanGeometry.GMT.QValued.DLSLineAndHigher
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedLineInterpolation
open LeanGeometry.QValued Set Metric
open scoped NNReal
section
attribute [local instance] matchingMetric
open MeasureTheory
section
variable {d n Q : ℕ} [NeZero Q] [NeZero n]
local notation "X" => Source (d+1)
local notation "S" => (sphere (0:X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "Z" => Sym (Source n) Q
local notation "𝔹" => ball (0:X) 1
example (f g : S → Z) (hf : MemSphereSobolev 2 f) (hg : MemSphereSobolev 2 g)
    (x : X) (R ε : ℝ) (hR : 0 < R) (he : 0 < ε) (he' : ε < 1) :
    ∃ (F G C D : ℝ) (h : X → Z),
      HasSphereDirichletEnergy (R*(1-ε)) f F ∧ HasSphereDirichletEnergy R g G ∧
      0 < C ∧ HasDirichletEnergy (dlsAnnulus x (R*(1-ε)) R) h D ∧
      HasSobolevTrace (dlsAnnulus x (R*(1-ε)) R) h (dlsAnnulusData x (R*(1-ε)) f g) ∧
      D ≤ C * ε * R * (F + G) +
        C / (ε*R) * (R^d * ∫ θ : S, matchingDist (f θ) (g θ)^2 ∂σ) := by
  obtain ⟨C,hC,h⟩ := dls_lemma_2_15_all d Q n
  obtain ⟨F,hF,-⟩ := hf.existsUnique_sphereEnergy (R*(1-ε))
  obtain ⟨G,hG,-⟩ := hg.existsUnique_sphereEnergy R
  obtain ⟨u,D,hu⟩ := h x R ε hR he he' f g F G hF hG
  exact ⟨F,G,C,D,u,hF,hG,hC,hu⟩
example : ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∀ f g : S → Z, MemSphereSobolev 2 f → MemSphereSobolev 2 g →
    ∃ (F G D : ℝ) (h : X → Z), HasSphereDirichletEnergy 1 f F ∧
      HasSphereDirichletEnergy 1 g G ∧ HasDirichletEnergy (dlsAnnulus (0:X) (1-ε) 1) h D ∧
      HasSobolevTrace (dlsAnnulus (0:X) (1-ε) 1) h (dlsAnnulusData (0:X) (1-ε) f g) ∧
      D ≤ C * (ε * F + ε * G + ε⁻¹ * ∫ θ : S, matchingDist (f θ) (g θ)^2 ∂σ) := by
  obtain ⟨C,hC,h⟩ := dls_lemma_4_12_all d Q n
  refine ⟨C,hC,fun ε he he' f g hf hg => ?_⟩
  obtain ⟨F,hF,-⟩ := hf.existsUnique_sphereEnergy 1
  obtain ⟨G,hG,-⟩ := hg.existsUnique_sphereEnergy 1
  obtain ⟨u,D,hu⟩ := h ε he he' f g F G hF hG
  exact ⟨F,G,D,u,hF,hG,hu⟩
example : ∃ C : ℝ, 0 < C ∧ ∀ (g : S → Z) (G : ℝ), HasSphereDirichletEnergy 1 g G →
      ∃ (h : X → Z) (D : ℝ), HasDirichletEnergy 𝔹 h D ∧
        HasSobolevTrace ⟨𝔹,isOpen_ball⟩ h (g ∘ dlsDirection 0) ∧
        D ≤ C * G + C * ∫ θ : S, matchingDist (g θ) (Sym.replicate Q 0) ^ 2 ∂σ :=
  dls_corollary_2_16_all d Q n
end
example {n Q : ℕ} (g : sphere (0 : Source 1) 1 → Sym (Source n) Q) :
    HasSphereDirichletEnergy 1 g 0 := dls_line_sphere_energy _ _
example {n Q : ℕ} (g : sphere (0 : Source 1) 1 → Sym (Source n) Q) :
    ∃ (h : Source 1 → Sym (Source n) Q) (D : ℝ), HasDirichletEnergy (ball 0 1) h D ∧
      HasSobolevTrace ⟨ball 0 1,isOpen_ball⟩ h (g ∘ dlsDirection 0) ∧
      D ≤ ∫ θ, matchingDist (g θ) (Sym.replicate Q 0)^2 ∂(volume : Measure (Source 1)).toSphere :=
  dls_line_filling g
end

assert_no_sorry LeanGeometry.QValued.dls_line_sphere_finite
assert_no_sorry LeanGeometry.QValued.dls_line_sphere_energy
assert_no_sorry LeanGeometry.QValued.dls_line_direction
assert_no_sorry LeanGeometry.QValued.dls_line_direction_local
assert_no_sorry LeanGeometry.QValued.dls_line_lift_energy
assert_no_sorry LeanGeometry.QValued.dls_line_integral
assert_no_sorry LeanGeometry.QValued.dls_line_annulus
assert_no_sorry LeanGeometry.QValued.dls_line_filling
assert_no_sorry LeanGeometry.QValued.dls_lemma_2_15_all
assert_no_sorry LeanGeometry.QValued.dls_lemma_4_12_all
assert_no_sorry LeanGeometry.QValued.dls_corollary_2_16_all

end LeanGeometryTests.QValuedLineInterpolation
