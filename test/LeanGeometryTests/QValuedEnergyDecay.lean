module

import LeanGeometry.GMT.QValued.DLSEnergyDecayRegularity
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedEnergyDecay
open LeanGeometry.QValued Set Metric
open scoped NNReal
section
attribute [local instance] matchingMetric
open MeasureTheory TopologicalSpace
variable {m n Q : ℕ} [NeZero m] [NeZero n] [NeZero Q]
example {Ω : Opens (Source 2)} {F : Source 2 → Sym (Source n) Q}
    (hm : IsDirMinimizing Ω F) {K : Set (Source 2)} (hK : IsCompact (closure K))
    (hs : closure K ⊆ (Ω : Set (Source 2))) :
    F =ᵐ[volume.restrict (Ω : Set (Source 2))] dlsEssentialRep F ∧
      ∃ C, HolderOnWith C (1/(Q:ℝ≥0)) (dlsEssentialRep F) K :=
  ⟨(dls_theorem_0_9_planar hm).1,(dls_theorem_0_9_planar hm).2.2 K hK hs⟩

example {Ω : Opens (Source 2)} {F : Source 2 → Sym (Source n) 1}
    (hm : IsDirMinimizing Ω F) {K : Set (Source 2)} (hK : IsCompact K)
    (hs : K ⊆ (Ω : Set (Source 2))) :
    ∃ C, LipschitzOnWith C (dlsEssentialRep F) K := by
  obtain ⟨C,h⟩ := (dls_theorem_0_9_planar hm).2.2 K
    (by rwa [hK.isClosed.closure_eq]) (by rwa [hK.isClosed.closure_eq])
  exact ⟨C,fun x hx y hy => by simpa using h x hx y hy⟩

example {c : Source 2} {δ : ℝ} (hd : δ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Source 2 → Sym (Source n) Q},
      IsDirMinimizing ⟨ball c 1,isOpen_ball⟩ F →
      ∀ x ∈ ball c δ, ∀ y ∈ ball c δ,
        matchingDist (dlsEssentialRep F x) (dlsEssentialRep F y) ≤
          C * Real.sqrt (dlsBallEnergy F c 1) * dist x y ^ (1 / (Q:ℝ)) := by
  obtain ⟨C,hC,h⟩ := dls_theorem_3_9_planar Q hd
  exact ⟨C,hC,fun {_} hm => (h hm).2⟩

example {Ω : Opens (Source m)} {F : Source m → Sym (Source n) Q}
    {α C r R : ℝ} (hC : 0 < C) (ha : α ≤ 1/C - ((m:ℝ)-2))
    (hm : IsDirMinimizing Ω F) (hc : DLSTangentialComparison Ω F C)
    {x : Source m} (hx : ball x R ⊆ (Ω : Set (Source m))) (hr : 0 < r) (hr' : r ≤ R) :
    dlsBallEnergy F x r ≤ (r / R)^((m:ℝ)-2+2*α) * dlsBallEnergy F x R :=
  dls_energy_decay hm.sobolev
    (dls_radial_inequality_of_tangential_estimate hC ha hm hc) hx hr hr'

end

assert_no_sorry LeanGeometry.QValued.dls_local_morrey
assert_no_sorry LeanGeometry.QValued.dls_planar_ae_estimate
assert_no_sorry LeanGeometry.QValued.IsDirMinimizing.planar_radial_inequality
assert_no_sorry LeanGeometry.QValued.IsDirMinimizing.planar_energy_decay
assert_no_sorry LeanGeometry.QValued.dls_theorem_0_9_planar
assert_no_sorry LeanGeometry.QValued.DLSRadialInequality.mono
assert_no_sorry LeanGeometry.QValued.dls_theorem_0_9_of_radial_inequality
assert_no_sorry LeanGeometry.QValued.DLSTangentialComparison
assert_no_sorry LeanGeometry.QValued.IsDirMinimizing.planar_tangential_comparison
assert_no_sorry LeanGeometry.QValued.dls_radial_inequality_of_tangential_estimate
assert_no_sorry LeanGeometry.QValued.dls_interior_holder_of_tangential_estimate
assert_no_sorry LeanGeometry.QValued.dls_ac_growth
assert_no_sorry LeanGeometry.QValued.DLSRadialInequality
assert_no_sorry LeanGeometry.QValued.dls_energy_decay
assert_no_sorry LeanGeometry.QValued.IsSobolevBound.paste_bounded
assert_no_sorry LeanGeometry.QValued.IsLeastSobolevBound.paste_bounded
assert_no_sorry LeanGeometry.QValued.IsLeastSobolevBound.mono_bounded
assert_no_sorry LeanGeometry.QValued.HasDirichletEnergy.paste_bounded
assert_no_sorry LeanGeometry.QValued.IsDirMinimizing.mono_bounded
assert_no_sorry LeanGeometry.QValued.DLSInteriorHolder
assert_no_sorry LeanGeometry.QValued.dls_interior_holder_of_local
assert_no_sorry LeanGeometry.QValued.dls_interior_holder_of_radial_inequality
assert_no_sorry LeanGeometry.QValued.dls_theorem_0_9_planar_local
assert_no_sorry LeanGeometry.QValued.dls_holder_of_radial_inequality
assert_no_sorry LeanGeometry.QValued.dls_theorem_3_9_planar

end LeanGeometryTests.QValuedEnergyDecay
