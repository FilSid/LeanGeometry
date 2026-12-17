module

import LeanGeometry.GMT.QValued.DLSPoincareChart
import LeanGeometry.GMT.QValued.DLSPoincareGlue
import LeanGeometry.GMT.QValued.DLSPoincareProper
import LeanGeometry.GMT.QValued.DLSPoincareSphere
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedPoincareManifold
open LeanGeometry.QValued MeasureTheory Metric Set TopologicalSpace Bundle TauCeti
open scoped NNReal ENNReal Manifold

variable {m : ℕ} {p : ℝ≥0}

section
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (Source (m+1)) M]
    [IsManifold 𝓘(ℝ, Source (m+1)) 1 M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Source (m+1)) x)]
    [IsContinuousRiemannianBundle (Source (m+1)) (fun x : M => TangentSpace 𝓘(ℝ, Source (m+1)) x)]
local notation "X" => Source (m+1)
local notation "J" => 𝓘(ℝ, X)
local notation "vol" => riemannianVolume J M

example (Q n : ℕ) [NeZero Q] [NeZero n] {U : Set M}
    (ho : IsOpen U) (hc : IsConnected U) (hk : IsCompact (closure U))
    (hl : IsDLSRiemannianLipschitzDomain m U) (hp : 1 ≤ p) (hm : p < ↑(m+1 : ℕ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : ∀ x : M, TangentSpace J x ≃ₗᵢ[ℝ] X)
      (f : M → Sym (Source n) Q), MemDLSRiemannianSobolev F U p f →
      ∃ G b, DLSFrameGradients F U p f G ∧ DLSLeastFrameBound U p G b ∧
        MemLp (dlsFrameSize b) p ((vol).restrict U) ∧
        ∃ T, MemLp (fun x => matchingDist (f x) T) (dlsSobolevExponent (m+1) p)
          ((vol).restrict U) ∧
        (eLpNorm (fun x => matchingDist (f x) T) (dlsSobolevExponent (m+1) p)
          ((vol).restrict U)).toReal ≤ C * (eLpNorm (dlsFrameSize b) p ((vol).restrict U)).toReal :=
  dls_proposition_4_9 Q n ho hc hk hl hp hm
end

section
local notation "S" => (sphere (0 : Source 3) 1 : Type)
local notation "J" => 𝓘(ℝ, Source 2)

set_option maxHeartbeats 700000 in
example (Q n : ℕ) [NeZero Q] [NeZero n] :
    letI : Fact (Module.finrank ℝ (Source 3) = 2+1) := ⟨by simp [Source]⟩
    let μ := riemannianVolume J S
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : ∀ x : S, TangentSpace J x ≃ₗᵢ[ℝ] Source 2)
      (f : S → Sym (Source n) Q), MemDLSRiemannianSobolev F univ 1 f →
      ∃ G b, DLSFrameGradients F univ 1 f G ∧ DLSLeastFrameBound univ 1 G b ∧
        MemLp (dlsFrameSize b) 1 μ ∧
        ∃ T, MemLp (fun x => matchingDist (f x) T) 2 μ ∧
        (eLpNorm (fun x => matchingDist (f x) T) 2 μ).toReal ≤
          C * (eLpNorm (dlsFrameSize b) 1 μ).toReal := by
  have he : dlsSobolevExponent 2 1 = 2 := by
    apply NNReal.eq
    unfold dlsSobolevExponent
    rw [NNReal.coe_div,NNReal.coe_sub (by norm_num)]
    norm_num
  simpa only [he,ENNReal.coe_one,ENNReal.coe_ofNat] using
    dls_poincare_sphere (m := 1) Q n (p := 1) le_rfl (by norm_num)
end
section
variable {M : Type*} [MetricSpace M] [ProperSpace M] [ChartedSpace (Source (m+1)) M]
    [IsManifold 𝓘(ℝ, Source (m+1)) 1 M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Source (m+1)) x)]
    [IsContinuousRiemannianBundle (Source (m+1)) (fun x : M => TangentSpace 𝓘(ℝ, Source (m+1)) x)]
local notation "X" => Source (m+1)
local notation "J" => 𝓘(ℝ, X)
local notation "vol" => riemannianVolume J M

example (Q n : ℕ) [NeZero Q] [NeZero n] {U : Set M}
    (ho : IsOpen U) (hc : IsConnected U) (hb : Bornology.IsBounded U)
    (hl : IsDLSRiemannianLipschitzDomain m U) (hp : 1 ≤ p) (hm : p < ↑(m+1 : ℕ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : ∀ x : M, TangentSpace J x ≃ₗᵢ[ℝ] X)
      (f : M → Sym (Source n) Q), MemDLSRiemannianSobolev F U p f →
      ∃ G b, DLSFrameGradients F U p f G ∧ DLSLeastFrameBound U p G b ∧
        MemLp (dlsFrameSize b) p ((vol).restrict U) ∧
        ∃ T, MemLp (fun x => matchingDist (f x) T) (dlsSobolevExponent (m+1) p)
          ((vol).restrict U) ∧
        (eLpNorm (fun x => matchingDist (f x) T) (dlsSobolevExponent (m+1) p)
          ((vol).restrict U)).toReal ≤ C * (eLpNorm (dlsFrameSize b) p ((vol).restrict U)).toReal :=
  dls_proposition_2_12 Q n ho hc hb hl hp hm
end
assert_no_sorry LeanGeometry.QValued.DLSLocalPoincare
assert_no_sorry LeanGeometry.QValued.DLSLocalPoincare.union
assert_no_sorry LeanGeometry.QValued.dls_poincare_of_local
assert_no_sorry LeanGeometry.QValued.dls_riemannian_volume_comparison
assert_no_sorry LeanGeometry.QValued.dlsChartVector
assert_no_sorry LeanGeometry.QValued.dls_chartVector_bound
assert_no_sorry LeanGeometry.QValued.dlsFramePartial
assert_no_sorry LeanGeometry.QValued.DLSFrameGradients
assert_no_sorry LeanGeometry.QValued.DLSFrameBound
assert_no_sorry LeanGeometry.QValued.DLSLeastFrameBound
assert_no_sorry LeanGeometry.QValued.dlsFrameSize
assert_no_sorry LeanGeometry.QValued.MemDLSRiemannianSobolev
assert_no_sorry LeanGeometry.QValued.DLSFrameBound.exists_least
assert_no_sorry LeanGeometry.QValued.DLSFrameBound.memLp
assert_no_sorry LeanGeometry.QValued.DLSFrameBound.le_size
assert_no_sorry LeanGeometry.QValued.dls_riemannian_chart_bounds
assert_no_sorry LeanGeometry.QValued.dls_riemannian_open_pos
assert_no_sorry LeanGeometry.QValued.IsDLSRiemannianLipschitzDomain
assert_no_sorry LeanGeometry.QValued.IsDLSRiemannianLipschitzDomain.patch
assert_no_sorry LeanGeometry.QValued.dls_poincare_riemannian
assert_no_sorry LeanGeometry.QValued.dls_proposition_4_9
assert_no_sorry LeanGeometry.QValued.dls_poincare_sphere
assert_no_sorry LeanGeometry.QValued.dls_proposition_2_12

end LeanGeometryTests.QValuedPoincareManifold
