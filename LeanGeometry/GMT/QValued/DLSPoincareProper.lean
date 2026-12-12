module

public import LeanGeometry.GMT.QValued.DLSPoincareRiemannian

/-!
# Metric boundedness on proper manifolds

If the ambient metric is proper, ordinary boundedness gives the compact
closure used in Step 5 of Proposition 4.9. The metric may be any compatible
proper metric. The gradient norms and volume still use the Riemannian metric.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Filter Set Metric TopologicalSpace Bundle FiberBundle TauCeti
open scoped NNReal ENNReal Topology Manifold RealInnerProductSpace

variable {m : ℕ} {M : Type*} [MetricSpace M] [ProperSpace M] [ChartedSpace (Source (m+1)) M]
    [IsManifold 𝓘(ℝ, Source (m+1)) 1 M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Source (m+1)) x)]
    [IsContinuousRiemannianBundle (Source (m+1)) (fun x : M => TangentSpace 𝓘(ℝ, Source (m+1)) x)]
local notation "X" => Source (m+1)
local notation "J" => 𝓘(ℝ, X)
local notation "vol" => riemannianVolume J M

variable {U : Set M} {p : ℝ≥0}

/-- DLS Proposition 2.12 with boundedness taken in a proper metric. -/
theorem dls_proposition_2_12 (Q n : ℕ) [NeZero Q] [NeZero n]
    (ho : IsOpen U) (hc : IsConnected U) (hb : Bornology.IsBounded U)
    (hl : IsDLSRiemannianLipschitzDomain m U)
    (hp : 1 ≤ p) (hm : p < ↑(m+1 : ℕ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : ∀ x : M, TangentSpace J x ≃ₗᵢ[ℝ] X)
      (f : M → Sym (Source n) Q), MemDLSRiemannianSobolev F U p f →
      ∃ G b, DLSFrameGradients F U p f G ∧ DLSLeastFrameBound U p G b ∧
        MemLp (dlsFrameSize b) p ((vol).restrict U) ∧
        ∃ T, MemLp (fun x => matchingDist (f x) T) (dlsSobolevExponent (m+1) p)
          ((vol).restrict U) ∧
        (eLpNorm (fun x => matchingDist (f x) T) (dlsSobolevExponent (m+1) p)
          ((vol).restrict U)).toReal ≤ C * (eLpNorm (dlsFrameSize b) p ((vol).restrict U)).toReal :=
  dls_proposition_4_9 Q n ho hc hb.isCompact_closure hl hp hm

end LeanGeometry.QValued
