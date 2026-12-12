module

public import LeanGeometry.GMT.QValued.DLSPoincareRiemannian
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import Mathlib.Analysis.Normed.Module.Connected

/-! # The Poincaré inequality on the round sphere

The sphere carries the stereographic atlas, the Riemannian metric induced
by the inclusion and its Riemannian volume. Its boundary is empty as a
domain in itself. Compactness and connectedness give the hypotheses of 4.9.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric TopologicalSpace Bundle TauCeti
open scoped NNReal ENNReal Manifold

variable {m : ℕ} {p : ℝ≥0}
local notation "X" => Source (m+1)
local notation "S" => (sphere (0 : Source (m+2)) 1 : Type)
local notation "J" => 𝓘(ℝ, X)

private theorem sphere_dimension (m : ℕ) : Fact (Module.finrank ℝ (Source (m+2)) = m+1+1) :=
  ⟨by simp [Source]⟩
attribute [local instance] sphere_dimension
local notation "μ" => riemannianVolume J S

set_option maxHeartbeats 800000 in
/-- DLS 2.12 on the unit sphere of dimension m+1 with its induced round metric. -/
theorem dls_poincare_sphere (Q n : ℕ) [NeZero Q] [NeZero n]
    (hp : 1 ≤ p) (hm : p < ↑(m+1 : ℕ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : ∀ x : S, TangentSpace J x ≃ₗᵢ[ℝ] X)
      (f : S → Sym (Source n) Q), MemDLSRiemannianSobolev F univ p f →
      ∃ G b, DLSFrameGradients F univ p f G ∧ DLSLeastFrameBound univ p G b ∧
        MemLp (dlsFrameSize b) p μ ∧
        ∃ T, MemLp (fun x => matchingDist (f x) T) (dlsSobolevExponent (m+1) p) μ ∧
        (eLpNorm (fun x => matchingDist (f x) T) (dlsSobolevExponent (m+1) p) μ).toReal ≤
          C * (eLpNorm (dlsFrameSize b) p μ).toReal := by
  have hdim : 1 < Module.rank ℝ (Source (m+2)) := by
    rw [← Module.finrank_eq_rank]
    norm_cast
    simp [Source]
  have : ConnectedSpace S := isConnected_iff_connectedSpace.mp
    (isConnected_sphere hdim 0 (show (0 : ℝ) ≤ 1 by norm_num))
  have hl : IsDLSRiemannianLipschitzDomain m (univ : Set S) := by
    intro x hx
    simp at hx
  have h := dls_proposition_4_9 Q n isOpen_univ isConnected_univ
    (isCompact_univ.closure) hl hp hm
  simpa only [Measure.restrict_univ] using h

end LeanGeometry.QValued
