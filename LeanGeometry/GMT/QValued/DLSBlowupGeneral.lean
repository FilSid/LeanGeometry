module

public import LeanGeometry.GMT.QValued.DLSBlowup
public import LeanGeometry.GMT.QValued.DLSUniformComparison

/-! # DLS Theorem 3.19 in every positive source dimension -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω : Opens (Source m)} {f g : Source m → Sym (Source n) Q}
  {a : Source m → Fin Q → Source n} {L : Source m → Fin Q → Source m →L[ℝ] Source n}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))

variable {U : Opens (Source m)} {x c y : Source m} {r k s R : ℝ}
local notation "X" => Source m
local notation "μU" => volume.restrict (U : Set (Source m))

variable {α β : ℝ}
local notation "S" => sphere (0:X) 1
local notation "σ" => Measure.toSphere (volume : Measure X)

local notation "V" => (Opens.mk (ball x R) isOpen_ball)
local notation "𝓝₊" => 𝓝[>] (0:ℝ)

variable {u : ℕ → Source m → Sym (Source n) Q}

variable {ρ : ℕ → ℝ}
local notation "γ" => ((m:ℝ)-2+2*α)

variable [NeZero m] [NeZero n] [NeZero Q]

/-- Theorem 3.19 on any ball and for any positive scales tending to zero.
The convergence is locally uniform on the entire rescaled space. -/
theorem dls_theorem_3_19
    (hmin : IsDirMinimizing V f) (hc : ContinuousOn f (ball x R))
    (hR : 0 < R) (hz : f x = Sym.replicate Q 0)
    (hD : ∀ r ∈ Ioo 0 R, 0 < dlsBallEnergy f x r) :
    ∃ α : ℝ, 0 < α ∧ HasDLSBlowupLimit f x α := by
  obtain ⟨β,hβ,_,_,_,hd⟩ := dls_radial_exponent_uniform m Q
  obtain ⟨α,ha,_,h⟩ := dls_theorem_3_19_of_radial_inequality hβ (hd n) hmin hc hR hz hD
  exact ⟨α,ha,h⟩

/-- Theorem 3.19 for the canonical representative of a Sobolev map.
No continuity hypothesis is imposed on the chosen pointwise version. -/
theorem dls_representative_blowup
    (hmin : IsDirMinimizing V f) (hR : 0 < R) (hz : dlsEssentialRep f x = Sym.replicate Q 0)
    (hD : ∀ r ∈ Ioo 0 R, 0 < dlsBallEnergy f x r) :
    ∃ α : ℝ, 0 < α ∧ HasDLSBlowupLimit (dlsEssentialRep f) x α := by
  obtain ⟨β,hβ,_,_,_,hd⟩ := dls_radial_exponent_uniform m Q
  obtain ⟨α,ha,_,h⟩ := dls_representative_blowup_of_radial_inequality hβ (hd n) hmin hR hz hD
  exact ⟨α,ha,h⟩

end LeanGeometry.QValued
