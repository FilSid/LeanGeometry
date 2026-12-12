module

public import LeanGeometry.GMT.QValued.DLSIsolatedTransfer
public import LeanGeometry.GMT.QValued.DLSIsolatedInduction
import LeanGeometry.GMT.QValued.DLSBranchSplit
import LeanGeometry.GMT.QValued.DLSRateTangent
import LeanGeometry.GMT.QValued.DLSCylindricalTangent

/-! # De Lellis–Spadaro Theorem 0.12

The unique planar tangent controls every sufficiently small circle.
Separated families give two lower multiplicities on the disk. A single
irreducible family instead gives lower multiplicity on a branched cover.
Local constancy descends through its power map off the branch point.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TauCeti InnerProductSpace TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {n P Q : ℕ} {Ω : Opens (Source 2)} {f g : Source 2 → Sym (Source n) Q}
local notation "μΩ" => volume.restrict (Ω : Set (Source 2))

variable {x y : Source 2} {r R α : ℝ}
local notation "X" => Source 2
variable {K L : ℕ} {A B' : Sym (Source n) Q}
local notation "Y" => Source n
local notation "Z" => Sym Y Q
local notation "o" => Sym.replicate Q (0:Y)

local notation "𝔹" => ball (0:X) 1
local notation "𝒟" => dlsUnitBall X
local notation "𝔻" => ball (0:ℂ) 1
local notation "𝒰" => dlsUnitBall ℂ
local notation "μ" => volume.restrict 𝔻

local notation "𝔹c" => closedBall (0:X) 1
local notation "ν" => volume.restrict 𝔹
variable {ι : Type} [Fintype ι] {k : ι → ℕ}
local notation "𝔓" => (𝔹c \ {(0:X)})
variable {a A₀ : Source 2 → ∀ i, Sym (Source n) (k i)} {δ : Source 2 → ℝ}
local notation "𝕊" => sphere (0:X) 1
local notation "𝕊₂" => sphere (0:X) (1/2)
variable {c : Source 2 → ℝ} {ε : ℝ}

variable [NeZero n] [NeZero Q]

/-- The collapsed case of the induction in §5.3. -/
theorem IsDLSCenteredMinimizer.isolated_support (h : IsDLSCenteredMinimizer Ω f)
    (hx : x ∈ (Ω : Set X)) (hz : f x = o) (ih : DLSLowerSupports Q n) :
    DLSFixedSupport f x := by
  obtain ⟨R,hR,hsub⟩ := Metric.isOpen_iff.mp Ω.isOpen x hx
  have hm := h.minimizing hsub
  have hc := h.continuousOn.mono hsub
  have hD (r : ℝ) (hr : r ∈ Ioo 0 R) : 0 < dlsBallEnergy f x r :=
    dls_ball_energy_pos isBounded_ball hm hc (Subset.rfl : ball x R ⊆ ball x R)
      hz (h.nonzero hR hsub) hr
  obtain ⟨α,g,hα,hg,ht⟩ := dls_theorem_5_3 hm hc hR hz hD
  obtain ⟨ρ,_,_,hρ⟩ := exists_seq_strictAnti_tendsto_nhdsWithin (0:ℝ)
  have hu : TendstoLocallyUniformly (fun j => dlsBlowup f x (ρ j)) g atTop := by
    apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
    intro K hK
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    exact hρ.eventually (Metric.tendstoUniformlyOn_iff.mp
      (tendstoLocallyUniformly_iff_forall_isCompact.mp ht K hK) ε hε)
  have hcenter := dls_blowup_centered h.centered hu
  have hhom : IsDLSHomogeneous g 0 1 α := by
    intro y _ t ht _
    simpa only [sub_zero,zero_add] using hg.homogeneous y t ht
  have hn := HasDirichletEnergy.exists_nonzero (Ω:=𝒟) isBounded_ball hg.unit_energy one_pos
  have happrox := fun ε hε => dls_angular_approximation hm hc hR hz hD ht (ε:=ε) hε
  rcases dls_branch_split hα hg.continuous.continuousOn hhom
    (hg.minimizing 𝒟 isBounded_ball) (fun y _ => hcenter y) hn with
    ⟨K,L,hK,hL,he,U,V,hU,hV,hadd,hd⟩ | ⟨P,K,hP,hK,he,A,hA,hadd,hd⟩
  · exact dls_isolated_from_split happrox hK hL he hU hV hadd hd ih
  · exact dls_isolated_from_cover happrox hP hK he hA hadd hd ih

/-- De Lellis–Spadaro Theorem 0.12. For a planar Dirichlet minimizer the
singular set is relatively closed and discrete, and is finite in each
compact subset of the domain. No regularity of the representative or of
the boundary of the open set is required. -/
theorem dls_theorem_0_12 (hmin : IsDirMinimizing Ω f) :
    IsClosed ((Subtype.val : Ω → X) ⁻¹' dlsSingularSet Ω f) ∧
    IsDiscrete (dlsSingularSet Ω f) ∧ dimH (dlsSingularSet Ω f) = 0 ∧
    ∀ K : Set X, IsCompact K → K ⊆ (Ω : Set X) → (K ∩ dlsSingularSet Ω f).Finite :=
  dls_theorem_0_12_of_centered
    (fun _ _ _ {_ _ _} h hx hz ih => h.isolated_support hx hz ih) hmin

end LeanGeometry.QValued
