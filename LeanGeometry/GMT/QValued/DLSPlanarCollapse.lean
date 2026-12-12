module

public import LeanGeometry.GMT.QValued.DLSPlanarCollapseZero
public import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Compactness.Lindelof

/-! # DLS Proposition 3.22 in dimension two -/

public section
noncomputable section
namespace LeanGeometry.QValued
open InnerProductSpace TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {n Q : ℕ} {Ω : Opens (Source 2)} {f g : Source 2 → Sym (Source n) Q}
local notation "μΩ" => volume.restrict (Ω : Set (Source 2))

variable {x y : Source 2} {r R α : ℝ}
local notation "X" => Source 2
variable {K L : ℕ} {A B' : Sym (Source n) Q}
local notation "Y" => Source n
local notation "Z" => Sym Y Q
local notation "o" => Sym.replicate Q (0:Y)


/-- A set with no interior accumulation point meets each compact subset
of the domain in finitely many points. -/
theorem dls_locally_finite_of_eventually {S U : Set X}
    (hs : S ⊆ U) (h : ∀ x ∈ U, ∀ᶠ y in 𝓝[≠] x, y ∉ S) :
    IsDiscrete S ∧ dimH S = 0 ∧ ∀ K : Set X, IsCompact K → K ⊆ U → (K ∩ S).Finite := by
  have hd : IsDiscrete S := isDiscrete_iff_nhdsNE.mpr fun x hx =>
    disjoint_iff.mp (disjoint_principal_right.mpr (h x (hs hx)))
  refine ⟨hd,(IsLindelof.of_coe.countable_of_isDiscrete hd).dimH_zero,?_⟩
  intro K hK hKU
  rw [← sdiff_compl]
  exact hK.finite_sdiff_of_mem_codiscreteWithin
    (mem_codiscreteWithin_iff_forall_mem_nhdsNE.mpr fun x hx =>
      mem_of_superset (show Sᶜ ∈ 𝓝[≠] x from h x (hKU hx)) subset_union_left)

variable [NeZero Q] [NeZero n]

/-- Centered maps cannot have a cluster of zeros in dimension two.
Otherwise two successive blow-ups would yield a tangent with a nonzero
translation symmetry, contradicting two-ray rigidity. -/
theorem IsDLSCenteredMinimizer.isolated_planar (h : IsDLSCenteredMinimizer Ω f)
    (hx : x ∈ (Ω : Set X)) : ∀ᶠ y in 𝓝[≠] x, f y ≠ o := by
  by_cases hz : f x = o
  · obtain ⟨α,_,hb⟩ := h.blowup (by norm_num) hx hz
    rw [eventually_nhdsWithin_iff]
    by_contra hacc
    have ha : x ∈ closure {y | y ≠ x ∧ f y = o} := by
      rw [mem_closure_iff_frequently]
      exact fun hn => hacc (hn.mono fun _ hy hne he => hy ⟨hne,he⟩)
    obtain ⟨g,w,hg,hc,hw,hz'⟩ := hb.unit_zero h.centered ha
    obtain ⟨β,u,_,hu,hc',hi⟩ := hg.tangent_at_unit_zero (by norm_num) hc hw hz'
    exact hu.not_planar_invariant hc' (norm_ne_zero_iff.mp (hw ▸ one_ne_zero)) hi
  have hcont := h.continuousOn.continuousAt (Ω.isOpen.mem_nhds hx)
  exact (hcont.eventually (isOpen_ne_fun continuous_id continuous_const |>.mem_nhds hz)).filter_mono
    nhdsWithin_le_nhds

/-- Proposition 3.22 in dimension two. Every continuous representative
is a harmonic multiplicity-Q sheet, or has a relatively closed discrete
full-multiplicity set, finite on every compact subset of the domain. -/
theorem dls_proposition_3_22_planar (hΩ : IsPreconnected (Ω : Set X))
    (hmin : IsDirMinimizing Ω f) (hc : ContinuousOn f Ω) :
    (∃ ζ : X → Y, HarmonicOnNhd ζ (Ω : Set X) ∧
      ∀ y ∈ (Ω : Set X), f y = Sym.replicate Q (ζ y)) ∨
    (IsClosed ((Subtype.val : Ω → X) ⁻¹' dlsFullMultiplicity Ω f) ∧
      IsDiscrete (dlsFullMultiplicity Ω f) ∧ dimH (dlsFullMultiplicity Ω f) = 0 ∧
      ∀ K : Set X, IsCompact K → K ⊆ (Ω : Set X) → (K ∩ dlsFullMultiplicity Ω f).Finite) := by
  rcases dls_full_multiplicity_reduction hΩ hmin hc with h|⟨hclosed,he,h⟩
  · exact .inl h
  refine .inr ⟨hclosed,dls_locally_finite_of_eventually (U:=(Ω : Set X))
    (fun _ hy => hy.1) (fun _ hx => ?_)⟩
  rw [he]
  exact (h.isolated_planar hx).mono fun _ hy hz => hy hz.2

end LeanGeometry.QValued
