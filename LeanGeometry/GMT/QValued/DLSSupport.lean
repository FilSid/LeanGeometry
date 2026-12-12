module

public import LeanGeometry.GMT.QValued.HirschDLSSeparation
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-! # Lower semicontinuity of the number of support points

De Lellis–Spadaro, *Q-valued functions revisited*, arXiv:0803.0060v4,
§3.6, p. 49, (3.55). This topological part of Proposition 3.22 holds
for any continuous map. Closedness is relative to its domain.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open Filter Set Topology
attribute [local instance] matchingMetric

/-- DLS (3.55), counting distinct support points without multiplicity. -/
@[expose] def dlsSupportCard {E : Type*} {Q : ℕ} (T : Sym E Q) : ℕ := by
  classical
  exact T.val.toFinset.card

variable {E : Type*} [NormedAddCommGroup E] {Q : ℕ}

/-- At most one distinct value means all sheets coincide. The formulation
also works at multiplicity zero. -/
theorem dlsSupportCard_le_one_iff (T : Sym E Q) :
    dlsSupportCard T ≤ 1 ↔ ∃ y : E, T = Sym.replicate Q y := by
  classical
  rw [dlsSupportCard, Finset.card_le_one]
  constructor
  · intro h
    by_cases hne : ∃ y, y ∈ T
    · obtain ⟨y, hy⟩ := hne
      exact ⟨y, Sym.eq_replicate.mpr fun x hx =>
        h x (Multiset.mem_toFinset.mpr hx) y (Multiset.mem_toFinset.mpr hy)⟩
    · exact ⟨0, Sym.eq_replicate.mpr fun x hx => (hne ⟨x, hx⟩).elim⟩
  · rintro ⟨z, hz⟩ x hx y hy
    have hall := Sym.eq_replicate.mp hz
    exact (hall x (Multiset.mem_toFinset.mp hx)).trans (hall y (Multiset.mem_toFinset.mp hy)).symm

/-- A perturbation by strictly less than half the separation admits an
injection from the old support to the new one, via an optimal matching. -/
theorem dlsSupportCard_le_of_matchingDist (T S : Sym E Q)
    (h : ENNReal.ofReal (2 * matchingDist T S) < dlsSeparation T) :
    dlsSupportCard T ≤ dlsSupportCard S := by
  classical
  obtain ⟨p, hp⟩ := matchingDist_attained T S
  have hcost : pairingCost (sheets T) (sheets S ∘ p) = matchingDist T S :=
    (pairingCost_eq _ _).trans hp.symm
  have hpair : ∀ x ∈ T.val.toFinset, ∃ y ∈ S.val.toFinset, dist x y ≤ matchingDist T S := by
    intro x hx
    obtain ⟨i, rfl⟩ := (sheets_range T x).mp (Multiset.mem_toFinset.mp hx)
    refine ⟨sheets S (p i), Multiset.mem_toFinset.mpr ((sheets_range S _).mpr ⟨p i, rfl⟩), ?_⟩
    rw [← hcost]
    exact PiLp.dist_apply_le (WithLp.toLp 2 (sheets T)) (WithLp.toLp 2 (sheets S ∘ p)) i
  choose! F hF hdist using hpair
  apply Finset.card_le_card_of_injOn F (fun x hx => hF x hx)
  intro x hx y hy he
  by_contra hne
  have hsep := (ofReal_lt_dlsSeparation_iff T).mp h
    x (Multiset.mem_toFinset.mp hx) y (Multiset.mem_toFinset.mp hy) hne
  have htri := dist_triangle_right x y (F x)
  have hdx := hdist x hx
  rw [he] at htri hdx
  linarith only [hsep, htri, hdx, hdist y hy]

/-- The number of distinct sheets is lower semicontinuous for the
matching metric, with infinite separation at a collapsed center. -/
theorem dls_support_lowerSemicontinuous :
    LowerSemicontinuous (dlsSupportCard (E := E) (Q := Q)) := by
  intro T k hk
  have hsep : ENNReal.ofReal (2 * dist T T) < dlsSeparation T := by
    rw [dist_self, mul_zero, ofReal_lt_dlsSeparation_iff]
    exact fun _ _ _ _ hne => dist_pos.mpr hne
  have hcont : Continuous (fun S => ENNReal.ofReal (2 * dist T S)) :=
    ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_const.dist continuous_id))
  filter_upwards [(hcont.tendsto T).eventually (Iio_mem_nhds hsep)] with S hS
  exact hk.trans_le (dlsSupportCard_le_of_matchingDist T S hS)

variable {X : Type*} [TopologicalSpace X] {Ω : Set X} {f : X → Sym E Q}

/-- The support count σ of a continuous Q-valued map is lower
semicontinuous on its domain, as asserted after (3.55). -/
theorem dls_sigma_lowerSemicontinuousOn (hf : ContinuousOn f Ω) :
    LowerSemicontinuousOn (fun x => dlsSupportCard (f x)) Ω := by
  intro x hx k hk
  exact (hf x hx).eventually (dls_support_lowerSemicontinuous (f x) k hk)

/-- The full multiplicity locus Σ_{Q,f} is relatively closed in Ω.
This does not require Dirichlet minimality. -/
theorem dls_full_multiplicity_isClosed (hf : ContinuousOn f Ω) :
    IsClosed {x : Ω | ∃ y : E, f x = Sym.replicate Q y} := by
  have h := lowerSemicontinuous_restrict_iff.mpr (dls_sigma_lowerSemicontinuousOn hf)
  convert h.isClosed_preimage 1 using 1
  ext x
  exact (dlsSupportCard_le_one_iff (f x)).symm

end LeanGeometry.QValued
