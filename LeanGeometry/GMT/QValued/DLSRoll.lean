module

public import LeanGeometry.GMT.QValued.DLSComplexTrace

/-! # Multi-valued pushforward through a power map -/

public section
noncomputable section
namespace LeanGeometry.QValued
open InnerProductSpace TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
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


variable {E : Type*}

theorem dls_flatten_card (A : Sym (Sym E K) P) :
    (A.val.map (fun T : Sym E K => T.val)).sum.card = P*K := by
  have h : (List.ofFn (sheets A) : Multiset (Sym E K)) = A.val := ofFn_sheets A
  rw [← h,Multiset.map_coe,Multiset.sum_coe,← List.ofFn_comp',List.sum_ofFn,Multiset.card_sum]
  calc
    _ = ∑ _i : Fin P, K := Finset.sum_congr rfl fun i _ => (sheets A i).property
    _ = P*K := by simp

/-- Unordered union of a P-tuple of K-tuples. -/
@[expose] def dlsFlatten (h : P*K=Q) (A : Sym (Sym E K) P) : Sym E Q :=
  ⟨(A.val.map (fun T : Sym E K => T.val)).sum,(dls_flatten_card A).trans h⟩

theorem dlsFlatten_val (h : P*K=Q) {A : Sym (Sym E K) P} {a : Fin P → Sym E K}
    (ha : (List.ofFn a : Multiset (Sym E K)) = A.val) :
    (dlsFlatten h A).val = ∑ i : Fin P, (a i).val := by
  change (A.val.map (fun T : Sym E K => T.val)).sum = _
  rw [← ha,Multiset.map_coe,Multiset.sum_coe,← List.ofFn_comp',List.sum_ofFn]

/-- Pushforward of a K-valued map by z ↦ z^P including the branch
point with its algebraic multiplicity. -/
@[expose] def dlsRoll (h : P*K=Q) (ζ : X → Sym Y K) (x : X) : Z :=
  dlsFlatten h (rollDisk P (ζ ∘ dlsPlane) (dlsPlane.symm x))

theorem dlsRoll_val (h : P*K=Q) (ζ : X → Sym Y K) (z : ℂ) :
    (dlsRoll h ζ (dlsPlane (z^P))).val =
      ∑ i : Fin P, (ζ (dlsPlane (dlsRootOrbit z i))).val := by
  rw [dlsRoll,dlsPlane.symm_apply_apply]
  exact dlsFlatten_val h (rollDisk_labels (ζ ∘ dlsPlane) z)

theorem dlsRoll_cpow_val (h : P*K=Q) (hP : 0 < P) (ζ : X → Sym Y K) (x : X) :
    (dlsRoll h ζ x).val =
      ∑ i : Fin P, (ζ (dlsPlane (dlsRootOrbit ((dlsPlane.symm x)^(P⁻¹:ℂ)) i))).val :=
  dlsFlatten_val h (rollDisk_cpow_labels hP (ζ ∘ dlsPlane) (dlsPlane.symm x))

theorem dlsRoll_congr (h : P*K=Q) (hP : 0 < P) {u v : X → Sym Y K}
    (he : EqOn u v 𝔹) : EqOn (dlsRoll h u) (dlsRoll h v) 𝔹 := by
  intro x hx
  apply Subtype.ext
  rw [dlsRoll_cpow_val h hP,dlsRoll_cpow_val h hP]
  refine Finset.sum_congr rfl fun i _ => congrArg Subtype.val (he ?_)
  exact dlsRootPoint_mem i hx

end LeanGeometry.QValued
