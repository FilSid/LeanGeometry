module

public import LeanGeometry.GMT.QValued.DLSCircleRolling
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Pushing a map forward under a complex power

DLS Lemma 3.12 and Remark 3.11. The multiset of roots counts the origin
with multiplicity Q. Choosing one root provides a full enumeration, and
on the unit circle this gives exactly the angular construction of (3.25).
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Complex
open scoped ENNReal
attribute [local instance] matchingMetric

local notation "𝓛" => (2 * Real.pi)
local notation "𝓘" => (Icc 0 (2 * Real.pi))

variable {E : Type*} {Q : ℕ}

/-- The Q rotations of a chosen root. -/
@[expose] def dlsRootOrbit (z : ℂ) (i : Fin Q) : ℂ :=
  z * Complex.exp (2 * Real.pi * Complex.I / Q) ^ i.val

theorem dlsRootOrbit_pow (z : ℂ) (i : Fin Q) : (dlsRootOrbit z i)^Q = z^Q := by
  have hp := Complex.isPrimitiveRoot_exp Q (Nat.zero_lt_of_lt i.isLt).ne'
  rw [dlsRootOrbit,mul_pow,← pow_mul,mul_comm i.val, pow_mul,hp.pow_eq_one,one_pow,mul_one]

theorem dlsRootOrbit_injective {z : ℂ} (hz : z ≠ 0) :
    Function.Injective (dlsRootOrbit (Q := Q) z) := by
  intro i j he
  have hp := Complex.isPrimitiveRoot_exp Q (Nat.zero_lt_of_lt i.isLt).ne'
  exact Fin.ext (hp.pow_inj i.isLt j.isLt (mul_left_cancel₀ hz he))

/-- The orbit contains every algebraic root with its multiplicity. -/
theorem dlsRootOrbit_nthRoots (z : ℂ) :
    (List.ofFn (dlsRootOrbit (Q := Q) z) : Multiset ℂ) = Polynomial.nthRoots Q (z^Q) := by
  by_cases hQ : Q = 0
  · subst Q
    simp [Polynomial.nthRoots_zero]
  by_cases hz : z = 0
  · subst z
    unfold dlsRootOrbit
    simp [zero_pow hQ, Polynomial.nthRoots_zero_right,List.ofFn_const]
    rfl
  have hn : (List.ofFn (dlsRootOrbit (Q := Q) z) : Multiset ℂ).Nodup :=
    Multiset.coe_nodup.mpr (List.nodup_ofFn.mpr (dlsRootOrbit_injective hz))
  apply Multiset.eq_of_le_of_card_le
  · apply (Multiset.le_iff_subset hn).mpr
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp hx)
    exact (Polynomial.mem_nthRoots (Nat.pos_of_ne_zero hQ)).mpr (dlsRootOrbit_pow z i)
  · simpa using Polynomial.card_nthRoots Q (z^Q)

theorem dls_card_nthRoots (Q : ℕ) (x : ℂ) : (Polynomial.nthRoots Q x).card = Q := by
  by_cases hQ : Q = 0
  · simp [hQ,Polynomial.nthRoots_zero]
  have h := dlsRootOrbit_nthRoots (Q := Q) (x ^ (Q⁻¹ : ℂ))
  rw [Complex.cpow_nat_inv_pow x hQ] at h
  simp [← h]

/-- The Q-valued function in DLS Lemma 3.12, defined by all Q-th roots. -/
@[expose] def rollDisk (Q : ℕ) (ζ : ℂ → E) (x : ℂ) : Sym E Q :=
  ⟨(Polynomial.nthRoots Q x).map ζ,by rw [Multiset.card_map,dls_card_nthRoots]⟩

theorem rollDisk_zero (Q : ℕ) (ζ : ℂ → E) : rollDisk Q ζ 0 = Sym.replicate Q (ζ 0) := by
  apply Sym.ext
  rw [Sym.coe_replicate]
  simp [rollDisk,Polynomial.nthRoots_zero_right]

theorem rollDisk_labels (ζ : ℂ → E) (z : ℂ) :
    (List.ofFn (fun i : Fin Q => ζ (dlsRootOrbit z i)) : Multiset E) =
      (rollDisk Q ζ (z^Q)).val := by
  rw [List.ofFn_comp', ← Multiset.map_coe,dlsRootOrbit_nthRoots]
  rfl

theorem rollDisk_cpow_labels (hQ : 0 < Q) (ζ : ℂ → E) (x : ℂ) :
    (List.ofFn (fun i : Fin Q => ζ (dlsRootOrbit (x ^ (Q⁻¹ : ℂ)) i)) : Multiset E) =
      (rollDisk Q ζ x).val := by
  simpa only [Complex.cpow_nat_inv_pow x hQ.ne'] using
    rollDisk_labels (Q := Q) ζ (x ^ (Q⁻¹ : ℂ))

theorem dlsRootOrbit_angle (t : ℝ) (i : Fin Q) :
    dlsRootOrbit (Complex.exp ((t:ℂ) * Complex.I / Q)) i =
      Complex.exp ((dlsRootAngle i t : ℂ) * Complex.I) := by
  rw [dlsRootOrbit,← Complex.exp_nat_mul,← Complex.exp_add,dlsRootAngle]
  push_cast
  congr 1
  ring

/-- Restriction of the algebraic formula to the angular coordinate. -/
theorem rollDisk_circle (hQ : 0 < Q) (ζ : ℂ → E) (t : ℝ) :
    rollDisk Q ζ (Complex.exp ((t:ℂ) * Complex.I)) =
      rollCircle Q (fun θ => ζ (Complex.exp ((θ:ℂ) * Complex.I))) t := by
  have hc : (Q:ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  have h := rollDisk_labels (Q := Q) ζ (Complex.exp ((t:ℂ) * Complex.I / Q))
  rw [← Complex.exp_nat_mul,mul_div_cancel₀ _ hc] at h
  simp only [dlsRootOrbit_angle] at h
  exact Sym.ext h.symm

/-- The boundary calculation for actual complex roots, including coincident
values of ζ on different preimages. -/
theorem rollDisk_boundary_energy [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hQ : 0 < Q) (ζ : ℂ → E)
    (ha : AbsolutelyContinuousOnInterval (fun θ : ℝ => ζ (Complex.exp ((θ:ℂ)*Complex.I))) 0 𝓛)
    (hd : MemLp (deriv (fun θ : ℝ => ζ (Complex.exp ((θ:ℂ)*Complex.I)))) 2 (volume.restrict 𝓘)) :
    HasCircleEnergy (fun θ : ℝ => rollDisk Q ζ (Complex.exp ((θ:ℂ)*Complex.I)))
      ((1 / (Q:ℝ)) * ∫ t in 𝓘, ‖deriv (fun θ : ℝ => ζ (Complex.exp ((θ:ℂ)*Complex.I))) t‖^2) := by
  simp only [rollDisk_circle hQ]
  exact dls_lemma_3_12_boundary hQ (by simp [Complex.exp_two_pi_mul_I]) ha hd

end LeanGeometry.QValued
